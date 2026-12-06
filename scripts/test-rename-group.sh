#!/bin/sh
# test-rename-group.sh — regression test for `lean-refactor rename` over a GROUP of modules, and for the
# index's freshness check.
#
# `scripts/fixtures/rename-group` has `Grp/Old/B`, `Grp/Old/A` (which `public import`s B) and `Grp/Use`
# (which `public import`s A and `import all`s B, beside a comment that only mentions B).  All are `module`
# files, so every import carries a modifier, which the old line matcher never rewrote.
#   1. A group whose end state does not build (`Grp.Old.A` → `Other.Deep.A`: no library `Other`) must restore
#      EVERYTHING — both moves, every importer, and the directories `Other/Deep` and `Grp/New` it created.
#   2. Moving both into `Grp/New`, a directory that does not exist, must create it, rewrite every import
#      (not the comment), and verify the group with ONE build.
#   3. Editing a source without building it makes `index` name the module and exit nonzero; after the
#      build, `index` re-extracts it; a second `index` re-extracts nothing.
#
# Builds the fixture in a scratch copy (so `.lake` never lands in the checked-in fixture).
set -e
root=$(dirname "$(dirname "$(readlink -f "$0")")")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -r "$root/scripts/fixtures/rename-group"/. "$work"/
cp "$root/lean-toolchain" "$work"/
cd "$work"
"$root/scripts/cap" lake build -q Grp

fail=0
check() {
  case "$1" in
    *"$2"*) ;;
    *) echo "test-rename-group: MISSING \`$2\`"; fail=1 ;;
  esac
}
absent() {
  case "$1" in
    *"$2"*) echo "test-rename-group: STILL PRESENT \`$2\`"; fail=1 ;;
  esac
}

# 1. A failing group is restored whole.
if "$root/scripts/lean-refactor" rename Grp.Old.A Other.Deep.A Grp.Old.B Grp.New.B --apply > out1 2>&1; then
  cat out1; echo "test-rename-group: a group whose build fails exited 0"; fail=1
fi
diff -r "$root/scripts/fixtures/rename-group/Grp" Grp || { echo "test-rename-group: sources not restored"; fail=1; }
[ ! -e Other ] || { echo "test-rename-group: created directory Other/ not removed"; fail=1; }
[ ! -e Grp/New ] || { echo "test-rename-group: created directory Grp/New/ not removed"; fail=1; }

# 2. A building group lands, with one build.
out=$("$root/scripts/lean-refactor" rename Grp.Old.A Grp.New.A Grp.Old.B Grp.New.B --apply)
echo "$out"
[ -f Grp/New/A.lean ] && [ -f Grp/New/B.lean ] || { echo "test-rename-group: Grp/New/{A,B}.lean missing"; fail=1; }
[ ! -e Grp/Old/A.lean ] && [ ! -e Grp/Old/B.lean ] || { echo "test-rename-group: Grp/Old/{A,B}.lean left"; fail=1; }
a=$(cat Grp/New/A.lean); use=$(cat Grp/Use.lean)
check "$a" 'public import Grp.New.B'
check "$use" 'public import Grp.New.A'
check "$use" 'import all Grp.New.B'
check "$use" '-- import Grp.Old.B: a comment'
builds=$(printf '%s\n' "$out" | grep -c 'whole-repository build passed' || true)
[ "$builds" = 1 ] || { echo "test-rename-group: expected 1 build for the group, saw $builds"; fail=1; }

# 3. Freshness: an edited, unbuilt module is named; once built it is re-extracted; then a no-op.
"$root/scripts/lean-refactor" index > /dev/null
printf '\npublic def Grp.more : Nat := Grp.use\n' >> Grp/Use.lean
if "$root/scripts/lean-refactor" index > out3 2>&1; then
  cat out3; echo "test-rename-group: index exited 0 over an unbuilt module"; fail=1
fi
check "$(cat out3)" 'edited since their last build: Grp.Use'
"$root/scripts/cap" lake build -q Grp
check "$("$root/scripts/lean-refactor" index)" 'index up to date: 1 module(s) re-extracted'
check "$("$root/scripts/lean-refactor" index)" 'index up to date: 0 module(s) re-extracted'

if [ "$fail" = 0 ]; then echo "test-rename-group: PASS"; else echo "test-rename-group: FAIL"; exit 1; fi
