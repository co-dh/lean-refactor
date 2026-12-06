#!/bin/sh
# test-rename-sites.sh — regression test for per-site results of `rename` and `collapse`.
#
# `scripts/fixtures/rename-sites` declares `N.inter`, `N.meet`, `N.keep`, `N.dup` and an overload `M.inter`.
# (1) `rename N.inter Min.min --uses-only`: the target already exists, so it is resolved against, not
#     refused as "already declared"; `open N hiding inter` and `open N (inter)` stay, since `N.inter`
#     stays; the overloaded `inter` the elaborator picked by type is respelled; the one site no
#     spelling reaches (every candidate shadowed by a local) is reported with its line while the
#     file's other sites are written, and the run exits 1.
# (2) `rename N.meet P.meet`: a target leaving `N` drops its `open N hiding`/`open N (…)` entries,
#     an emptied list leaving `open N`.
# (3) `collapse N.dup N.keep` drops `open N hiding dup`: hiding the survivor instead would change the scope.
# (4) a rename leaving `N` cannot drop an `export N (…)` or `open N renaming` entry: each is reported.
set -e
root=$(dirname "$(dirname "$(readlink -f "$0")")")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -r "$root/scripts/fixtures/rename-sites"/. "$work"/
cp "$root/lean-toolchain" "$work"/
cd "$work"
"$root/scripts/cap" lake build -q Fix

fail=0
check() {
  case "$1" in
    *"$2"*) ;;
    *) echo "test-rename-sites: MISSING \`$2\`"; fail=1 ;;
  esac
}

rc1=0; out1=$("$root/scripts/lean-refactor" rename N.inter Min.min --uses-only --apply 2>&1) || rc1=$?
echo "$out1"
uses=$(cat Fix/Uses.lean); only=$(cat Fix/Only.lean); over=$(cat Fix/Over.lean)
check "$uses" 'open N hiding inter'
check "$uses" 'def hid : Nat := min 1 2'
check "$uses" 'def twice : Nat := min 1 2 + min 3 4'
check "$uses" 'def bad : Nat → Nat → Nat := fun min Min => N.inter min Min'
check "$out1" 'Fix/Uses.lean:7: no spelling of `Min.min` resolves to it alone in this scope'
check "rc=$rc1" "rc=1"
check "$only" 'open N (inter)'
check "$only" 'def only : Nat := min 1 2'
check "$over" 'def over : Nat := min 1 2'

"$root/scripts/cap" lake build -q Fix
rc2=0; out2=$("$root/scripts/lean-refactor" rename N.meet P.meet --apply 2>&1) || rc2=$?
echo "$out2"
drop=$(cat Fix/Drop.lean)
check "rc=$rc2" "rc=0"
check "$drop" 'open N
def hidden : Nat := P.meet 1 2'
check "$drop" 'open N (keep)
def pair : Nat := P.meet 1 keep'
check "$drop" 'open N in
def alone : Nat := P.meet 1 2'

rc3=0; out3=$("$root/scripts/lean-refactor" collapse N.dup N.keep --apply 2>&1) || rc3=$?
echo "$out3"
drop=$(cat Fix/Drop.lean)
check "rc=$rc3" "rc=0"
check "$drop" 'open N
def gone : Nat := N.keep + keep'

rc4=0; out4=$("$root/scripts/lean-refactor" rename N.keep P.keep 2>&1) || rc4=$?
echo "$out4"
check "$out4" 'Fix/Export.lean:4: `keep` is listed relative to `N` by an `open … renaming` or `export`'
check "$out4" 'Fix/Export.lean:7: `keep` is listed relative to `N` by an `open … renaming` or `export`'
check "rc=$rc4" "rc=1"

# (5) a file that does not elaborate fails the staging: the missing .ilean is named (the index has no rows for it; elaborating it is no fallback) and
#     repeated at the end beside the file name, not only "staging failed".
printf 'import Missing.Mod\nopen N hiding dup\n' > Fix/Bad.lean
rc5=0; out5=$("$root/scripts/lean-refactor" collapse N.dup N.keep 2>&1) || rc5=$?
echo "$out5"
check "$out5" 'Fix/Bad.lean: no .lake/build/lib/lean/Fix/Bad.ilean: Fix.Bad did not build'
check "$out5" '  Fix/Bad.lean: Fix/Bad.lean: no .lake/build/lib/lean/Fix/Bad.ilean'
check "rc=$rc5" "rc=1"

if [ "$fail" = 0 ]; then echo "test-rename-sites: PASS"; else echo "test-rename-sites: FAIL"; exit 1; fi
