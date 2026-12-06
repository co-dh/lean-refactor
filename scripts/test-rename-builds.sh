#!/bin/sh
# test-rename-builds.sh — regression test for who builds in a per-file `rename … --uses-only`.
#
# `scripts/fixtures/rename-builds` has `Extra/D.lean`, which no `lean_lib` builds, so its setup comes
# from `lake setup-file`, which builds its imports.  (a) A preview builds nothing: every artefact
# under `.lake/build` keeps its bytes and its time (the index database, and the `.nobuild` records
# lake writes when `--no-build` refuses, are not build artefacts).  (b) `--apply` builds the modules
# it edited, so (c) a second rename starts from an up-to-date build.  (d) A preview over a stale
# import stops, names the build command, and builds nothing.  (e) A module no lib builds is never a
# `lake build` target: the file importing it fails alone.
set -e
root=$(dirname "$(dirname "$(readlink -f "$0")")")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -r "$root/scripts/fixtures/rename-builds"/. "$work"/
cd "$work"
"$root/scripts/cap" lake build -q Fix
snapshot() { find .lake/build -type f ! -name 'refactor-index*' ! -name '*.nobuild' -printf '%P %T@ %s\n' | sort; }
fail=0
check() {
  case "$1" in
    *"$2"*) ;;
    *) echo "test-rename-builds: MISSING \`$2\`"; fail=1 ;;
  esac
}

before=$(snapshot)
out=$("$root/scripts/lean-refactor" rename N.inter N.meet --uses-only --in 'Fix/**.lean' 2>&1) || { echo "$out"; echo "test-rename-builds: preview exited $?"; exit 1; }
echo "$out"
[ "$(snapshot)" = "$before" ] || { echo "test-rename-builds: the preview changed .lake/build"; fail=1; }

out=$("$root/scripts/lean-refactor" rename N.inter N.meet --uses-only --apply --in 'Fix/**.lean' 2>&1) || { echo "$out"; echo "test-rename-builds: --apply exited $?"; exit 1; }
echo "$out"
check "$out" 'built the 2 module(s) the edit changed'
check "$(cat Fix/B.lean)" 'def f : Nat := N.meet 1 2'
"$root/scripts/cap" lake build --no-build Fix || { echo "test-rename-builds: --apply left Fix unbuilt"; fail=1; }

out=$("$root/scripts/lean-refactor" rename N.meet N.inter --uses-only --apply --in 'Fix/**.lean' 2>&1) || { echo "$out"; echo "test-rename-builds: the second --apply exited $?"; exit 1; }
echo "$out"
check "$(cat Fix/C.lean)" 'def g : Nat := inter 3 4 + f'

# (e) Files outside every lib have no `.ilean`, so the index has no rows for them and a rename names them
# instead of elaborating them (the elaborating path is the tests' oracle, no fallback); `Extra.F` is never
# handed to `lake build`, and the files the index does cover are still staged.
printf 'def k : Nat := 1\n' > Extra/F.lean
printf 'import Fix.A\nimport Extra.F\n\ndef e : Nat := N.inter 7 8 + k\n' > Extra/E.lean
before=$(snapshot)
if out=$("$root/scripts/lean-refactor" rename N.inter N.meet --uses-only 2>&1); then
  echo "$out"; echo "test-rename-builds: a preview over Extra/E.lean, which cannot elaborate, exited 0"; fail=1
fi
echo "$out"
check "$out" 'Extra/E.lean: no .lake/build/lib/lean/Extra/E.ilean'
check "$out" 'Extra/D.lean: no .lake/build/lib/lean/Extra/D.ilean: no `lean_lib` or `lean_exe` of the package builds Extra/D.lean'
case "$out" in *'unknown target'*) echo "test-rename-builds: Extra.F was handed to lake build"; fail=1 ;; esac
[ "$(snapshot)" = "$before" ] || { echo "test-rename-builds: the preview over E changed .lake/build"; fail=1; }
rm Extra/E.lean Extra/F.lean

# (f) A `lean_exe` root under its own `srcDir` is a module of the package (`gates/Gates.lean` is `Gates`, not `gates.Gates`):
# unbuilt, the error says it did not build; after `lake build gates`, the index reads its rows and the preview names it.
if out=$("$root/scripts/lean-refactor" rename N.inter N.meet --uses-only --in 'gates/**.lean' 2>&1); then
  echo "$out"; echo "test-rename-builds: a preview over the unbuilt exe root exited 0"; fail=1
fi
echo "$out"
check "$out" 'gates/Gates.lean: no .lake/build/lib/lean/Gates.ilean: Gates did not build'
"$root/scripts/cap" lake build -q gates
out=$("$root/scripts/lean-refactor" rename N.inter N.meet --uses-only --in 'gates/**.lean' 2>&1) || { echo "$out"; echo "test-rename-builds: the preview over the built exe root exited $?"; exit 1; }
echo "$out"
check "$out" 'gates/Gates.lean:3: "N.inter" -> "N.meet"'

echo '-- edited, not built' >> Fix/A.lean
before=$(snapshot)
if out=$("$root/scripts/lean-refactor" rename N.inter N.meet --uses-only 2>&1); then
  echo "$out"; echo "test-rename-builds: a preview over a stale import exited 0"; fail=1
fi
echo "$out"
check "$out" 'build them first: `lake build Fix.C`'
[ "$(snapshot)" = "$before" ] || { echo "test-rename-builds: the stale preview changed .lake/build"; fail=1; }

if [ "$fail" = 0 ]; then echo "test-rename-builds: PASS"; else echo "test-rename-builds: FAIL"; exit 1; fi
