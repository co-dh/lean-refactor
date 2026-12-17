#!/bin/sh
# test-rename-moved.sh — regression test for `rename --uses-only` after a declaration was moved by hand.
#
# `scripts/fixtures/rename-moved` is built with `N.inter` in `Fix/A.lean`; the test then moves it, as an author
# does, to `M.inter` in `Fix/Core.lean`, which `A` imports, and builds nothing.  `rename N.inter M.inter
# --uses-only --apply` reads the uses of `N.inter` from the builds of `B` and `C`, whose imports' `.olean`s
# do not declare `M.inter` yet: elaborating an edited file against them fails whatever the edit (each file
# used to be restored with "Unknown identifier `M.inter`"), so the build of the changed modules, which builds
# the moved declaration's source first, checks them instead.  (b) A target that exists nowhere is still
# refused: that build fails and every file is restored.
set -e
root=$(dirname "$(dirname "$(readlink -f "$0")")")
work=$(mktemp -d "${TMPDIR:-/tmp}/test-rename-moved.XXXXXX")
trap 'rm -rf "$work"' EXIT
cp -r "$root/scripts/fixtures/rename-moved"/. "$work"/
cp "$root/lean-toolchain" "$work"/
cd "$work"
git init -q
cap lake build -q Fix

fail=0
check() {
  case "$1" in
    *"$2"*) ;;
    *) echo "test-rename-moved: MISSING \`$2\`"; fail=1 ;;
  esac
}

# (b) first, while nothing is moved: `M.inter` exists nowhere, so the build refuses the edit
rc=0; out=$("$root/scripts/lean-refactor" rename N.inter M.inter --uses-only --apply 2>&1) || rc=$?
echo "$out"
check "rc=$rc" "rc=1"
check "$out" 'failed after the edit; restored 2 file(s)'
check "$(cat Fix/B.lean)" 'def f : Nat := N.inter 1 2'

printf 'def core0 : Nat := 0\n\nnamespace M\ndef inter (a b : Nat) : Nat := min a b\nend M\n' > Fix/Core.lean
printf 'import Fix.Core\n\nnamespace N\nend N\n' > Fix/A.lean
rc=0; out=$("$root/scripts/lean-refactor" rename N.inter M.inter --uses-only --apply 2>&1) || rc=$?
echo "$out"
check "rc=$rc" "rc=0"
check "$out" 'Fix/B.lean: the imports'"'"' builds do not declare `M.inter`; the build of the changed modules checks this file'
check "$out" 'built the 2 module(s) the edit changed'
check "$(cat Fix/B.lean)" 'def f : Nat := M.inter 1 2'
check "$(cat Fix/C.lean)" 'def g : Nat := M.inter 3 4 + f'
cap lake build -q Fix || { echo "test-rename-moved: the renamed tree does not build"; fail=1; }

if [ "$fail" = 0 ]; then echo "test-rename-moved: PASS"; else echo "test-rename-moved: FAIL"; exit 1; fi
