#!/bin/sh
# test-rename-notation.sh — regression test for `rename` over a file whose syntax holds identifiers whose
# text is no name, and over the other spellings of a constant that are not its name.
#
# `scripts/fixtures/rename-notation`: `Fix/Sup.lean` has an identifier parser that keeps trailing `⁺` marks
# in the name, as rel's program grammar reads `L⁺`; `Fix/Use.lean` writes `sup% a⁺` in the same command as
# a use of `Nat.dbl`, so the index path rebuilds that command from its rows.  The rebuilt identifier takes
# its name from its `rn_site` row, not from its text (`a⁺` is no name literal: the rename used to stop with
# "which is no name").  The postfix notation `n†` expands to `Nat.dbl` with no source range and is left
# alone, while the notation's own definition is renamed; dot notation (`n.dbl`, `(3 : Nat).dbl`) and the
# `open … renaming` and `export` aliases are renamed as the elaborator resolved them.  The preview from the
# rows must equal the one from elaborating each file (the oracle), and the applied rename must build.
set -e
root=$(dirname "$(dirname "$(readlink -f "$0")")")
work=$(mktemp -d "${TMPDIR:-/tmp}/test-rename-notation.XXXXXX")
trap 'rm -rf "$work"' EXIT
cp -r "$root/scripts/fixtures/rename-notation"/. "$work"/
cp "$root/lean-toolchain" "$work"/
cd "$work"
git init -q
cap lake build -q Fix

fail=0
check() {
  case "$1" in
    *"$2"*) ;;
    *) echo "test-rename-notation: MISSING \`$2\`"; fail=1 ;;
  esac
}
absent() {
  case "$1" in
    *"$2"*) echo "test-rename-notation: UNEXPECTED \`$2\`"; fail=1 ;;
  esac
}
pv() { "$root/scripts/lean-refactor" "$@" 2>&1 | grep -v -e '^cap:' -e '^staged ' -e '^\.: index refreshed'; }

rows=$(pv rename Nat.dbl Nat.twice)
echo "$rows"
elab=$(LEAN_REFACTOR_FORCE_ELAB=1 pv rename Nat.dbl Nat.twice)
[ "$rows" = "$elab" ] || { echo "test-rename-notation: the preview from the rows differs from the elaborated one:"; echo "$elab"; fail=1; }
absent "$rows" 'which is no name'
check "$rows" 'Fix/Base.lean:9: "Nat.dbl" -> "Nat.twice"'
check "$rows" 'Fix/Use.lean:6: "Nat.dbl" -> "Nat.twice"'
check "$rows" 'Fix/Use.lean:9: "dbl" -> "twice"'
check "$rows" 'Fix/Use.lean:12: "dbl" -> "twice"'
check "$rows" 'Fix/Use.lean:16: "dbl" -> "twice"'

rc=0; out=$("$root/scripts/lean-refactor" rename Nat.dbl Nat.twice --apply 2>&1) || rc=$?
echo "$out"
check "rc=$rc" "rc=0"
check "$out" 'build passed'
use=$(cat Fix/Use.lean)
check "$use" 'def u1 : Nat := Nat.twice (sup% a⁺)'
check "$use" 'def u2 (n : Nat) : Nat := n.twice + (3 : Nat).twice + n†'
check "$use" 'export Nat (twice)'
check "$(cat Fix/Base.lean)" 'postfix:max "†" => Nat.twice'

if [ "$fail" = 0 ]; then echo "test-rename-notation: PASS"; else echo "test-rename-notation: FAIL"; exit 1; fi
