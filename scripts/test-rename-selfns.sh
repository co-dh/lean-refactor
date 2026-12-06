#!/bin/sh
# test-rename-selfns.sh — regression test for renaming a structure named like its enclosing namespace.
#
# `scripts/fixtures/rename-selfns` declares `structure Self` inside `namespace Self`, so the token `Self`
# names the constant `Self.Self` in a term and a namespace in an `open`/`namespace`/`end`.  Moving the
# structure and every member to `Self.Tab` in one batch must:
#   * leave a namespace token alone unless it opens or declares `Self.Self` (`open Lean Self in`, the
#     first `Self` of `open Self Self`), and respell it when it does (`namespace Self` nested,
#     `namespace Self.Self`, their `end`s, the second `Self` of `open Self Self`, `open Self in`);
#   * write each use, in the scope as the batch leaves it, in its own qualification when that resolves
#     to the new name (`Self.Self` → `Self.Tab`), else the shortest spelling that does (`Self.n` → `n`),
#     and leave a use that already does (`n r`, `r.n`, `(nub r).n`);
#   * keep `_root_` on a definition that declares the name from another namespace;
#   * print in the preview exactly the edits the apply writes, and build.
set -e
root=$(dirname "$(dirname "$(readlink -f "$0")")")
mkdir -p /data/tmp
work=$(mktemp -d -p /data/tmp)
trap 'rm -rf "$work"' EXIT
cp -r "$root/scripts/fixtures/rename-selfns"/. "$work"/
cp "$root/lean-toolchain" "$work"/
cd "$work"
"$root/scripts/cap" lake build -q Self

fail=0
check() {
  case "$1" in
    *"$2"*) ;;
    *) echo "test-rename-selfns: MISSING \`$2\`"; fail=1 ;;
  esac
}
renames="Self.Self Self.Tab Self.Self.n Self.Tab.n Self.Self.val Self.Tab.val Self.Self.mk Self.Tab.mk
  Self.Self.nub Self.Tab.nub Self.Self.rows Self.Tab.rows Self.Self.twice Self.Tab.twice"

# shellcheck disable=SC2086
"$root/scripts/lean-refactor" rename $renames > preview 2>&1 || { cat preview; echo "test-rename-selfns: preview failed"; fail=1; }
# shellcheck disable=SC2086
"$root/scripts/lean-refactor" rename $renames --apply > applied 2>&1 || { cat applied; echo "test-rename-selfns: apply failed"; fail=1; }
[ "$(grep -c ' -> ' preview)" = "$(grep -c ' -> ' applied)" ] || { echo "test-rename-selfns: preview and apply list different edits"; fail=1; }
check "$(cat applied)" 'build passed'

core=$(cat Self/Core.lean); use=$(cat Self/Use.lean)
check "$core" 'structure Tab where'
check "$core" 'namespace Tab
def nub (r : Tab) : Tab := ⟨r.n, val r⟩
end Tab'
check "$core" 'open Tab in
def useIn (r : Tab) : Nat := n r + val r + other'
check "$core" 'namespace Self.Tab
def twice (r : Tab) : Nat := r.n + n r
end Self.Tab'
check "$use" 'open Self Tab
'
check "$use" 'def a (r : Self.Tab) : Nat := n r + n r + r.val'
check "$use" 'def shadow {n : Nat} (r : Self.Tab) : Nat := Tab.n r + n'
check "$use" '  | some n => n'
check "$use" 'notation "nOf(" r ")" => Self.Tab.n r'
check "$use" 'def _root_.Self.Tab.rows (r : Self.Tab) : Nat := r.n'
check "$use" 'def b (r : Tab) : Nat := n r + r.rows + (nub r).n'
check "$use" 'open Lean Self in'
check "$use" 'local notation "nPlus" => n + 1'

if [ "$fail" = 0 ]; then echo "test-rename-selfns: PASS"; else echo "test-rename-selfns: FAIL"; exit 1; fi
