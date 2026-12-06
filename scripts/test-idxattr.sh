#!/bin/sh
# test-idxattr.sh — regression test for two index rules.
#
# (1) `decl_range` l1 is the first line of the WHOLE declaration (its docstring or first attribute),
#     for every form: a `theorem` with a doc comment and a `@[csimp]` line, a `@[implemented_by]`
#     def, a `@[class] structure` (which has no `declSig`).  Deleting rows l1..l2 must delete
#     the attribute with it.
# (2) A constant used only through an attribute registration is used: the `@[csimp]` theorem
#     `Fix.slow_eq_fast` by `Fix.slow`, `Fix.specImpl` by `Fix.spec`, in `use_attr`.  And a lemma
#     named in a `simp only [..]` set of a `private` theorem is used: `use_site` has it, though the proof term (`of_eq_true`, `eq_self`) no longer does.
#
# `scripts/fixtures/idxattr/Fix/Attr.lean` is fixed, so the expected 0-based lines are literals.
set -e
root=$(dirname "$(dirname "$(readlink -f "$0")")")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -r "$root/scripts/fixtures/idxattr"/. "$work"/
cd "$work"
"$root/scripts/cap" lake build -q Fix
"$root/scripts/lean-refactor" index --full >/dev/null
db=.lake/build/refactor-index.duckdb
duckdb="${LEAN_REFACTOR_DUCKDB:-duckdb}"
q() { "$duckdb" -no-agent -readonly -noheader -list "$db" -c "$1"; }

fail=0
check() {
  [ "$2" = "$3" ] || { echo "test-idxattr: $1: got \`$2\`, want \`$3\`"; fail=1; }
}
range() { q "select l1 || ',' || c1 || ',' || l2 from decl_range where name = '$1'"; }
check "csimp theorem range"     "$(range Fix.slow_eq_fast)"  "6,0,9"
check "implemented_by range"    "$(range Fix.spec)"          "13,0,14"
check "class structure"     "$(range Fix.S)"             "20,0,23"
check "private theorem range"   "$(q "select l1 || ',' || l2 from decl_range where name ilike '%Fix.priv'")" "18,18"
check "csimp use" "$(q "select user from use_attr where name = 'Fix.slow_eq_fast' and attr = 'csimp'")" "Fix.slow"
check "implemented_by use" "$(q "select user from use_attr where name = 'Fix.specImpl' and attr = 'implemented_by'")" "Fix.spec"
check "simp-set lemma in private proof" "$(q "select count(*) from use_site where name = 'Fix.helper' and is_definition = 0 and parent ilike '%Fix.priv'")" "1"

if [ "$fail" = 0 ]; then
  echo "test-idxattr: PASS"
else
  echo "test-idxattr: FAIL"
  exit 1
fi
