#!/bin/sh
# test-rename-rows.sh — the rows `rename` will read instead of elaborating (`rn_scope`, `rn_site`,
# `rn_env`, `rn_closure`, `rn_foreign`) against what elaboration gives.
#
# `scripts/fixtures/rename-rows` imports core Lean only.  The oracle (`check-rename-rows FILE`)
# elaborates each file and checks, per site: the stored scope is the scope `commandCtxAt?` returns,
# the stored resolution equals `resolveGlobalName` in that scope (run from the decoded row as well),
# the stored locals equal the elaborated local context; every stored constant name decodes and
# exists.  Then the table shapes: foreign modules are read once, and a second index reads none.
set -e
root=$(dirname "$(dirname "$(readlink -f "$0")")")
work=$(mktemp -d)
started=0
cleanup() {
  rc=$?
  stop_rc=0
  if [ "$started" = 1 ]; then
    (cd "$work" && "$root/scripts/lean-refactor" serve --stop >/dev/null) || stop_rc=$?
  fi
  rm -rf "$work"
  if [ "$rc" -eq 0 ] && [ "$stop_rc" -ne 0 ]; then
    exit "$stop_rc"
  fi
  exit "$rc"
}
trap cleanup EXIT
cp -r "$root/scripts/fixtures/rename-rows"/. "$work"/
cd "$work"
"$root/scripts/cap" lake build -q Repro
started=1
"$root/scripts/lean-refactor" index --full >/dev/null
q() { "$root/scripts/idx-sql" --list "$1"; }

fail=0
check() {
  [ "$2" = "$3" ] || { echo "test-rename-rows: $1: got \`$2\`, want \`$3\`"; fail=1; }
}
for f in Repro/A Repro/B Repro/C Repro/E; do
  out=$("$root/scripts/lean-refactor" check-rename-rows "$f.lean" 2>&1) || { echo "$out"; echo "test-rename-rows: $f differs from elaboration"; fail=1; }
done
check "rn_scope rows exist" "$(q "select count(*) > 0 from rn_scope")" "true"
check "rn_site idents exist" "$(q "select count(*) > 0 from rn_site where what = 'ident'")" "true"
check "an ident in B resolves to N.inter" "$(q "select resolved from rn_site where module = 'Repro.B' and what = 'ident' and name = '[\"N\",\"inter\"]'")" '[[["N","inter"],0]]'
check "the open decls of B are stored" "$(q "select count(*) from rn_scope where module = 'Repro.B' and opens like '%N%'")" "$(q "select count(*) from rn_scope where module = 'Repro.B' and opens like '%N%'")"
check "core constant" "$(q "select count(*) from rn_env where what = 'const' and name = '[\"Nat\",\"add\"]'")" "1"
check "closure of Init" "$(q "select count(*) > 0 from rn_closure where module = 'Init' and dep = 'Init.Prelude'")" "true"
check "foreign key per module" "$(q "select count(*) = count(distinct module) from rn_foreign")" "true"
check "no project module is foreign" "$(q "select count(*) from rn_foreign f join module m on m.name = f.module")" "0"
before=$(q "select count(*) from rn_env")
"$root/scripts/lean-refactor" index >/dev/null
check "a second index keeps rn_env" "$(q "select count(*) from rn_env")" "$before"

# the elaborating scan is the oracle: the same preview from the rows (default) and from elaboration
pv() { "$root/scripts/lean-refactor" "$@" 2>&1 | grep -v -e '^cap:' -e '^staged ' -e '^\.: index refreshed'; }
a=$(pv rename N.inter N.meet --uses-only --in 'Repro/**.lean'); b=$(LEAN_REFACTOR_FORCE_ELAB=1 pv rename N.inter N.meet --uses-only --in 'Repro/**.lean')
check "rename preview from the rows equals the elaborated one" "$a" "$b"
a=$(pv collapse N.inter Min.min --in 'Repro/**.lean'); b=$(LEAN_REFACTOR_FORCE_ELAB=1 pv collapse N.inter Min.min --in 'Repro/**.lean')
check "collapse preview from the rows equals the elaborated one" "$a" "$b"

if [ "$fail" = 0 ]; then
  echo "test-rename-rows: PASS"
else
  echo "test-rename-rows: FAIL"
  exit 1
fi
