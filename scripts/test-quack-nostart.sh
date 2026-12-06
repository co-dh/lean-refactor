#!/bin/sh
# test-quack-nostart.sh — a client that cannot reach a live server (another network namespace) fails fast with the
# locked message, starts no second duckdb and leaves `<db>.quack.err` as it was.
# The live server is a plain duckdb holding the db's lock; `.quack` names a port nobody listens on and a pid that is
# not in this /proc, as a server in another namespace looks from here.
set -eu
root=$(dirname "$(dirname "$(readlink -f "$0")")")
work=$(mktemp -d)
db="$work/t.duckdb"
holder=
cleanup() { [ -z "$holder" ] || kill "$holder" 2>/dev/null || true; rm -rf "$work"; }
trap cleanup EXIT
duckdb "$db" "create table t(x int)" >/dev/null
sleep 60 | duckdb "$db" >/dev/null 2>&1 &
holder=$!
sleep 1
printf '1 tok 999999\n%s\n' "$db" > "$db.quack"
echo sentinel > "$db.quack.err"
before=$(pgrep -fc "[d]uckdb $db" || true)
rc=0
"$root/scripts/lean-refactor" serve "$db" > "$work/out" 2>&1 || rc=$?
after=$(pgrep -fc "[d]uckdb $db" || true)
fail=0
[ "$rc" -ne 0 ] || { echo "FAIL: serve succeeded"; fail=1; }
grep -q "is locked by another process" "$work/out" || { echo "FAIL: no locked message"; cat "$work/out"; fail=1; }
[ "$(cat "$db.quack.err")" = sentinel ] || { echo "FAIL: .quack.err changed"; fail=1; }
[ "$before" = "$after" ] || { echo "FAIL: duckdb count $before -> $after"; fail=1; }
[ "$fail" -eq 0 ] && echo "PASS: test-quack-nostart"
exit "$fail"
