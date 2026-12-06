#!/bin/sh
# test-quack-nostart.sh — a client that cannot reach a live server fails fast with the locked message and exit 1,
# starts no second duckdb and leaves `<db>.quack.err` as it was.
# The live server is a plain duckdb holding the db's lock; `.quack` names a port nobody listens on and a pid that is
# not in this /proc (as a server in another namespace looks from here), or is missing.  The third case runs the
# client in its own pid namespace (`unshare -rpf --mount-proc`), where `/proc/locks` hides the holder's lock as it
# does inside the Claude Code Bash sandbox; it needs user namespaces, so it is SKIPPED, loudly, where unshare fails.
set -eu
root=$(dirname "$(dirname "$(readlink -f "$0")")")
work=$(mktemp -d)
db="$work/t.duckdb"
holder=
cleanup() { [ -z "$holder" ] || kill "$holder" 2>/dev/null || true; rm -rf "$work"; }
trap cleanup EXIT
duckdb "$db" "create table t(x int)" >/dev/null
sleep 120 | duckdb "$db" >/dev/null 2>&1 &
holder=$!
sleep 1
fail=0
# check NAME QUACK-CONTENT-OR-EMPTY WRAPPER...: one client run against the held db
check() {
  name=$1; quack=$2; shift 2
  rm -f "$db.quack"
  [ -z "$quack" ] || printf '%s\n%s\n' "$quack" "$db" > "$db.quack"
  echo sentinel > "$db.quack.err"
  before=$(pgrep -fc "[d]uckdb $db" || true)
  rc=0
  "$@" "$root/scripts/lean-refactor" serve "$db" > "$work/out" 2>&1 || rc=$?
  after=$(pgrep -fc "[d]uckdb $db" || true)
  [ "$rc" -eq 1 ] || { echo "FAIL $name: exit $rc, want 1"; cat "$work/out"; fail=1; }
  grep -q "is locked by another process" "$work/out" || { echo "FAIL $name: no locked message"; cat "$work/out"; fail=1; }
  grep -q "run this command outside the sandbox" "$work/out" || { echo "FAIL $name: no fix in message"; fail=1; }
  [ -z "$quack" ] || grep -q "port 1, pid 999999) does not answer this process (.*exit" "$work/out" ||
    { echo "FAIL $name: message names no port/pid or no ping stderr"; cat "$work/out"; fail=1; }
  [ "$(cat "$db.quack.err")" = sentinel ] || { echo "FAIL $name: .quack.err changed"; fail=1; }
  [ "$before" = "$after" ] || { echo "FAIL $name: duckdb count $before -> $after"; fail=1; }
}
check dead-server "1 tok 999999"
check no-quack ""
if unshare -rpf --mount-proc true 2>/dev/null; then
  check pid-namespace "1 tok 999999" unshare -rpf --mount-proc
else
  echo "SKIP pid-namespace: unshare -rpf --mount-proc is not permitted here (the sandbox); run this test outside it"
fi
[ "$fail" -eq 0 ] && echo "PASS: test-quack-nostart"
exit "$fail"
