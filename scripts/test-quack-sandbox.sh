#!/bin/sh
# test-quack-sandbox.sh — a client outside the host pid namespace (a Claude Code sandboxed command, whose processes die
# with it) never starts a Quack server: with no server it fails naming the idx-sql command that starts one on the host;
# with a `.quack` whose port answers neither directly nor through the proxy (CONNECT 502, as the sandbox proxy answers
# for a port nobody listens on) it reports the stale server file, and does not blame allowedDomains.  On the host the
# same stale file is replaced by a fresh server.
# The client runs in the test's own pid namespace when the test already runs in one (the sandbox), else under
# `unshare -rpf --mount-proc`; a host where neither works FAILS.  Run it with `lean-refactor` built.
set -eu
root=$(dirname "$(dirname "$(readlink -f "$0")")")
work=$(readlink -f "$(mktemp -d)")
db="$work/t.duckdb"
fail=0
cleanup() { pkill -f "[s]ocat TCP-LISTEN:40311" || true; "$root/scripts/lean-refactor" serve --stop "$db" || true; rm -rf "$work"; }
trap cleanup EXIT
cd "$root"
duckdb -no-agent "$db" "create table t(x int)" >/dev/null
host=false
if [ "$(readlink /proc/self/ns/pid)" = "pid:[4026531836]" ]; then
  host=true
  unshare -rpf --mount-proc true || { echo "FAIL unshare -rpf --mount-proc is not permitted: no non-host pid namespace to test in"; exit 1; }
  ns="unshare -rpf --mount-proc"
else
  ns=
fi
# a proxy answering CONNECT as the sandbox proxy does for a localhost port with no listener (measured 2026-12-07)
cat > "$work/gone.sh" <<'EOF'
#!/bin/sh
IFS= read -r req
# read the whole request first: closing on unread input resets the connection before the client reads the answer
while IFS= read -r h && [ "$h" != "$(printf '\r')" ]; do :; done
printf 'HTTP/1.1 502 Bad Gateway\r\n\r\n'
EOF
socat TCP-LISTEN:40311,bind=127.0.0.1,reuseaddr,fork EXEC:"sh $work/gone.sh" 2>"$work/proxy.err" &
sleep 0.5
cmd="$root/scripts/idx-sql --no-refresh --db $db \"select 1\""
check() { # NAME QUACK-CONTENT-OR-EMPTY WANT-STALE(0/1) CMD...
  name=$1; quack=$2; stale=$3; shift 3
  rm -f "$db.quack"
  [ -z "$quack" ] || printf '%s\n%s\n' "$quack" "$db" > "$db.quack"
  rc=0; $ns "$@" > "$work/out" 2>&1 || rc=$?
  bad=
  [ "$rc" -ne 0 ] || bad="exit 0"
  grep -qF -- "$cmd" "$work/out" || bad="$bad; no host command '$cmd'"
  grep -q "would die with this command, so none is started" "$work/out" || bad="$bad; no namespace reason"
  ! grep -q allowedDomains "$work/out" || bad="$bad; blames allowedDomains"
  if [ "$stale" = 1 ]; then
    grep -qF "$db.quack is a stale server file: its server (port 40399, pid 999999)" "$work/out" || bad="$bad; no stale file/port"
    grep -q "started in another namespace" "$work/out" || bad="$bad; no 'started in another namespace'"
    grep -q "502 Bad Gateway" "$work/out" || bad="$bad; no proxy status"
    [ "$(head -1 "$db.quack")" = "$quack" ] || bad="$bad; .quack rewritten"
  else
    [ ! -e "$db.quack" ] || bad="$bad; .quack written"
  fi
  if [ -n "$bad" ]; then echo "FAIL $name: $bad"; cat "$work/out"; fail=1; else echo "ok   $name"; fi
}
check no-server "" 0 "$root/scripts/lean-refactor" serve "$db"
export http_proxy=http://u:pw@127.0.0.1:40311
check stale-serve "40399 tok 999999" 1 "$root/scripts/lean-refactor" serve "$db"
check stale-idx-sql "40399 tok 999999" 1 "$root/scripts/idx-sql" --no-refresh --db "$db" "select 1"
left=$(pgrep -fc "[d]uckdb -agent -json -init .*$db" || true)
[ "$left" = 0 ] || { echo "FAIL $left Quack server(s) started for $db"; fail=1; }
if $host; then
  printf '%s\n%s\n' "40399 tok 999999" "$db" > "$db.quack"
  rc=0; "$root/scripts/lean-refactor" serve "$db" > "$work/out" 2>&1 || rc=$?
  if [ "$rc" -eq 0 ] && grep -q "serving $db on quack:localhost:" "$work/out" && [ "$(head -1 "$db.quack" | cut -d' ' -f1)" != 40399 ]
  then echo "ok   host-restart"; else echo "FAIL host-restart: exit $rc"; cat "$work/out"; fail=1; fi
  # idx-sql over a stale `.quack`, directly (no proxy) and through the 502 proxy: restarts and answers
  "$root/scripts/lean-refactor" serve --stop "$db"
  printf '%s\n%s\n' "40399 tok 999999" "$db" > "$db.quack"
  rc=0; env -u http_proxy "$root/scripts/idx-sql" --no-refresh --db "$db" "select 42 as x" > "$work/out" 2>&1 || rc=$?
  if [ "$rc" -eq 0 ] && grep -q '"x":42' "$work/out"; then echo "ok   host-restart-idx-sql-direct"
  else echo "FAIL host-restart-idx-sql-direct: exit $rc"; cat "$work/out"; fail=1; fi
  "$root/scripts/lean-refactor" serve --stop "$db"
  printf '%s\n%s\n' "40399 tok 999999" "$db" > "$db.quack"
  rc=0; "$root/scripts/idx-sql" --no-refresh --db "$db" "select 42 as x" > "$work/out" 2>&1 || rc=$?
  if [ "$rc" -eq 0 ] && grep -q '"x":42' "$work/out"; then echo "ok   host-restart-idx-sql-proxy"
  else echo "FAIL host-restart-idx-sql-proxy: exit $rc"; cat "$work/out"; fail=1; fi
else
  echo "note host-restart runs only on the host (this run is in $(readlink /proc/self/ns/pid))"
fi
[ "$fail" -eq 0 ] && echo "PASS: test-quack-sandbox"
exit "$fail"
