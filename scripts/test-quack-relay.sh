#!/bin/sh
# test-quack-relay.sh — a client whose Quack server is not directly reachable (as from a Claude Code sandbox, whose
# only exit is its HTTP proxy) reaches it through a CONNECT tunnel: `lean-refactor serve` (pings), `idx-sql`, and a
# proxy that refuses CONNECT fails naming the settings entry that fixes it.
# The server is real; `.quack` is rewritten to name a port nobody listens on, and the fake proxy (a CONNECT handler
# that logs the request and joins it to the real server) stands for the sandbox proxy, so the direct probe fails
# and the relay path runs.  Run it with `lean-refactor` built: `lake build lean-refactor`.
set -eu
root=$(dirname "$(dirname "$(readlink -f "$0")")")
bin="$root/.lake/build/bin/lean-refactor"
work=$(mktemp -d)
db="$work/t.duckdb"
fail=0
cleanup() { pkill -f "[s]ocat TCP-LISTEN:4011[12]" || true; [ -z "${pid:-}" ] || kill "$pid" || true; pkill -f "[s]leep 300" || true; rm -rf "$work"; }
trap cleanup EXIT
duckdb -no-agent "$db" "create table t(x int); insert into t values (42)" >/dev/null
real=40200; tok=tok$$
# a plain duckdb is the server (starting one needs the real network): its stdin is held open by `sleep`
{ echo "LOAD httpfs; LOAD quack; SELECT * FROM quack_serve('quack:localhost:$real', token = '$tok');"; sleep 300; } | duckdb -no-agent "$db" > "$work/server.log" 2>&1 &
pid=$!
sleep 1
grep -q "quack:localhost:$real" "$work/server.log" || { echo "FAIL the test server did not start:"; cat "$work/server.log"; exit 1; }
fake=40222
printf '%s %s %s\n%s\n' "$fake" "$tok" "$pid" "$db" > "$db.quack"
cat > "$work/connect.sh" <<EOF
#!/bin/sh
IFS= read -r req; echo "\$req" >> "$work/proxy.log"
while IFS= read -r h && [ "\$h" != "\$(printf '\r')" ]; do echo "\$h" >> "$work/proxy.log"; done
printf 'HTTP/1.1 200 Connection established\r\n\r\n'
exec socat - TCP:localhost:$real
EOF
cat > "$work/refuse.sh" <<EOF
#!/bin/sh
IFS= read -r req
printf 'HTTP/1.1 403 Forbidden\r\nX-Proxy-Error: blocked-by-allowlist\r\n\r\n'
EOF
socat TCP-LISTEN:40111,bind=127.0.0.1,reuseaddr,fork EXEC:"sh $work/connect.sh" &
socat TCP-LISTEN:40112,bind=127.0.0.1,reuseaddr,fork EXEC:"sh $work/refuse.sh" &
sleep 0.5
check() { # NAME WANT-RC WANT-TEXT CMD...
  name=$1; want=$2; text=$3; shift 3
  rc=0; "$@" > "$work/out" 2>&1 || rc=$?
  if [ "$rc" -ne "$want" ] || ! grep -q -- "$text" "$work/out"; then
    echo "FAIL $name: exit $rc (want $want), output lacks '$text':"; cat "$work/out"; fail=1
  else echo "ok   $name"; fi
}
export http_proxy=http://u:pw@127.0.0.1:40111
check serve 0 "serving $db on quack:localhost:$fake" "$bin" serve "$db"
check idx-sql 0 '"x":42' "$root/scripts/idx-sql" --no-refresh --db "$db" "select x from t"
grep -q "CONNECT localhost:$fake" "$work/proxy.log" || { echo "FAIL proxy log has no CONNECT localhost:$fake"; fail=1; }
grep -qi "Proxy-Authorization: Basic dTpwdw==" "$work/proxy.log" || { echo "FAIL proxy log has no Basic u:pw"; fail=1; }
export http_proxy=http://u:pw@127.0.0.1:40112
check refused 1 'allowedDomains' "$bin" serve "$db"
check refused-idx-sql 1 'allowedDomains' "$root/scripts/idx-sql" --no-refresh --db "$db" "select 1"
# a reachable server is used directly even when a proxy is set: no relay
printf '%s %s %s\n%s\n' "$real" "$tok" "$pid" "$db" > "$db.quack"
export http_proxy=http://u:pw@127.0.0.1:1
check direct 0 "quack:localhost:$real" "$bin" serve "$db"
# only this test's relays: other agents' sandboxed relays are visible from the host pid namespace
left=$(pgrep -fc "[s]ocat TCP-LISTEN:[0-9]*,bind=127.0.0.1,reuseaddr,fork PROXY:127.0.0.1:localhost:$fake," || true)
[ "$left" = 0 ] || { echo "FAIL $left relay socat left running"; fail=1; }
exit $fail
