#!/bin/sh
# test-schema-newer.sh — a lean-refactor whose schema is older than the index's refuses the index and leaves it whole.
# Two binaries sharing one db (a dev checkout and the installed copy) used to delete each other's index on every call,
# so each call re-extracted every module and a caller with a timeout never saw a commit.
# The index is stamped one version ahead with SQL, standing in for the newer binary that wrote it.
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
cp -r "$root/scripts/fixtures/idxattr"/. "$work"/
cp "$root/lean-toolchain" "$work"/
cd "$work"
"$root/scripts/cap" lake build -q Fix
started=1
"$root/scripts/lean-refactor" index --full >/dev/null
q() { "$root/scripts/idx-sql" --no-refresh --list "$1"; }

fail=0
check() {
  [ "$2" = "$3" ] || { echo "test-schema-newer: $1: got \`$2\`, want \`$3\`"; fail=1; }
}
before=$(q "select count(*) from decl_info")
newer=$(( $(q "select value from meta where key = 'schema_version'") + 1 ))
q "update meta set value = '$newer' where key = 'schema_version'" >/dev/null
rc=0
"$root/scripts/lean-refactor" index > "$work/out" 2>&1 || rc=$?
check "index exit" "$rc" "1"
grep -q "index schema $newer is newer than schema" "$work/out" || { echo "test-schema-newer: no newer-schema error in:"; cat "$work/out"; fail=1; }
check "rows kept" "$(q "select count(*) from decl_info")" "$before"
check "version kept" "$(q "select value from meta where key = 'schema_version'")" "$newer"

if [ "$fail" = 0 ]; then
  echo "test-schema-newer: PASS"
else
  echo "test-schema-newer: FAIL"
  exit 1
fi
