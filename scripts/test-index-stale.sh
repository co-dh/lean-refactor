#!/bin/sh
# test-index-stale.sh — reading an index never rebuilds it.
# (1) A lean-refactor whose schema is older than the index's refuses the index and leaves it whole.  Two binaries
#     sharing one db (a dev checkout and the installed copy) used to delete each other's index on every call, so each
#     call re-extracted every module and a caller with a 120 s timeout never saw a commit.
# (2) `stale` names what `index` would redo and changes nothing: an index of an older schema in one line, a module
#     rebuilt since by name; idx-sql prints that report on stderr and the rows on stdout.
# The schema is stamped with SQL, standing in for the other binary that wrote the index.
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
  [ "$2" = "$3" ] || { echo "test-index-stale: $1: got \`$2\`, want \`$3\`"; fail=1; }
}
has() {
  grep -q "$2" "$3" || { echo "test-index-stale: $1: no \`$2\` in:"; cat "$3"; fail=1; }
}
before=$(q "select count(*) from decl_info")
version=$(q "select value from meta where key = 'schema_version'")
# stdout alone: cap reports its profile on stderr
stale() { "$root/scripts/lean-refactor" stale > "$work/out" 2> "$work/stale.err"; }

stale
check "current index" "$(cat "$work/out")" ""
echo "def Fix.touched : Nat := 1" >> Fix/Attr.lean
"$root/scripts/cap" lake build -q Fix
stale
has "rebuilt module" "^stale Fix.Attr$" "$work/out"
"$root/scripts/idx-sql" --list "select count(*) from decl_info" > "$work/rows" 2> "$work/err"
check "idx-sql rows" "$(cat "$work/rows")" "$before"
has "idx-sql report" "^stale Fix.Attr$" "$work/err"
"$root/scripts/lean-refactor" index >/dev/null
before=$(q "select count(*) from decl_info")

q "update meta set value = '$((version - 1))' where key = 'schema_version'" >/dev/null
stale
has "older schema" "holds no rows of schema $version" "$work/out"
check "older version kept" "$(q "select value from meta where key = 'schema_version'")" "$((version - 1))"

q "update meta set value = '$((version + 1))' where key = 'schema_version'" >/dev/null
rc=0
"$root/scripts/lean-refactor" index > "$work/out" 2>&1 || rc=$?
check "index exit" "$rc" "1"
has "newer schema" "index schema $((version + 1)) is newer than schema $version" "$work/out"
check "rows kept" "$(q "select count(*) from decl_info")" "$before"
check "newer version kept" "$(q "select value from meta where key = 'schema_version'")" "$((version + 1))"

if [ "$fail" = 0 ]; then
  echo "test-index-stale: PASS"
else
  echo "test-index-stale: FAIL"
  exit 1
fi
