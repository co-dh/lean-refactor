#!/bin/sh
# test-retype-red.sh — regression test: `retype` never edits an importer of a module that does not build.
#
# `scripts/fixtures/retype-red`: `Fix/Imp.lean` imports `Fix/Red.lean` and has a site a retype would fix.
# `Red` is built green, then replaced by a red version, so its `.olean` is stale.  `--in Fix/Imp.lean`
# leaves `Red` out of the selection, so nothing rebuilds it before `Imp` is elaborated: the run must
# stop naming `Fix.Red`, exit 1, and leave `Imp` as it was.
#
# Builds the fixture in a scratch copy (so `.lake` never lands in the checked-in fixture).
set -e
root=$(dirname "$(dirname "$(readlink -f "$0")")")
work=$(mktemp -d "${TMPDIR:-/tmp}/test-retype-red.XXXXXX")
trap 'rm -rf "$work"' EXIT
cp -r "$root/scripts/fixtures/retype-red"/. "$work"/
cp "$root/lean-toolchain" "$work"/
cd "$work"
"$root/scripts/cap" lake build -q Fix.Red
cp Fix/Red.broken Fix/Red.lean
original=$(cat Fix/Imp.lean)
set +e
log=$("$root/scripts/lean-refactor" retype Nat USize --apply --in Fix/Imp.lean 2>&1)
status=$?
set -e
echo "$log"

fail=0
[ "$status" = 1 ] || { echo "test-retype-red: --apply exited $status, expected 1"; fail=1; }
[ "$(cat Fix/Imp.lean)" = "$original" ] || { echo "test-retype-red: Fix/Imp.lean was edited"; fail=1; }
check() {
  case "$1" in
    *"$2"*) ;;
    *) echo "test-retype-red: MISSING \`$2\`"; fail=1 ;;
  esac
}
check "$log" 'Fix/Imp.lean: imports Fix.Red, which does not build'
check "$log" 'stopped: Fix.Red does not build'

if [ "$fail" = 0 ]; then echo "test-retype-red: PASS"; else echo "test-retype-red: FAIL"; exit 1; fi
