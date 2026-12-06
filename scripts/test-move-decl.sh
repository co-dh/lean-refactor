#!/bin/sh
# test-move-decl.sh — regression test for `lean-refactor move-decl dest d...`.
#
# `scripts/fixtures/move-decl` has `Fix/Base.lean` declare `Pt`, `Pt.sw`, an ANONYMOUS `instance : Inhabited Pt`
# and `Pt.keep`, which uses all three and stays though `Pt` prefixes its name.  Moving the first three into `Fix.Moved` leaves `Base` using declarations it no
# longer holds, so it must (a) import `Fix.Moved` itself — and then `Fix.Moved` must not import `Fix.Base`, a
# cycle — and (b) accept the instance by the name Lean generated for it, `Fix.instInhabitedPt`.  An importer
# of `Base` (`Fix/Use.lean`) also gets the destination.  The run is APPLIED, so the capped build checks it all.
#
# Builds the fixture in a scratch copy (so `.lake` never lands in the checked-in fixture).
set -e
root=$(dirname "$(dirname "$(readlink -f "$0")")")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -r "$root/scripts/fixtures/move-decl"/. "$work"/
cp "$root/lean-toolchain" "$work"/
cd "$work"
"$root/scripts/cap" lake build -q Fix
out=$("$root/scripts/lean-refactor" move-decl Fix/Moved.lean Fix.Pt Fix.Pt.sw Fix.instInhabitedPt --apply)
echo "$out"
base=$(cat Fix/Base.lean); moved=$(cat Fix/Moved.lean); use=$(cat Fix/Use.lean)

fail=0
check() {
  case "$1" in
    *"$2"*) ;;
    *) echo "test-move-decl: MISSING \`$2\`"; fail=1 ;;
  esac
}
absent() {
  case "$1" in
    *"$2"*) echo "test-move-decl: STILL PRESENT \`$2\`"; fail=1 ;;
  esac
}
check "$base" 'import Fix.Moved'
absent "$base" 'structure Pt'
absent "$base" 'instance'
check "$base" 'def Pt.keep : Pt := Pt.sw default'
check "$moved" 'structure Pt'
check "$moved" 'instance : Inhabited Pt'
absent "$moved" 'import Fix.Base'
check "$use" 'import Fix.Moved'
absent "$base$use" 'Moved.lean'

if [ "$fail" = 0 ]; then echo "test-move-decl: PASS"; else echo "test-move-decl: FAIL"; exit 1; fi
