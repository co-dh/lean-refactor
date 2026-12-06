#!/bin/sh
# test-open-qualify.sh — regression test for `open-qualify`.
#
# `scripts/fixtures/open-qualify` declares `structure Q` inside `namespace Q` and opens `Q` at the top,
# after which every later `open Q` resolves to BOTH `Q` and `Q.Q`.  `open-qualify` must:
#   * write each such token as one token per namespace, each resolving to it alone (`_root_.Q Q.Q`),
#     in `open`, `open … in` (command and term), `open scoped`;
#   * write `open Q (other)` as the one namespace its names come from (`_root_.Q (other)`);
#   * leave a token with one interpretation alone (the first `open Q`, `open Lean in`);
#   * print in the preview exactly the edits the apply writes, build, and find nothing on a rerun.
set -e
root=$(dirname "$(dirname "$(readlink -f "$0")")")
mkdir -p /data/tmp
work=$(mktemp -d -p /data/tmp)
trap 'rm -rf "$work"' EXIT
cp -r "$root/scripts/fixtures/open-qualify"/. "$work"/
cp "$root/lean-toolchain" "$work"/
cd "$work"
"$root/scripts/cap" lake build -q Q

fail=0
check() {
  case "$1" in
    *"$2"*) ;;
    *) echo "test-open-qualify: MISSING \`$2\`"; fail=1 ;;
  esac
}

"$root/scripts/lean-refactor" open-qualify > preview 2>&1 || { cat preview; echo "test-open-qualify: preview failed"; fail=1; }
"$root/scripts/lean-refactor" open-qualify --apply > applied 2>&1 || { cat applied; echo "test-open-qualify: apply failed"; fail=1; }
[ "$(grep -c ' -> ' preview)" = "$(grep -c ' -> ' applied)" ] || { echo "test-open-qualify: preview and apply list different edits"; fail=1; }
check "$(cat applied)" 'build passed'
[ "$(grep -c ' -> ' applied)" = 5 ] || { cat applied; echo "test-open-qualify: expected 5 edits"; fail=1; }

use=$(cat Q/Use.lean)
check "$use" 'import Q.Core

open Q

open _root_.Q Q.Q in
def a'
check "$use" 'namespace Sub
open _root_.Q Q.Q
'
check "$use" 'open _root_.Q (other) in'
check "$use" 'def d (r : Q) : Nat := open _root_.Q Q.Q in n r + other'
check "$use" 'open scoped _root_.Q Q.Q in'
check "$use" 'open Lean in'

"$root/scripts/lean-refactor" open-qualify > rerun 2>&1 || true
check "$(cat rerun)" 'is affected'

if [ "$fail" = 0 ]; then echo "test-open-qualify: PASS"; else echo "test-open-qualify: FAIL"; exit 1; fi
