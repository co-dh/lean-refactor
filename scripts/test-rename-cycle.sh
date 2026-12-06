#!/bin/sh
# test-rename-cycle.sh — regression test for a `lean-refactor rename` batch whose targets are other
# pairs' sources.  The batch is one simultaneous substitution, so in ONE call
#   a 2-cycle  p → q, q → p          swaps the two,
#   a 3-cycle  r → s, s → t, t → r   rotates the three,
#   a chain    u → v, v → w          shifts both, w being new.
# It used to panic ("duplicate normalized declaration name"): the spelling check added each target to
# the environment to resolve against, and a target the file already declares cannot be added twice.
# Each declaration's value says which one it was, and `rfl` examples in both files pin it, so the
# applied build checks every use followed its declaration; `#guard`, `#eval` and `#print axioms` uses
# check that staging, which elaborates those commands without running them, still sees their uses.
#
# Builds the fixture in a scratch copy (so `.lake` never lands in the checked-in fixture).
set -e
root=$(dirname "$(dirname "$(readlink -f "$0")")")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp -r "$root/scripts/fixtures/rename-cycle"/. "$work"/
cp "$root/lean-toolchain" "$work"/
cd "$work"
"$root/scripts/cap" lake build -q Cyc

fail=0
check() {
  case "$1" in
    *"$2"*) ;;
    *) echo "test-rename-cycle: MISSING \`$2\`"; fail=1 ;;
  esac
}
"$root/scripts/lean-refactor" rename Cyc.p Cyc.q Cyc.q Cyc.p  Cyc.r Cyc.s Cyc.s Cyc.t Cyc.t Cyc.r \
  Cyc.u Cyc.v Cyc.v Cyc.w --apply || { echo "test-rename-cycle: rename exited nonzero"; fail=1; }
defs=$(cat Cyc/Defs.lean); use=$(cat Cyc/Use.lean)
check "$defs" 'def q : Nat := 1
def p : Nat := 2
def s : Nat := 3
def t : Nat := 4
def r : Nat := 5
def v : Nat := 6
def w : Nat := 7'
check "$defs" 'def sum : Nat := q + p + s + t + r + v + w'
check "$defs" 'example : q = 1 := rfl
example : p = 2 := rfl'
check "$use" 'example : q = 1 := rfl
example : Cyc.p = 2 := rfl
example : s = 3 := rfl
example : t = 4 := rfl
example : r = 5 := rfl
example : v = 6 := rfl
example : Cyc.w = 7 := rfl'
# Staging elaborates these commands without running them; their uses must still be found.
check "$use" '#guard q == 1
#eval s
#print axioms v'

if [ "$fail" = 0 ]; then echo "test-rename-cycle: PASS"; else echo "test-rename-cycle: FAIL"; exit 1; fi
