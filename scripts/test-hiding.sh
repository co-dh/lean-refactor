#!/bin/sh
# test-hiding.sh — regression test: rename/collapse edit EVERY form that names the declaration.
#
# `scripts/fixtures/hiding` writes `N.old` in `open N hiding …`, `open N (…)`, `open N renaming …`,
# `export N (…)` and as quoted names (`` `N.old ``, ``` ``N.old ```, ``` ``old ``` under `open N in`).
# Each operation runs on a fresh APPLIED copy (so the capped build checks the result elaborates):
#   (1) collapse N.old N.keep   — the entry goes from each list, the list/command with its last entry
#   (2) rename N.old N.fresh    — the entry is respelled in place
#   (3) rename N.old P.old      — the target leaves N: the entry goes, the uses name `P.old`
#   (4) a name literal naming the declaration in a form nothing can respell is a named error at EVERY site
set -e
root=$(dirname "$(dirname "$(readlink -f "$0")")")
fail=0
check() { case "$1" in *"$2"*) ;; *) echo "test-hiding: MISSING \`$2\` in $3"; fail=1 ;; esac; }
absent() { case "$1" in *"$2"*) echo "test-hiding: STILL PRESENT \`$2\` in $3"; fail=1 ;; esac; }
# fresh <dir>: a scratch copy of the fixture, built
fresh() {
  rm -rf "$1"; mkdir -p "$1"
  cp -r "$root/scripts/fixtures/hiding"/. "$1"/
  cp "$root/lean-toolchain" "$1"/
  (cd "$1" && "$root/scripts/cap" lake build -q Fix)
}
base=$(mktemp -d)
trap 'rm -rf "$base"' EXIT

fresh "$base/c"; cd "$base/c"
"$root/scripts/lean-refactor" collapse N.old N.keep --apply
f=$(cat Fix/H1.lean); check "$f" 'open N hiding keep
' H1; absent "$f" old H1
f=$(cat Fix/H2.lean); check "$f" 'open N
def h2' H2
f=$(cat Fix/O1.lean); check "$f" 'open N (keep)
def o1 : Nat := keep + keep' O1
f=$(cat Fix/R1.lean); check "$f" 'open N renaming keep → k
' R1; absent "$f" ' o' R1
f=$(cat Fix/R2.lean); check "$f" 'open N
def r2 : Nat := N.keep' R2
f=$(cat Fix/E1.lean); check "$f" 'export N (keep)' E1; check "$f" 'def e1 : Nat := N.keep + X.keep' E1
f=$(cat Fix/E2.lean); absent "$f" export E2; check "$f" 'def e2 : Nat := N.keep' E2
f=$(cat Fix/Q1.lean); check "$f" '[`N.keep, ``N.keep, ``keep, `N.keep, `old]' Q1

fresh "$base/r"; cd "$base/r"
"$root/scripts/lean-refactor" rename N.old N.fresh --apply
f=$(cat Fix/H1.lean); check "$f" 'open N hiding fresh keep' H1
f=$(cat Fix/H2.lean); check "$f" 'open N hiding fresh' H2
f=$(cat Fix/O1.lean); check "$f" 'open N (fresh keep)' O1
f=$(cat Fix/R1.lean); check "$f" 'open N renaming fresh → o, keep → k' R1
f=$(cat Fix/E1.lean); check "$f" 'export N (fresh keep)' E1
f=$(cat Fix/Q1.lean); check "$f" '[`N.fresh, ``N.fresh, ``fresh, `N.keep, `old]' Q1

fresh "$base/m"; cd "$base/m"
"$root/scripts/lean-refactor" rename N.old P.old --apply
f=$(cat Fix/H1.lean); check "$f" 'open N hiding keep' H1
f=$(cat Fix/H2.lean); check "$f" 'open N
' H2
f=$(cat Fix/O1.lean); check "$f" 'open N (keep)' O1
f=$(cat Fix/R1.lean); check "$f" 'open N renaming keep → k' R1
f=$(cat Fix/E1.lean); check "$f" 'export N (keep)' E1
f=$(cat Fix/Q1.lean); check "$f" '[`P.old, ``P.old, ``P.old, `N.keep, `old]' Q1

if [ "$fail" = 0 ]; then echo "test-hiding: PASS"; else echo "test-hiding: FAIL"; exit 1; fi
