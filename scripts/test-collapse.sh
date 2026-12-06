#!/bin/sh
# test-collapse.sh — regression test for `lean-refactor collapse d r`.
#
# `scripts/fixtures/collapse` declares three duplicates of the survivors in `Fix.Alg.RelSet`: `Edit.leqN`
# (a plain `def` of `leRel`), `Edit.leqA` (an `abbrev` of it) and `Edit.leqT` (a theorem equal to
# `leRel_iff`), each named in `Fix/Use.lean` by every unfold request form — `simp`, `simp only`
# (with an equation lemma, with the list emptied), `unfold`, `rw`, `dsimp only`, `simp .. at h` — and
# `leqN` also inside attribute syntax (`@[app_unexpander …]`, `attribute [local simp] …`).
#   * a use is rewritten to the survivor in the shortest spelling that resolves at its site;
#   * an unfold request of an abbrev (reducible) goes, with the tactic when its `only` list empties; of a
#     def or a theorem (a step the proof takes) it names the survivor, equation lemmas included;
#   * a module edited since its build stops the collapse, naming it and the `lake build`, touching nothing.
# Each run is APPLIED, so the capped build checks the result elaborates.
set -e
root=$(dirname "$(dirname "$(readlink -f "$0")")")
fail=0
check() {
  case "$1" in
    *"$2"*) ;;
    *) echo "test-collapse: MISSING \`$2\`"; fail=1 ;;
  esac
}
absent() {
  case "$1" in
    *"$2"*) echo "test-collapse: STILL PRESENT \`$2\`"; fail=1 ;;
  esac
}
# fresh built copy of the fixture in `work`
fresh() {
  work=$(mktemp -d)
  cp -r "$root/scripts/fixtures/collapse"/. "$work"/
  cp "$root/lean-toolchain" "$work"/
  cd "$work"
  "$root/scripts/cap" lake build -q Fix
}
trap 'rm -rf "$work"' EXIT

# --- def: uses (attributes too) respelled, requests name the survivor
fresh
out=$("$root/scripts/lean-refactor" collapse Fix.Alg.RelSet.Edit.leqN Fix.Alg.RelSet.leRel --apply)
echo "$out"
base=$(cat Fix/Base.lean); use=$(cat Fix/Use.lean)
check "$base" 'theorem leqN_refl (a : Nat) : leRel a a := Nat.le_refl a'
absent "$base" 'leqN (a b'
absent "$base" 'The duplicate'
check "$use" '@[app_unexpander Alg.RelSet.leRel] def unexpLeqN'
check "$use" 'attribute [local simp] leRel'
check "$use" 'example : leRel 1 1 := Nat.le_refl 1'
check "$use" 'theorem dSimp (a : Nat) : leRel a a := by simp [leRel]'
check "$use" 'by simp only [leRel.eq_def, Nat.le_refl]'
check "$use" '  unfold leRel'
check "$use" '  rw [leRel]'
check "$use" '  dsimp only [leRel]'
check "$use" '  simp only [leRel] at h'
check "$use" '  simp [leRel] at h'
absent "$use" 'leqN'
absent "$use" 'Edit.leqN'

# --- abbrev: requests go, an emptied `only` list takes its tactic
fresh
out=$("$root/scripts/lean-refactor" collapse Fix.Alg.RelSet.Edit.leqA Fix.Alg.RelSet.leRel --apply)
echo "$out"
use=$(cat Fix/Use.lean)
check "$use" 'theorem aSimp (a : Nat) : leRel a a := by simp [leRel]'
check "$use" 'by simp only [leRel, Nat.le_refl]'
check "$use" 'theorem aAt (a b : Nat) (h : leRel a b) : leRel a b := by
  simp [leRel] at h'
absent "$use" 'leqA'
absent "$use" 'simp only []'
# each emptied request leaves the proof's remaining tactic and no tactic that rewrites nothing
check "$use" 'theorem aEmpty (a : Nat) : leRel a a := by

  exact leRel_refl a'
check "$use" 'theorem aUnfold (a : Nat) : leRel a a := by

  exact leRel_refl a'
check "$use" 'theorem aRw (a : Nat) : leRel a a := by

  exact leRel_refl a'
check "$use" 'theorem aDsimp (a : Nat) : leRel a a := by

  exact leRel_refl a'
check "$use" 'theorem aAtOnly (a b : Nat) (h : leRel a b) : leRel a b := by

  exact h'

# --- theorem: requests name the survivor
fresh
out=$("$root/scripts/lean-refactor" collapse Fix.Alg.RelSet.Edit.leqT Fix.Alg.RelSet.leRel_iff --apply)
echo "$out"
use=$(cat Fix/Use.lean); base=$(cat Fix/Base.lean)
check "$use" 'theorem tSimp (a : Nat) : leRel a a := by simp [leRel_iff]'
check "$use" 'by simp only [leRel_iff, Nat.le_refl]'
check "$use" '  rw [leRel_iff]'
check "$use" '  simp [leRel_iff] at h'
absent "$use" 'leqT'
absent "$base" 'leqT'

# --- a module edited since its build: the collapse stops, names it and the build, and edits nothing
fresh
echo '-- edited after the build' >> Fix/Base.lean
before=$(cat Fix/Base.lean Fix/Use.lean)
if err=$("$root/scripts/lean-refactor" collapse Fix.Alg.RelSet.Edit.leqN Fix.Alg.RelSet.leRel --apply 2>&1); then
  echo "test-collapse: collapse past an out-of-date module exited 0"; fail=1
fi
echo "$err"
check "$err" 'Fix.Base'
check "$err" 'lake build'
check "$err" 'collapse stopped'
[ "$before" = "$(cat Fix/Base.lean Fix/Use.lean)" ] || { echo "test-collapse: files changed after the stop"; fail=1; }

if [ "$fail" = 0 ]; then echo "test-collapse: PASS"; else echo "test-collapse: FAIL"; exit 1; fi
