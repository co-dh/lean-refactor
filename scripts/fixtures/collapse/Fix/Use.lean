import Lean
import Fix.Base

namespace Fix.Use
open Lean

@[app_unexpander Fix.Alg.RelSet.Edit.leqN] def unexpLeqN : PrettyPrinter.Unexpander
  | _ => throw ()

open Fix.Alg.RelSet

attribute [local simp] Edit.leqN

example : Edit.leqN 1 1 := Nat.le_refl 1

-- A plain `def`: the request is a step the proof takes, so it names the survivor.
theorem dSimp (a : Nat) : Edit.leqN a a := by simp [Edit.leqN]
theorem dSimpOnly (a : Nat) : Edit.leqN a a := by simp only [Edit.leqN.eq_def, Nat.le_refl]
theorem dUnfold (a : Nat) : Edit.leqN a a := by
  unfold Edit.leqN
  exact Nat.le_refl a
theorem dRw (a : Nat) : Edit.leqN a a := by
  rw [Edit.leqN]
  exact Nat.le_refl a
theorem dDsimp (a : Nat) : Edit.leqN a a := by
  dsimp only [Edit.leqN]
  exact Nat.le_refl a
theorem dAtOnly (a b : Nat) (h : Edit.leqN a b) : a ≤ b := by
  simp only [Edit.leqN] at h
  exact h
theorem dAt (a b : Nat) (h : Edit.leqN a b) : a ≤ b := by
  simp [Edit.leqN] at h
  exact h

-- An `abbrev` of the survivor: the request unfolds nothing, so it goes, and an emptied list with it.
theorem aSimp (a : Nat) : Edit.leqA a a := by simp [Edit.leqA, leRel]
theorem aSimpOnly (a : Nat) : Edit.leqA a a := by simp only [Edit.leqA, leRel, Nat.le_refl]
theorem aEmpty (a : Nat) : Edit.leqA a a := by
  simp only [Edit.leqA]
  exact leRel_refl a
theorem aUnfold (a : Nat) : Edit.leqA a a := by
  unfold Edit.leqA
  exact leRel_refl a
theorem aRw (a : Nat) : Edit.leqA a a := by
  rw [Edit.leqA]
  exact leRel_refl a
theorem aDsimp (a : Nat) : Edit.leqA a a := by
  dsimp only [Edit.leqA]
  exact leRel_refl a
theorem aAtOnly (a b : Nat) (h : Edit.leqA a b) : leRel a b := by
  simp only [Edit.leqA] at h
  exact h
theorem aAt (a b : Nat) (h : Edit.leqA a b) : leRel a b := by
  simp [Edit.leqA, leRel] at h
  simp [leRel]
  exact h

-- A theorem: the request is a rewrite rule, so it names the survivor.
theorem tSimp (a : Nat) : leRel a a := by simp [Edit.leqT]
theorem tSimpOnly (a : Nat) : leRel a a := by simp only [Edit.leqT, Nat.le_refl]
theorem tRw (a : Nat) : leRel a a := by
  rw [Edit.leqT]
  exact Nat.le_refl a
theorem tAt (a b : Nat) (h : leRel a b) : a ≤ b := by
  simp [Edit.leqT] at h
  exact h
end Fix.Use
