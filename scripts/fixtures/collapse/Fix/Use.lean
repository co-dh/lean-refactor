import Lean
import Fix.Base

namespace Fix.Use
open Lean

@[app_unexpander Fix.Alg.RelSet.Edit.leqN] def unexpLeqN : PrettyPrinter.Unexpander
  | _ => throw ()

open Fix.Alg.RelSet

attribute [local simp] Edit.leqN

example : Edit.leqN 1 1 := Nat.le_refl 1


-- Unfold requests are deleted, not respelled: the survivor is already in every term.
theorem unfSimp (a : Nat) : a ≤ a := by simp [Edit.leqN]
theorem unfSimpOnly (a : Nat) : a ≤ a := by simp only [Edit.leqN.eq_def, Nat.le_refl, Edit.leqN]
theorem unfUnfold (a : Nat) : Edit.leqN a a := by
  unfold Edit.leqN
  exact Nat.le_refl a
end Fix.Use
