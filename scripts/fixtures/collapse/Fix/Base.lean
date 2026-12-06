namespace Fix.Alg.RelSet

def leRel (a b : Nat) : Prop := a ≤ b

theorem leRel_refl (a : Nat) : leRel a a := Nat.le_refl a

theorem leRel_iff (a b : Nat) : leRel a b ↔ a ≤ b := Iff.rfl

namespace Edit

/-- The duplicate `collapse` removes (a plain `def`). -/
def leqN (a b : Nat) : Prop := a ≤ b

theorem leqN_refl (a : Nat) : leqN a a := Nat.le_refl a

/-- A duplicate that is an `abbrev` of the survivor. -/
abbrev leqA (a b : Nat) : Prop := leRel a b

/-- A duplicate theorem. -/
theorem leqT (a b : Nat) : leRel a b ↔ a ≤ b := Iff.rfl

end Edit
end Fix.Alg.RelSet
