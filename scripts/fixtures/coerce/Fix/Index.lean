import Fix.Base

/-! `v.count > i` meets USize only through `>`'s type argument, which `v.count` fixes: no conversion is
written, so the list index `i` is never made a `USize`. -/

def index (v : Vec) (xs : List Nat) : Prop := ∀ i : Nat, v.count > i → xs[i]? = some 0
