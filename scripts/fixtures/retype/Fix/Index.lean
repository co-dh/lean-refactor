import Fix.Base

/-! A list index compared with a retyped count stays `Nat`: `n > i` fixes `>`'s type argument through `n`
alone, so it asks nothing of `i`.  A type argument no other operand fixes (`Prod.mk`'s `α`) is a real
expected type, and a `variable (e)` that only re-brackets `e` is no declaration wanting it. -/

def index (n : Nat) (xs : List Nat) (h : ∀ i : Nat, n > i → i < xs.length) : Vec := mk n
def pair (n : Nat) (s : String) : USize × String := (n, s)
def bump (n : Nat) : USize := n + 1

section
variable {e : Nat}
variable (e)
def rebound : USize := e
end
