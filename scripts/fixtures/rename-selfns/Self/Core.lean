namespace Self

/-- A structure named like the namespace it is declared in: inside `namespace Self` the token
    `Self` names the structure as a constant and `Self.Self` as a namespace. -/
structure Self where
  n : Nat
  val : Nat

def other : Nat := 1

namespace Self
def nub (r : Self) : Self := ⟨r.n, val r⟩
end Self

open Self in
def useIn (r : Self) : Nat := n r + Self.val r + other

end Self

namespace Self.Self
def twice (r : Self) : Nat := r.n + n r
end Self.Self
