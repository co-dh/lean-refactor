namespace N
abbrev inter (a b : Nat) : Nat := min a b
abbrev meet (a b : Nat) : Nat := min a b
def keep : Nat := 0
def dup : Nat := 0
end N

namespace M
def inter (a b : Bool) : Bool := a && b
end M
