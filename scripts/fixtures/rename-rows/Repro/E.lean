import Repro.A

namespace M
def inter (a b : Bool) : Bool := a && b
end M

open N M

def k : Nat := inter 1 2
