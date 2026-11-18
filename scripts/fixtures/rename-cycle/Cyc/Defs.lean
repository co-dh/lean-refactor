namespace Cyc

-- a 2-cycle p ↔ q, a 3-cycle r → s → t → r, a chain u → v → w; each value says which declaration it was
def p : Nat := 1
def q : Nat := 2
def r : Nat := 3
def s : Nat := 4
def t : Nat := 5
def u : Nat := 6
def v : Nat := 7

def sum : Nat := p + q + r + s + t + u + v
example : p = 1 := rfl
example : q = 2 := rfl

end Cyc
