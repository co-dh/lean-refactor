import Fix.Base

open N hiding inter

def hid : Nat := N.inter 1 2
def twice : Nat := N.inter 1 2 + N.inter 3 4
def bad : Nat → Nat → Nat := fun min Min => N.inter min Min
