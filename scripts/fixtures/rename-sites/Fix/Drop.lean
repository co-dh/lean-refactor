import Fix.Base

open N hiding meet
def hidden : Nat := N.meet 1 2

open N (meet keep)
def pair : Nat := meet 1 keep

open N (meet) in
def alone : Nat := meet 1 2

open N hiding dup
def gone : Nat := N.dup + keep
