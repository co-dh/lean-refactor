import Cyc.Defs

open Cyc

example : p = 1 := rfl
example : Cyc.q = 2 := rfl
example : r = 3 := rfl
example : s = 4 := rfl
example : t = 5 := rfl
example : u = 6 := rfl
example : Cyc.v = 7 := rfl

#guard p == 1
#eval r
#print axioms u
