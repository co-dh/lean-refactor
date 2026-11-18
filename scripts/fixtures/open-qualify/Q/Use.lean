import Q.Core

open Q

open Q in
def a (r : Q) : Nat := n r + other

namespace Sub
open Q
def b (r : Q) : Nat := n r + other
open Q (other) in
def c : Nat := other
def d (r : Q) : Nat := open Q in n r + other
open scoped Q in
def e : Nat := other
end Sub

open Lean in
def f : Nat := 0
