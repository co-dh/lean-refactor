import Fix.Base

def a : Nat := 1

-- a site of `Nat.dbl` and an identifier whose text is no name (`a⁺`) in one command
def u1 : Nat := Nat.dbl (sup% a⁺)

-- dot notation on a term and on a local, and the postfix notation
def u2 (n : Nat) : Nat := n.dbl + (3 : Nat).dbl + n†

-- an `open … renaming` alias
open Nat renaming dbl → d2 in
def u3 : Nat := d2 1

-- an `export` alias
export Nat (dbl)
def u4 : Nat := dbl 4
