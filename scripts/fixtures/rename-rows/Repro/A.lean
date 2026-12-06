namespace N
abbrev inter (a b : Nat) : Nat := min a b
end N

infixl:70 " ⊓⊓ " => Min.min
