namespace Q

/-- A structure named like the namespace it is declared in: once `Q` is open, the token `Q` in an
    `open` names both the namespace `Q` and the structure's namespace `Q.Q`. -/
structure Q where
  n : Nat

def other : Nat := 1

end Q
