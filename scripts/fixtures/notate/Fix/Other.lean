namespace Fix.Other

-- Spells the short name `powerObj` but does not import `Fix.Base`: `PowerAllegory.powerObj` is not
-- visible here, so a repository-wide `notate` must skip this file, never fail on it.
def powerObj (n : Nat) : Nat := n + 1

def twice : Nat := powerObj (powerObj 0)

end Fix.Other
