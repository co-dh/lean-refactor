namespace Fix

def slow (n : Nat) : Nat := n + 0

def fast (n : Nat) : Nat := n

/-- The registration below is the only use of this theorem. -/
@[csimp]
theorem slow_eq_fast : @slow = @fast := by
  funext n; simp [slow, fast]

unsafe def specImpl (n : Nat) : Nat := n

@[implemented_by specImpl]
def spec (n : Nat) : Nat := n

theorem helper (n : Nat) : n + 0 = n := rfl

private theorem priv (n : Nat) : n + 0 = n := by simp only [helper]

/-- A structure has no `declSig`. -/
@[class]
structure S where
  x : Nat

end Fix
