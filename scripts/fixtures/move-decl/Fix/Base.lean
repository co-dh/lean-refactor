namespace Fix

structure Pt where
  x : Nat

def Pt.sw (p : Pt) : Pt := p

instance : Inhabited Pt := ⟨⟨0⟩⟩

/-- Stays behind, and uses everything that moved. -/
def keep : Pt := Pt.sw default

end Fix
