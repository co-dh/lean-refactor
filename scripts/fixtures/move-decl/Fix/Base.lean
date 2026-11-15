namespace Fix

structure Pt where
  x : Nat

def Pt.sw (p : Pt) : Pt := p

instance : Inhabited Pt := ⟨⟨0⟩⟩

/-- Stays behind under the moved `Pt`'s namespace, and uses everything that moved: a name prefix is not ownership. -/
def Pt.keep : Pt := Pt.sw default

end Fix
