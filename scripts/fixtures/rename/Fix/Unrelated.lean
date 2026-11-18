import Fix.Base

namespace Fix.Unrelated
open Fix.Alg

-- `powerObj` as a local and as the OTHER class's field: the text holds the renamed field's short name,
-- the elaboration recorded what each one is, and none is `PowerAllegory.powerObj`.  Not staged.
def viaLocal (powerObj : Nat) : Nat := powerObj + 1

def other {α : Type} (h : HasPowerObject α) (a : α) : α := h.powerObj a

end Fix.Unrelated
