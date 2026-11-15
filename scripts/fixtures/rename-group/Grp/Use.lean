module

public import Grp.Old.A
-- import Grp.Old.B: a comment, not an import, so it stays
import all Grp.Old.B

public def Grp.use : Nat := Grp.a + Grp.b
