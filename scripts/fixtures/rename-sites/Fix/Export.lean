import Fix.Base

namespace X
export N (keep)
end X

open N renaming keep → kept

def exported : Nat := X.keep + kept
