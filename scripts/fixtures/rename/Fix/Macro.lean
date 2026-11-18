import Fix.Base

namespace Fix.Macro

-- The ONLY mention of the field is a quotation, which is elaborated where the macro is used, so the
-- info trees record no reference here and no declaration of this file depends on it.  Staged by the
-- index's record of what the unrecorded identifier resolves to.
macro "pw" : term => `(Fix.Alg.PowerAllegory.powerObj)

end Fix.Macro
