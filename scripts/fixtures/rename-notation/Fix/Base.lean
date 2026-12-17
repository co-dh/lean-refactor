import Fix.Sup
open Lean

namespace Nat
def dbl (n : Nat) : Nat := 2 * n
end Nat

/-- A postfix notation over the renamed constant: its uses expand to `Nat.dbl` with no source range. -/
postfix:max "†" => Nat.dbl

/-- `sup% a⁺` is `a`: the `⁺` marks are read into the identifier's name and dropped here. -/
syntax (name := supTerm) "sup%" supIdent : term
macro_rules
  | `(sup% $x) => match x.raw.getId with
    | .str p s => pure (mkIdentFrom x.raw (.str p (s.replace "⁺" "")))
    | _ => Macro.throwUnsupported
