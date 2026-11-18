import Self.Core

-- The second `Self` opens `Self.Self` through the first; the first opens only `Self`.
open Self Self

def a (r : Self.Self) : Nat := n r + Self.n r + r.val

-- The local `n` shadows the global, so `Self.n` cannot become `n` here.
def shadow {n : Nat} (r : Self.Self) : Nat := Self.n r + n

-- An unhygienic notation body is read under the locals of each use: only the full name is safe.
set_option hygiene false in
notation "nOf(" r ")" => Self.n r
def viaNotation {n : Nat} (r : Self.Self) : Nat := nOf(r) + n

-- Here the body's `n` resolves to `Self.Self.n` in its own scope, but every use reads it as a local.
set_option hygiene false in
local notation "nPlus" => n + 1
def viaLocal (n : Nat) : Nat := nPlus

-- A pattern variable named like the field binds a local; it is no use of the field.
def pat : Option Nat → Nat
  | some n => n
  | none => 0

namespace Other
def _root_.Self.Self.rows (r : Self.Self) : Nat := r.n
end Other

namespace Self
def b (r : Self) : Nat := Self.n r + r.rows + (nub r).n
end Self

-- `Self.Self` is already open here, so this `Self` opens nothing the batch moves.
open Lean Self in
def c : Nat := other
