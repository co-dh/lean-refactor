import Lean
open Lean Parser

/-! Lean's identifier, then the `⁺` marks that follow it with no space, kept in the name, as rel's program
    grammar reads `L⁺`: the identifier's name is `a⁺`, a text no name literal reads. -/

partial def supEnd (c : InputContext) (e : String.Pos.Raw) : String.Pos.Raw :=
  if c.get e == '⁺' then supEnd c (c.next e) else e

def supIdentFn (p : ParserFn) : ParserFn := fun c s =>
  let s := p c s
  if s.hasError then s else match s.stxStack.back with
    | .ident (.original lead b trail e) _ (.str q t) pre =>
      let e' := supEnd c e
      if trail.isEmpty && e' != e then
        let s := (s.popSyntax).setPos e'
        let s := whitespace c s
        s.pushSyntax (.ident (.original lead b (c.substring e' s.pos) s.pos) (c.substring b e') (.str q (t ++ c.extract e e')) pre)
      else s
    | _ => s

def supIdent : Parser := { ident with fn := supIdentFn ident.fn }

open PrettyPrinter in
@[combinator_formatter supIdent] def supIdent.formatter : Formatter := ident.formatter
open PrettyPrinter in
@[combinator_parenthesizer supIdent] def supIdent.parenthesizer : Parenthesizer := ident.parenthesizer
