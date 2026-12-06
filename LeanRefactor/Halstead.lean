module

import Lean
import LeanRefactor.Db
-- `SyntaxRows.Node` appears in the public signatures below.
public import LeanRefactor.SyntaxRows

open Lean

/-!
Halstead measures of the declarations of a module, read from the index's `syntax_node` rows.

One UNIT is one root command that declares something.  Its leaves are the `atom` and `ident` nodes of
its subtree, outside doc comments; a token's text is `source[b0:b1]`, so the file is read but never
parsed again.
* operand: an `ident`, or an `atom` whose parent node is a literal (`num`, `str`, `char`, `scientific`,
  `name`), distinct by text;
* operator: every other `atom`, distinct by text.
With `n₁ n₂` the distinct and `N₁ N₂` the total operators and operands: `n = n₁+n₂`, `N = N₁+N₂`,
`V = N·log₂ n`, `D = (n₁/2)·(N₂/n₂)`, `E = D·V`.
-/

namespace LeanRefactor.Halstead

public structure Row where
  mod : String
  line : Nat      -- 1-based, of the command's first token (a doc comment included)
  name : String   -- namespace ++ the `declId` text; `anon@line` when the command has none; `#k` on the k-th repeat
  n1 : Nat
  n2 : Nat
  N1 : Nat
  N2 : Nat
  src : String    -- the command's text, for "did this declaration change"

namespace Row
public def N (r : Row) : Nat := r.N1 + r.N2
public def V (r : Row) : Float := if r.n1 + r.n2 == 0 then 0 else r.N.toFloat * Float.log2 (r.n1 + r.n2).toFloat
public def E (r : Row) : Float :=
  if r.n2 == 0 then 0 else r.n1.toFloat / 2 * (r.N2.toFloat / r.n2.toFloat) * r.V
end Row

/-- The commands that declare something; `in` only when its subtree holds a `declaration`. -/
private def declKinds : List String :=
  ["Lean.Parser.Command.declaration", "Lean.Parser.Command.mutual", "Lean.Parser.Command.syntax",
   "Lean.Parser.Command.syntaxCat", "Lean.Parser.Command.syntaxAbbrev", "Lean.Parser.Command.macro",
   "Lean.Parser.Command.notation", "Lean.Parser.Command.mixfix", "Lean.Parser.Command.elab",
   "Lean.Parser.Command.initialize", "Rel.Lang.Embed.relProgram"]

private def literalKinds : List String := ["num", "str", "char", "scientific", "name"]

/-- A comment node, by the last component of its kind. -/
private def isComment (kind : String) : Bool :=
  match kind.toName with
  | .str _ s => s == "docComment" || s == "moduleDoc" || s == "comment"
  | _ => false

private def slice (source : String) (b0 b1 : Nat) : String := String.Pos.Raw.extract source ⟨b0⟩ ⟨b1⟩

/-- The units of one module, from its preorder node array and its source. -/
public def unitsOf (moduleName : String) (nodes : Array SyntaxRows.Node) (source : String) :
    Except String (Array Row) := do
  let fileMap := FileMap.ofString source
  let size := source.utf8ByteSize
  let mut rows : Array Row := #[]
  let mut seen : Std.HashMap String Nat := {}
  let mut stack : Array String := #[]
  let mut i := 0
  while i < nodes.size do
    let some root := nodes[i]? | throw s!"{moduleName}: node {i} missing"
    unless root.parent == -1 do throw s!"{moduleName}: node {i} ({root.kind}) is not a root command"
    let stop := i + root.nodes
    if stop > nodes.size then throw s!"{moduleName}: node {i} subtree runs past the last node"
    let sub := nodes.extract i stop
    let ident? := sub.find? (·.kind == "ident")
    if root.kind == "Lean.Parser.Command.namespace" then
      let some n := ident? | throw s!"{moduleName}: `namespace` at byte {root.b0} names nothing"
      stack := stack.push (slice source n.b0 n.b1)
    else if root.kind == "Lean.Parser.Command.section" then
      stack := stack.push ""
    else if root.kind == "Lean.Parser.Command.end" then
      if stack.isEmpty then throw s!"{moduleName}: `end` at byte {root.b0} closes nothing"
      stack := stack.pop
    else if declKinds.contains root.kind
        || (root.kind == "Lean.Parser.Command.in" && sub.any (·.kind == "Lean.Parser.Command.declaration")) then
      let mut ops : Std.HashMap String Nat := {}
      let mut opds : Std.HashMap String Nat := {}
      let mut skipEnd := 0
      for j in [i:stop] do
        let some n := nodes[j]? | throw s!"{moduleName}: node {j} missing"
        if j < skipEnd then continue
        if isComment n.kind then
          skipEnd := j + n.nodes
          continue
        unless n.kind == "atom" || n.kind == "ident" do continue
        if n.b1 > size then throw s!"{moduleName}: node {j} ends at byte {n.b1}, past the file's {size}: stale index?"
        let t := slice source n.b0 n.b1
        if t.isEmpty then continue
        let operand ← if n.kind == "ident" then
            if t.any Char.isWhitespace then
              throw s!"{moduleName}: ident at byte {n.b0} reads {repr t}: the index does not match the file, re-run `index`"
            pure true
          else if n.parent < 0 then pure false
          else match nodes[n.parent.toNat]? with
            | some p => pure (literalKinds.contains p.kind)
            | none => throw s!"{moduleName}: node {j} has parent {n.parent} outside the array"
        if operand then opds := opds.insert t (opds.getD t 0 + 1) else ops := ops.insert t (ops.getD t 0 + 1)
      let line := (fileMap.toPosition ⟨root.b0⟩).line
      let declared := match sub.find? (·.kind == "Lean.Parser.Command.declId") with
        | some d => (sub.find? (fun n => n.kind == "ident" && n.parent == (d.id : Int))).map fun n => slice source n.b0 n.b1
        | none => none
      let ns := ".".intercalate (stack.toList.filter (· != ""))
      let base := match declared with
        | some d => if ns.isEmpty then d else s!"{ns}.{d}"
        | none => s!"anon@{line}"
      let k := seen.getD base 0 + 1
      seen := seen.insert base k
      let name := if k == 1 then base else s!"{base}#{k}"
      rows := rows.push (Row.mk moduleName line name ops.size opds.size (ops.fold (fun a _ c => a + c) 0)
        (opds.fold (fun a _ c => a + c) 0) (slice source root.b0 root.b1))
    i := stop
  return rows

private def field (α : Type) [FromJson α] (row : Json) (col : String) : IO α :=
  match row.getObjValAs? α col with
  | .ok v => pure v
  | .error e => throw <| IO.userError s!"index column `{col}`: {e}"

/-- The rows of every declaring command of `moduleName`.  A module the index does not hold, or one
    with no declaring command, is an error: a measure of nothing must not read as a measure of 0. -/
public def moduleRows (dbPath moduleName : String) : IO (Array Row) := do
  let m := Db.escaped moduleName
  let .arr found ← Db.query dbPath s!"select source from module where name = '{m}'"
    | throw <| IO.userError s!"{dbPath}: no `module` answer for {moduleName}"
  let some mrow := found[0]? | throw <| IO.userError s!"module {moduleName} is not in the index {dbPath}"
  let rel ← field String mrow "source"
  let root := ((← IO.FS.realPath dbPath).parent.bind (·.parent) |>.bind (·.parent))
  let some root := root | throw <| IO.userError s!"{dbPath} is not <root>/.lake/build/<db>"
  let source ← IO.FS.readFile (root / rel)
  let .arr jrows ← Db.query dbPath
      s!"select n.id as id, n.parent as parent, k.name as kind, n.b0 as b0, n.b1 as b1, n.nodes as nodes
         from syntax_node n join module m on m.id = n.module join syntax_kind k on k.id = n.kind
         where m.name = '{m}' order by n.id"
    | throw <| IO.userError s!"{dbPath}: no `syntax_node` answer for {moduleName}"
  let nodes ← jrows.mapM fun r => do
    pure (SyntaxRows.Node.mk (← field Nat r "id") (← field Int r "parent") (← field String r "kind")
      (← field Nat r "b0") (← field Nat r "b1") 0 (← field Nat r "nodes"))
  for h : i in [0:nodes.size] do
    if nodes[i].id != i then throw <| IO.userError s!"{moduleName}: node ids are not 0..n-1 (row {i} has id {nodes[i].id})"
  if nodes.isEmpty then throw <| IO.userError s!"module {moduleName} has no syntax_node rows in {dbPath}: re-run `index`"
  match unitsOf moduleName nodes source with
  | .error e => throw <| IO.userError e
  | .ok rows =>
      if rows.isEmpty then throw <| IO.userError s!"module {moduleName} has no declaring command"
      pure rows

/-- Two decimals, sign first. -/
private def fmt (x : Float) : String :=
  let n := (x.abs * 100).round.toUInt64.toNat
  let frac := n % 100
  (if x < 0 then "-" else "") ++ s!"{n / 100}.{if frac < 10 then "0" else ""}{frac}"

private structure Total where
  N1 : Nat := 0
  N2 : Nat := 0
  V : Float := 0
  E : Float := 0

private def total (rows : Array Row) : Total :=
  rows.foldl (fun t r => { N1 := t.N1 + r.N1, N2 := t.N2 + r.N2, V := t.V + r.V, E := t.E + r.E }) {}

private def Total.N (t : Total) : Nat := t.N1 + t.N2

/-- `halstead db module...`: the TSV, one total row per module. -/
public def run (dbPath : String) (modules : List String) : IO UInt32 := do
  if modules.isEmpty then
    IO.eprintln "usage: lean-refactor halstead <db path> <module>..."
    return 2
  try
    let all ← modules.mapM (moduleRows dbPath)
    IO.println "module\tline\tname\tn1\tn2\tN1\tN2\tV\tE"
    for rows in all do
      for r in rows do
        IO.println s!"{r.mod}\t{r.line}\t{r.name}\t{r.n1}\t{r.n2}\t{r.N1}\t{r.N2}\t{fmt r.V}\t{fmt r.E}"
      let t := total rows
      let m := rows[0]?.map (·.mod) |>.getD ""
      IO.println s!"{m}\t\tTOTAL\t\t\t{t.N1}\t{t.N2}\t{fmt t.V}\t{fmt t.E}"
    return (0 : UInt32)
  catch e => IO.eprintln e; return (1 : UInt32)

/-- A markdown table whose columns are padded to one width. -/
private def table (header : Array String) (rows : Array (Array String)) : String :=
  let all := #[header] ++ rows
  let w := (List.range header.size).map fun c => all.foldl (fun m r => max m (r[c]?.getD "").length) 3
  let pad (s : String) (n : Nat) := s ++ "".pushn ' ' (n - s.length)
  let line (r : Array String) := "| " ++ " | ".intercalate ((w.zip (List.range w.length)).map fun (n, c) => pad (r[c]?.getD "") n) ++ " |"
  "\n".intercalate (line header :: ("| " ++ " | ".intercalate (w.map fun n => "".pushn '-' n) ++ " |") :: (rows.map line).toList)

/-- `halstead-diff nameA dbA nameB dbB module... [--only-b module...]`: markdown comparing two
    versions of the same modules, those after `--only-b` existing in B only. -/
public def runDiff (args : List String) : IO UInt32 := do
  let usage := "usage: lean-refactor halstead-diff <nameA> <dbA> <nameB> <dbB> <module>... [--only-b <module>...]"
  let nameA :: dbA :: nameB :: dbB :: rest := args | IO.eprintln usage; return 2
  let both := rest.takeWhile (· != "--only-b")
  let onlyB := (rest.dropWhile (· != "--only-b")).drop 1
  if both.isEmpty && onlyB.isEmpty then IO.eprintln usage; return 2
  try
    let mut mods : Array (String × Array Row × Array Row) := #[]
    for m in both do mods := mods.push (m, ← moduleRows dbA m, ← moduleRows dbB m)
    for m in onlyB do mods := mods.push (m, #[], ← moduleRows dbB m)
    let cell (rows : Array Row) (f : Total → String) : String := if rows.isEmpty then "-" else f (total rows)
    let mut mrows : Array (Array String) := #[]
    let mut ta : Total := {}
    let mut tb : Total := {}
    for (m, a, b) in mods do
      let (x, y) := (total a, total b)
      ta := { N1 := ta.N1 + x.N1, N2 := ta.N2 + x.N2, V := ta.V + x.V, E := ta.E + x.E }
      tb := { N1 := tb.N1 + y.N1, N2 := tb.N2 + y.N2, V := tb.V + y.V, E := tb.E + y.E }
      mrows := mrows.push #[m, cell a (toString ·.N), cell a (fmt ·.V), cell a (fmt ·.E),
        cell b (toString ·.N), cell b (fmt ·.V), cell b (fmt ·.E), fmt (y.V - x.V), fmt (y.E - x.E)]
    mrows := mrows.push #["TOTAL", toString ta.N, fmt ta.V, fmt ta.E, toString tb.N, fmt tb.V, fmt tb.E,
      fmt (tb.V - ta.V), fmt (tb.E - ta.E)]
    IO.println (table #["module", s!"{nameA} N", s!"{nameA} V", s!"{nameA} E", s!"{nameB} N", s!"{nameB} V",
      s!"{nameB} E", "ΔV", "ΔE"] mrows)
    let mut drows : Array (Array String) := #[]
    for (m, a, b) in mods do
      for x in a do
        match b.find? (·.name == x.name) with
        | some y => if x.src != y.src then drows := drows.push #[m, x.name, "changed", fmt x.V, fmt x.E, fmt y.V, fmt y.E]
        | none => drows := drows.push #[m, x.name, s!"{nameA} only", fmt x.V, fmt x.E, "-", "-"]
      for y in b do
        unless a.any (·.name == y.name) do drows := drows.push #[m, y.name, s!"{nameB} only", "-", "-", fmt y.V, fmt y.E]
    IO.println ""
    IO.println (table #["module", "declaration", "status", s!"{nameA} V", s!"{nameA} E", s!"{nameB} V", s!"{nameB} E"] drows)
    for m in onlyB do
      for (m', _, b) in mods do
        if m' == m then
          let t := total b
          IO.println s!"\n{m} ({nameB} only): N = {t.N}, V = {fmt t.V}, E = {fmt t.E}"
    return (0 : UInt32)
  catch e => IO.eprintln e; return (1 : UInt32)

end LeanRefactor.Halstead
