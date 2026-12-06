module

public import Lean
public import LeanRefactor.Db
public import LeanRefactor.Elaborate
public import LeanRefactor.RenameRows
import LeanRefactor.SyntaxQuery

open Lean

/-! # A scanned file read from the index rows, without elaborating it

`rename` and `collapse` decide their sites from what the elaborator knew about the file: its command
syntax, the scope each command ran in, the locals at each identifier, which identifiers the `.ilean`
recorded, and the constants name resolution can see.  `RenameRows` stores exactly those answers;
this module reads them back into the same shapes the elaborated path produced — command `Syntax`,
`InfoTree`s holding the `commandCtx` and `TermInfo` nodes the consumers read, an `Environment` holding
only the constants the sites can mention — so one consumer serves both.

A site the rows cannot decide is an error naming the file, the site and the missing row; nothing here
falls back to text. -/

namespace LeanRefactor.SiteIndex

/-- What one module's rows give back. -/
public structure Scan where
  source : String
  fileMap : FileMap
  commands : Array Syntax
  trees : Array Elab.InfoTree
  /-- Holds the constants (with aliases, protected flags and namespaces) whose last component any
      site of interest mentions, from the module's import closure. -/
  env : Environment
  /-- Every reference-slot identifier no `.ilean` reference starts at, with its scope and what the
      elaborator resolved it to (`Elaborate.resolvedAt`). -/
  unrecorded : Array (Syntax × Elab.CommandContextInfo × List Name)
  patterns : Array Syntax.Range
  /-- The names some macro expansion binds a shadowing local for. -/
  shadowed : NameSet
  /-- Whether `s` is a token in scope `c`: the builtin tokens, the closure's global ones and the
      scoped ones of a namespace `c` has open or is inside. -/
  isToken : Elab.CommandContextInfo → String → Bool

private def col (j : Json) (c : String) : Option String := (j.getObjValAs? String c).toOption

private def sqlList (xs : Array String) : String :=
  ", ".intercalate (xs.toList.map fun x => s!"'{Db.escaped x}'")

/-- A rebuilt syntax tree: every leaf carries the positions of the original, so `getRange?`, `getPos?`
    and `getTailPos?` of any node read as they did.  An identifier's name is decoded from its source
    text by Lean's own name-literal reader, an atom's text is its source slice. -/
private partial def rebuild (source : String) (nodes : Std.HashMap Nat SyntaxRows.Node)
    (kids : Std.HashMap Nat (Array Nat)) (i : Nat) : Except String Syntax := do
  let some n := nodes[i]? | throw s!"syntax_node: no node {i}"
  let info : SourceInfo :=
    if n.b0 == 0 && n.b1 == 0 then .none
    else .original "".toRawSubstring ⟨n.b0⟩ "".toRawSubstring ⟨n.b1⟩
  let text := String.Pos.Raw.extract source ⟨n.b0⟩ ⟨n.b1⟩
  match n.kind with
  | "atom" => return .atom info text
  | "missing" => return .missing
  | "ident" =>
    -- an ident with no source text is a `hygieneInfo` marker: no spelling, nothing resolves it
    if text.isEmpty then return .ident info text.toRawSubstring .anonymous []
    let some name := Syntax.decodeNameLit ("`" ++ text)
      | throw s!"syntax_node: the identifier at {n.b0}-{n.b1} reads `{text}`, which is no name"
    return .ident info text.toRawSubstring name []
  | k => return .node .none k.toName (← ((kids[i]?).getD #[]).mapM (rebuild source nodes kids ·))

private def rangeStx (b0 b1 : Nat) : Syntax := .atom (.original "".toRawSubstring ⟨b0⟩ "".toRawSubstring ⟨b1⟩) ""

/-- The `lctx` of the user names, first to last. -/
private def lctxOf (names : List Name) : LocalContext × Array FVarId :=
  names.foldl (init := ({}, #[])) fun (l, ids) n =>
    let id := FVarId.mk (Name.num `rn ids.size)
    (l.mkLocalDecl id n (.sort .zero), ids.push id)

private structure SiteRow where
  b0 : Nat
  b1 : Nat
  what : String
  name : String
  recorded : Bool
  resolved : String
  locals : String
  own : String
  shadowed : Bool

/-- The scoped tokens of closure modules, as `(namespace, token)`. -/
private def scopedActive (c : Elab.CommandContextInfo) (ns : Name) : Bool :=
  ns.isPrefixOf c.currNamespace || c.openDecls.any fun
    | .simple o _ => o == ns
    | .explicit .. => false

/-- Every identifier of a namespace slot (`namespace`, `section`, `end`, `open …`, `export`) in `stx`. -/
private partial def slotIdents (stx : Syntax) : Array Syntax :=
  if [``Lean.Parser.Command.namespace, ``Lean.Parser.Command.section, ``Lean.Parser.Command.end,
      ``Lean.Parser.Command.openSimple, ``Lean.Parser.Command.openScoped, ``Lean.Parser.Command.openOnly,
      ``Lean.Parser.Command.openHiding, ``Lean.Parser.Command.openRenaming, ``Lean.Parser.Command.export].any stx.isOfKind
  then Elaborate.identsIn stx else stx.getArgs.flatMap slotIdents

/-- Read `moduleName`'s scan from the index at `dbPath`.  `source` is the file's current text,
    `ilean` its `.ilean` references, `renames` the `(old, new)` pairs being rewritten.  Only the commands
    holding a site of `renames` are rebuilt, unless `allCommands`. -/
public def load (dbPath path moduleName source : String) (ilean : Lsp.ModuleRefs) (renames : Array (Name × Name))
    (allCommands : Bool) :
    IO (Except String Scan) := do
  let q := Db.escaped moduleName
  let stale := s!"{path}: the index rows of {moduleName} are not for this file's text; run `lean-refactor index`"
  let fileMap := FileMap.ofString source
  -- the module's rows
  let rows ← Db.queryRows dbPath
    s!"select cast(b0 as varchar) sb0, cast(b1 as varchar) sb1, what, name, cast(recorded as varchar) recorded, resolved, own, cast(shadowed as varchar) shadowed from rn_site where module = '{q}' order by b0, b1, what" fun j => do
      some { b0 := ← (← col j "sb0").toNat?, b1 := ← (← col j "sb1").toNat?, what := ← col j "what", name := ← col j "name",
             recorded := (col j "recorded") == some "1", resolved := (col j "resolved").getD "",
             locals := "", own := (col j "own").getD "",
             shadowed := (col j "shadowed") == some "1" : SiteRow }
  let some srcRow := rows.find? (·.what == "source")
    | return .error s!"{path}: rn_site has no `source` row for {moduleName}; run `lean-refactor index`"
  unless srcRow.name == toString (hash source) do return .error stale
  let scopes ← Db.queryRows dbPath
    s!"select cast(id as varchar) sid, cast(parent as varchar) sparent, cast(b0 as varchar) sb0, cast(b1 as varchar) sb1, ns, opens, options from rn_scope where module = '{q}' order by id" fun j => do
      let f := #[moduleName, ← col j "sid", ← col j "sparent", ← col j "sb0", ← col j "sb1", ← col j "ns", ← col j "opens", ← col j "options"]
      (RenameRows.scopeOfFields f).toOption
  -- the trees below index `scopes` by row id: a dropped or misordered row would shift every later one
  for (r, i) in scopes.toList.zipIdx do
    if r.id != i then
      return .error s!"{path}: rn_scope row {r.id} sits at position {i} of {moduleName}'s rows; the rows are not 0..n-1 in order, or one does not parse"
  -- the sites that name a renamed constant: the `.ilean`'s uses and definitions of it, and the
  -- identifiers the elaborator resolved to it.  `held` collects their starts: a command holding none
  -- of them is never read, so its syntax rows are never loaded.
  let oldNames := renames.map (·.1)
  let isOld (n : Name) := oldNames.contains ((privateToUserName? n).getD n)
  let mut starts : Std.HashSet Nat := {}
  for (ident, info) in ilean do
    if let .const _ name := ident then
      if oldNames.any (·.toString == name) then
        for loc in info.usages ++ info.definition?.toArray do
          starts := starts.insert (fileMap.lspPosToUtf8Pos loc.range.start).byteIdx
  let mut held : Array Nat := starts.toArray
  let mut lasts : Std.HashSet String := {}
  let addNames (s : Std.HashSet String) (n : Name) : Std.HashSet String :=
    n.components.foldl (init := s) fun s c => match c with | .str _ x => s.insert x | _ => s
  for (o, w) in renames do lasts := addNames (addNames lasts o) w
  for r in rows do
    if r.what != "ident" then continue
    let name ← match RenameRows.ofNameCell r.name with
      | .ok n => pure n
      | .error e => return .error s!"{path}:{r.b0}: rn_site name `{r.name}`: {e}"
    let resolved ← match RenameRows.siteOfFields #["", toString r.b0, toString r.b1, "ident", r.name, "0", r.resolved, "", "", "0"] with
      | .ok s => pure s
      | .error e => return .error s!"{path}:{r.b0}: rn_site row: {e}"
    if starts.contains r.b0 || (resolved.resolved.getD []).any (isOld ·.1) then
      lasts := addNames lasts name
      held := held.push r.b0
    -- `namesOld` resolves the prefix of `f.eq_1`, so its constants must be there too, and the command
    -- holding it is read: the row resolves only the whole name
    if let .str p s := name then
      if Meta.isEqnLikeSuffix s then
        lasts := addNames lasts p
        held := held.push r.b0
  -- The locals of an identifier are the bulk of the rows (every identifier of the file carries them) and
  -- only a site reads them: the starts of `held`, and of a local bound under a renamed constant's field
  -- name, whose own binding the declaring command reads.
  let fields : List Name := oldNames.toList.map (·.updatePrefix .anonymous)
  let mut wanted : Std.HashSet Nat := Std.HashSet.ofList held.toList
  for r in rows do
    if r.what == "fvar" then
      if let .ok own := RenameRows.ofNameCell r.own then
        if fields.contains own then wanted := wanted.insert r.b0
  let localsAt : Std.HashMap Nat String ← if wanted.isEmpty then pure {} else do
    let cells ← Db.queryRows dbPath
      s!"select cast(b0 as varchar) sb0, locals from rn_site where module = '{q}' and what = 'ident' and b0 in ({", ".intercalate (wanted.toList.map toString)})" fun j => do
        pure (← (← col j "sb0").toNat?, (col j "locals").getD "")
    pure (Std.HashMap.ofList cells.toList)
  let rows := rows.map fun r => if r.what == "ident" then { r with locals := (localsAt[r.b0]?).getD "" } else r
  -- the commands to rebuild: those holding a site, and the ones that open and close a scope
  -- (`declarationSite` walks them to name the namespace around a declaration), or every one when
  -- `allCommands` (a namespace move reads each `open`/`export` as well).  Roots and `sites` are both in
  -- byte order: one merge pass.
  let scopeKinds := [``Lean.Parser.Command.namespace, ``Lean.Parser.Command.section, ``Lean.Parser.Command.end].map toString
  let roots ← SyntaxQuery.rootsOfModule dbPath moduleName
  if roots.isEmpty then return .error s!"{path}: syntax_node has no rows for {moduleName}; run `lean-refactor index`"
  let sites := held.qsort (· < ·)
  let mut next := 0
  let mut chosen := #[]
  for n in roots do
    while sites[next]?.any (· < n.b0) do next := next + 1
    if allCommands || scopeKinds.contains n.kind || sites[next]?.any (· < n.b1) then chosen := chosen.push n
  let nodes ← SyntaxQuery.subtreesOf dbPath moduleName chosen
  let mut kids : Std.HashMap Nat (Array Nat) := {}
  let mut byId : Std.HashMap Nat SyntaxRows.Node := {}
  for n in nodes do
    byId := byId.insert n.id n
    if n.parent ≥ 0 then kids := kids.alter n.parent.toNat fun k => some ((k.getD #[]).push n.id)
  let commands ← match chosen.mapM fun n => rebuild source byId kids n.id with
    | .ok c => pure c
    | .error e => return .error s!"{path}: {e}"
  -- the identifiers of the namespace slots, for `namespaceEdits`
  for cmd in commands do
    for id in slotIdents cmd do lasts := addNames lasts id.getId
  -- the environment: the closure's constants whose last component is among `lasts`
  let closure := s!"with recursive c(m) as (select '{q}' union select 'Init' union select e.dst from c join (select src, dst from import_edge union select module, dep from rn_closure) e on e.src = c.m)"
  let envRows ← Db.queryRows dbPath
    s!"{closure} select distinct what, name, info, cast(prot as varchar) prot from rn_env where module in (select m from c) and what in ('const', 'alias', 'ns') and last in ({sqlList lasts.toArray})" fun j => do
      pure (← col j "what", ← col j "name", (col j "info").getD "", (col j "prot").getD "0")
  let tokenRows ← Db.queryRows dbPath
    s!"{closure} select distinct name, scope from rn_env where module in (select m from c) and what = 'token'" fun j => do
      pure (← col j "name", (col j "scope").getD "")
  let mut env ← mkEmptyEnvironment
  env := env.setMainModule moduleName.toName
  for (what, cell, info, prot) in envRows do
    let n ← match RenameRows.ofNameCell cell with
      | .ok n => pure n
      | .error e => return .error s!"{path}: rn_env name `{cell}`: {e}"
    match what with
    | "const" =>
      if !env.contains n then
        match env.addDeclCore 0 0 (.axiomDecl { name := n, levelParams := [], type := .sort .zero, isUnsafe := false }) none
            (doCheck := false) with
        | .ok e => env := e
        | .error _ => return .error s!"{path}: cannot add the constant `{n}` of rn_env to the scope"
      if prot == "1" then env := addProtected env n
    | "alias" =>
      match RenameRows.ofNameCell info with
      | .ok t => env := addAlias env n t
      | .error e => return .error s!"{path}: rn_env alias target `{info}`: {e}"
    | _ => env := env.registerNamespace n
  let builtin := Parser.getTokenTable env
  let mut global : Std.HashSet String := {}
  let mut tokScoped : Array (Name × String) := #[]
  for (t, sc) in tokenRows do
    if sc.isEmpty then global := global.insert t
    else match RenameRows.ofNameCell sc with
      | .ok ns => tokScoped := tokScoped.push (ns, t)
      | .error e => return .error s!"{path}: rn_env token scope `{sc}`: {e}"
  let isToken (c : Elab.CommandContextInfo) (s : String) : Bool :=
    (builtin.find? s).isSome || global.contains s || tokScoped.any fun (ns, t) => t == s && scopedActive c ns
  -- the trees: one `commandCtx` per scope row, the term infos of its sites below the innermost holding them
  let mut perScope : Array (Array Elab.InfoTree) := scopes.map fun _ => #[]
  let scopeOf (b0 : Nat) : Option Nat :=
    scopes.foldl (init := none) fun acc (r : RenameRows.ScopeRow) => if r.b0 ≤ b0 && b0 < r.b1 then some r.id else acc
  let mut siteById : Std.HashMap Nat SiteRow := {}
  for r in rows do if r.what == "ident" then siteById := siteById.insert r.b0 r
  for r in rows do
    let some i := scopeOf r.b0 | continue
    let mk (lctx : LocalContext) (expr : Expr) : Elab.InfoTree :=
      .node (.ofTermInfo { elaborator := .anonymous, stx := rangeStx r.b0 r.b1, lctx, expectedType? := none, expr,
                           isBinder := false }) {}
    let localsOf (cell : String) : Except String (List Name) :=
      if cell.isEmpty then .ok [] else (RenameRows.siteOfFields #["", "0", "0", "ident", "[]", "0", "", cell, "", "0"]).map (·.locals.getD [])
    if r.what == "ident" && !r.locals.isEmpty then
      match localsOf r.locals with
      | .ok ls => perScope := perScope.modify i (·.push (mk (lctxOf ls).1 (.const `rn.site [])))
      | .error e => return .error s!"{path}:{r.b0}: rn_site locals: {e}"
    else if r.what == "fvar" then
      -- the elaborated term at this start has the site's locals AND the variable itself
      match RenameRows.ofNameCell r.own, localsOf ((siteById[r.b0]?.map (·.locals)).getD "") with
      | .ok own, .ok ls =>
        let (l, _) := lctxOf (ls ++ [own])
        perScope := perScope.modify i (·.push (mk l (.fvar (FVarId.mk (Name.num `rn ls.length)))))
      | .error e, _ | _, .error e => return .error s!"{path}:{r.b0}: rn_site own: {e}"
  -- a scope row's parent has the smaller id, so the last row is built first
  let mut built : Array (Option Elab.InfoTree) := scopes.map fun _ => none
  for i in (List.range scopes.size).reverse do
    let some r := scopes[i]? | continue
    let c : Elab.CommandContextInfo := { env := env, fileMap := fileMap, mctx := {}, options := r.scope.options, currNamespace := r.scope.ns, openDecls := r.scope.opens, ngen := {} }
    let below := scopes.foldl (init := (#[] : Array Elab.InfoTree)) fun acc (k : RenameRows.ScopeRow) =>
      if k.parent == i then match built[k.id]? with | some (some t) => acc.push t | _ => acc else acc
    built := built.set! i <| some <| .context (.commandCtx c) (.node (.ofCommandInfo { elaborator := `rn.scope, stx := rangeStx r.b0 r.b1 })
      (below ++ (perScope[i]?.getD #[])).toPArray')
  let trees := scopes.filterMap fun r => if r.parent < 0 then (built[r.id]?).bind id else none
  -- unrecorded identifiers: reference-slot identifiers whose row says no reference starts there
  let mut unrecorded := #[]
  for cmd in commands do
    for stx in Elaborate.referenceIdents cmd do
      let some range := stx.getRange? | continue
      let some row := siteById[range.start.byteIdx]?
        | return .error s!"{path}: rn_site has no `ident` row at {range.start.byteIdx} (`{stx.getId}`)"
      if row.recorded then continue
      let some c := Elaborate.commandCtxAt? trees range.start | continue
      let res ← match RenameRows.siteOfFields #["", toString row.b0, toString row.b1, "ident", row.name, "0", row.resolved, "", "", "0"] with
        | .ok s => pure s
        | .error e => return .error s!"{path}:{row.b0}: rn_site resolved: {e}"
      let some rs := res.resolved
        | return .error s!"{path}: rn_site `resolved` is empty at {row.b0} (`{stx.getId}`), which has a scope"
      unrecorded := unrecorded.push (stx, c, rs.filterMap fun (n, ps) => if ps == 0 then some ((privateToUserName? n).getD n) else none)
  let patterns := (rows.filter (·.what == "pattern")).map fun r => ({ start := ⟨r.b0⟩, stop := ⟨r.b1⟩ } : Syntax.Range)
  let mut shadowed : NameSet := ∅
  for r in rows do
    if r.what == "ident" && r.shadowed then
      if let .ok n := RenameRows.ofNameCell r.name then shadowed := shadowed.insert n
  return .ok { source, fileMap, commands, trees, env, unrecorded, patterns, shadowed, isToken }

end LeanRefactor.SiteIndex
