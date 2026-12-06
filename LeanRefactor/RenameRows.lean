module

public import Lean
public import LeanRefactor.Db
import LeanRefactor.Elaborate

open Lean

/-! # The rows a rename reads instead of elaborating

`rename` spells each site by asking name resolution, in the site's scope, over the constants that
scope can see.  Elaborating the file is how it learns the scope; these rows are the same answers
kept at index time, each produced by the elaborator or by Lean's own readers (`ResolveName`, the
`.olean` extension entries), never by slicing text.

* `rn_scope` — per command context: namespace, `open`s, options (what `commandCtxAt?` returns);
* `rn_site` — per site: the identifier's resolution in its scope, the locals in scope, whether the
  `.ilean` recorded it, whether a macro expansion shadows it; `what` also marks the binding of a
  local (`fvar`) and the ranges of `match` patterns (`pattern`);
* `rn_env` — per module: its constants, protected flags, aliases, namespaces and parser tokens;
* `rn_closure` — a module outside the project: its direct imports.  The import closure of a project
  module is `import_edge` (project modules) followed through `rn_closure` (the rest), by a
  recursive query.

Names are stored as a JSON array of components (`nameCell`), so a numeric component (`_private.M.0.f`)
round-trips as it is; `rn_env.last` is the last component as text, the key a lookup by site text uses. -/

namespace LeanRefactor.RenameRows

public def nameJson (n : Name) : Json :=
  .arr (n.components.toArray.map fun
    | .num _ k => toJson k
    | .str _ s => toJson s
    | .anonymous => Json.null)

public def nameOfJson (j : Json) : Except String Name := do
  (← j.getArr?).foldlM (init := Name.anonymous) fun n c => match c with
    | .str s => pure (Name.str n s)
    | c => (Name.mkNum n ·) <$> c.getNat?

public def nameCell (n : Name) : String := (nameJson n).compress

public def ofNameCell (s : String) : Except String Name := Json.parse s >>= nameOfJson

private def lastOf : Name → String
  | .str _ s => s
  | _ => ""

/-- What `commandCtxAt?` hands `resolveGlobalName`: a command's namespace, `open`s and options. -/
public structure Scope where
  ns : Name
  opens : List OpenDecl
  options : Options

private def openJson : OpenDecl → Json
  | .simple ns ex => .arr #[toJson "s", nameJson ns, .arr (ex.toArray.map nameJson)]
  | .explicit id d => .arr #[toJson "e", nameJson id, nameJson d]

private def openOfJson (j : Json) : Except String OpenDecl := do
  let a ← j.getArr?
  let some tag := a[0]? | throw "empty open"
  let some x := a[1]? | throw "open without a name"
  let some y := a[2]? | throw "open without a target"
  match ← tag.getStr? with
  | "s" => return .simple (← nameOfJson x) (← (← y.getArr?).toList.mapM nameOfJson)
  | "e" => return .explicit (← nameOfJson x) (← nameOfJson y)
  | t => throw s!"unknown open tag {t}"

/-- Only `ofSyntax` loses its value (kept as its text under tag `x`): no option a scope reads is one. -/
private def dataJson : DataValue → Json
  | .ofString s => .arr #[toJson "s", toJson s]
  | .ofBool b => .arr #[toJson "b", toJson b]
  | .ofName n => .arr #[toJson "n", nameJson n]
  | .ofNat k => .arr #[toJson "#", toJson k]
  | .ofInt i => .arr #[toJson "i", toJson i]
  | .ofSyntax s => .arr #[toJson "x", toJson (toString s)]

private def dataOfJson (j : Json) : Except String DataValue := do
  let a ← j.getArr?
  let some v := a[1]? | throw "option without a value"
  match ← (a[0]?.getD Json.null).getStr? with
  | "s" | "x" => return .ofString (← v.getStr?)
  | "b" => return .ofBool (← v.getBool?)
  | "n" => return .ofName (← nameOfJson v)
  | "#" => return .ofNat (← v.getNat?)
  | "i" => return .ofInt (← v.getInt?)
  | t => throw s!"unknown option tag {t}"

public def optionsJson (o : Options) : Json :=
  .arr <| Id.run do
    let mut a := #[]
    for (k, v) in o do a := a.push (.arr #[nameJson k, dataJson v])
    return a

public def optionsOfJson (j : Json) : Except String Options := do
  (← j.getArr?).foldlM (init := ({} : Options)) fun o e => do
    let a ← e.getArr?
    let some k := a[0]? | throw "option without a name"
    return o.insert (← nameOfJson k) (← dataOfJson (a[1]?.getD Json.null))

/-- Preorder over every `commandCtx` node of the trees, the way `commandCtxAt?` descends: `id` is the
    row's index, `parent` the enclosing command context (`open N in cmd` nests one in another), so
    the innermost scope holding a byte is the last row whose range holds it. -/
private partial def scopesOf (module : String) (t : Elab.InfoTree) (parent : Int) (out : Array String) :
    Array String :=
  match t with
  | .context (.commandCtx c) (.node info cs) =>
    match info.stx.getRange? with
    | some r =>
      let id := out.size
      let out := out.push <| Db.row #[module, toString id, toString parent, toString r.start.byteIdx,
        toString r.stop.byteIdx, nameCell c.currNamespace, (Json.arr (c.openDecls.toArray.map openJson)).compress,
        (optionsJson c.options).compress]
      cs.toArray.foldl (fun out ch => scopesOf module ch id out) out
    | none => out
  | .context _ t => scopesOf module t parent out
  | .node _ cs => cs.toArray.foldl (fun out ch => scopesOf module ch parent out) out
  | _ => out

public def scopeRows (module : String) (trees : Array Elab.InfoTree) : Array String :=
  trees.foldl (fun out t => scopesOf module t (-1) out) #[]

/-- One decoded `rn_scope` row. -/
public structure ScopeRow where
  id : Nat
  parent : Int
  b0 : Nat
  b1 : Nat
  scope : Scope

public def scopeOfFields (f : Array String) : Except String ScopeRow := do
  let some id := f[1]?.bind String.toNat? | throw "rn_scope: id"
  let some parent := f[2]?.bind String.toInt? | throw "rn_scope: parent"
  let some b0 := f[3]?.bind String.toNat? | throw "rn_scope: b0"
  let some b1 := f[4]?.bind String.toNat? | throw "rn_scope: b1"
  let ns ← ofNameCell (f[5]?.getD "")
  let opens ← (← (← Json.parse (f[6]?.getD "")).getArr?).toList.mapM openOfJson
  let options ← optionsOfJson (← Json.parse (f[7]?.getD ""))
  return { id, parent, b0, b1, scope := { ns, opens, options } }

/-- The `rn_site` rows of one elaborated file.  `what`:
    * `ident` — an identifier in a reference slot (`referenceIdents`) or one the elaborator gave a
      `TermInfo`; `resolved` is `ResolveName.resolveGlobalName` in its command's scope as
      `[[name, projections]…]`, `locals` the user names of the local context of the first term the
      elaborator read at that start (less the variable the site itself binds), `shadowed` whether a
      macro expansion naming it has a local that shadows it, `recorded` whether the `.ilean` has a
      reference starting there;
    * `fvar` — a use of a local; `own` is its user name (a field's laws are bound under it);
    * `pattern` — the range of a `match` pattern. -/
public def siteRows (module : String) (fileMap : FileMap) (refs : Lsp.ModuleRefs)
    (trees : Array Elab.InfoTree) (commands : Array Syntax) : Array String := Id.run do
  let mut recorded : Std.HashSet Nat := {}
  for (_, info) in refs do
    for loc in info.usages ++ info.definition?.toArray do
      recorded := recorded.insert (fileMap.lspPosToUtf8Pos loc.range.start).byteIdx
  let infos := Elaborate.termInfos trees
  let mut firstAt : Std.HashMap Nat (LocalContext × Option Name) := {}
  for (_, ti) in infos do
    let some p := ti.stx.getPos? | continue
    unless firstAt.contains p.byteIdx do
      firstAt := firstAt.insert p.byteIdx <| match ti.expr with
        | .fvar id => (ti.lctx.erase id, (ti.lctx.find? id).map (·.userName))
        | _ => (ti.lctx, none)
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut idents : Array (Nat × Nat × Name) := #[]
  for cmd in commands do
    for stx in Elaborate.referenceIdents cmd do
      if let some r := stx.getRange? then
        unless seen.contains (r.start.byteIdx, r.stop.byteIdx) do
          seen := seen.insert (r.start.byteIdx, r.stop.byteIdx)
          idents := idents.push (r.start.byteIdx, r.stop.byteIdx, stx.getId)
  for (_, ti) in infos do
    if ti.stx.isIdent then
      if let some r := ti.stx.getRange? then
        unless seen.contains (r.start.byteIdx, r.stop.byteIdx) do
          seen := seen.insert (r.start.byteIdx, r.stop.byteIdx)
          idents := idents.push (r.start.byteIdx, r.stop.byteIdx, ti.stx.getId)
  let shadowedNames := Elaborate.expansionShadowed trees
  let mut out := #[]
  for (b0, b1, id) in idents do
    let resolved := match Elaborate.commandCtxAt? trees ⟨b0⟩ with
      | some c => (Json.arr ((ResolveName.resolveGlobalName c.env c.options c.currNamespace c.openDecls id).toArray.map
          fun (n, ps) => .arr #[nameJson n, toJson ps.length])).compress
      | none => ""
    let locals := match firstAt[b0]? with
      | some (lctx, _) => (Json.arr (lctx.foldl (init := #[]) fun acc d =>
          if d.isAuxDecl then acc else acc.push (nameJson d.userName))).compress
      | none => ""
    out := out.push <| Db.row #[module, toString b0, toString b1, "ident", nameCell id,
      if recorded.contains b0 then "1" else "0", resolved, locals, "",
      if shadowedNames.contains id then "1" else "0"]
  for (_, ti) in infos do
    let .fvar id := ti.expr | continue
    let some r := ti.stx.getRange? | continue
    let some d := ti.lctx.find? id | continue
    out := out.push <| Db.row #[module, toString r.start.byteIdx, toString r.stop.byteIdx, "fvar", "",
      "0", "", "", nameCell d.userName, "0"]
  for r in Elaborate.patternRanges infos do
    out := out.push <| Db.row #[module, toString r.start.byteIdx, toString r.stop.byteIdx, "pattern", "",
      "0", "", "", "", "0"]
  return out

/-- One decoded `ident` row of `rn_site`: its resolution, locals and flags. -/
public structure SiteRow where
  b0 : Nat
  b1 : Nat
  name : Name
  recorded : Bool
  resolved : Option (List (Name × Nat))
  locals : Option (List Name)
  shadowed : Bool

public def siteOfFields (f : Array String) : Except String SiteRow := do
  let some b0 := f[1]?.bind String.toNat? | throw "rn_site: b0"
  let some b1 := f[2]?.bind String.toNat? | throw "rn_site: b1"
  let resolved ← match f[6]?.getD "" with
    | "" => pure none
    | s => some <$> ((← (← Json.parse s).getArr?).toList.mapM fun e => do
        let a ← e.getArr?
        return (← nameOfJson (a[0]?.getD Json.null), ← (a[1]?.getD Json.null).getNat?))
  let locals ← match f[7]?.getD "" with
    | "" => pure none
    | s => some <$> ((← (← Json.parse s).getArr?).toList.mapM nameOfJson)
  return { b0, b1, name := ← ofNameCell (f[4]?.getD ""), recorded := f[5]? == some "1", resolved, locals,
           shadowed := f[9]? == some "1" }

/-! ## Environment rows, per module -/

private unsafe def entriesU (α : Type) (d : ModuleData) (ext : Name) : Array α :=
  match d.entries.find? (·.1 == ext) with
  | some (_, es) => unsafeCast es
  | none => #[]

/-- The entries `d` exports for the extension `ext`: they are plain values of that extension's entry type. -/
@[implemented_by entriesU] private opaque entriesOf (α : Type) (d : ModuleData) (ext : Name) : Array α

/-- The `rn_env` rows of module `mod`, read from its module data (all parts of a split module):
    `const` (public, non-internal constants, `prot` from `protectedExt`), `alias` (`info` the target),
    `ns` (`namespacesExt`) and `token` (`parserExtension`'s tokens, `scope` the namespace of a scoped one).
    A private constant is visible to no other module, and an internal-detail one (`match_1`, `_proof_1`)
    to no source; both are left out. -/
public def envRows (mod : Name) (datas : Array ModuleData) : Array String := Id.run do
  let m := toString mod
  let mut out := #[]
  for d in datas do
    let prot : NameSet := (entriesOf Name d `Lean.protectedExt).foldl (·.insert ·) ∅
    for n in d.constNames do
      unless isPrivateName n || n.isInternalDetail do
        out := out.push <| Db.row #[m, "const", nameCell n, lastOf n, "", if prot.contains n then "1" else "0", ""]
    for (a, t) in entriesOf (Name × Name) d `Lean.aliasExtension do
      out := out.push <| Db.row #[m, "alias", nameCell a, lastOf a, nameCell t, "0", ""]
    for ns in entriesOf Name d `Lean.namespacesExt do
      out := out.push <| Db.row #[m, "ns", nameCell ns, lastOf ns, "", "0", ""]
    for e in entriesOf (ScopedEnvExtension.Entry Parser.ParserExtension.OLeanEntry) d `Lean.Parser.parserExtension do
      match e with
      | .global (.token t) => out := out.push <| Db.row #[m, "token", t, "", "", "0", ""]
      | .scoped ns (.token t) => out := out.push <| Db.row #[m, "token", t, "", "", "0", nameCell ns]
      | _ => pure ()
  return out

/-- A module outside the project, read from its `.olean`: its `rn_env` rows, its direct imports (as
    `rn_closure` rows and as names), and the key the rows were read under — `<olean>.hash` when lake
    wrote one, else the file's size and mtime — so they are read again only when the file changed. -/
public def foreignKey (mod : Name) : IO String := do
  let path ← findOLean mod
  let h := System.FilePath.mk (path.toString ++ ".hash")
  if ← h.pathExists then return s!"h:{(← IO.FS.readFile h).trimAscii}"
  let md ← path.metadata
  return s!"m:{md.byteSize}:{md.modified.sec}.{md.modified.nsec}"

public def readForeign (mod : Name) : IO (Array String × Array String × Array Name) := do
  let (d, _) ← readModuleData (← findOLean mod)
  let deps := (d.imports.map (·.module)).toList.eraseDups.toArray
  return (envRows mod #[d], deps.map fun dep => Db.row #[toString mod, toString dep], deps)

end LeanRefactor.RenameRows
