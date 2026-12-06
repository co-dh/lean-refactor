module

import Lean
public import LeanRefactor.Db
import LeanRefactor.Elaborate
import LeanRefactor.OleanRows
import LeanRefactor.RenameRows

open Lean

namespace LeanRefactor.SyntaxRows

/-- Every node of one file's command syntax, flattened: `(id, parent, kind, b0, b1)`.

    The tree is the ONE thing in this index that cannot be read back out of an artefact. `.olean`
    holds elaborated constants and `.ilean` holds positions, but neither remembers what was written —
    which is why the marking pass grew 128 lines of hand-rolled brace matching to answer "where does
    this declaration's attribute bracket end", and why two of that migration's failed attempts were
    bugs in exactly those lines.

    Producing it costs a full elaboration: Lean's parser is environment-dependent (this repository
    defines 42 notations, so `a ⊚ b` cannot be parsed without the module that declares `⊚`), so
    there is no cheap parse-only path and the tree is priced like the semantic rows. That is the
    whole argument for storing it.

    `stmts` is one record per declaration signature: the tree is what says where a signature ends,
    and this process is the only one holding both the tree and the source. -/
public structure Rows where
  nodes : Array String
  stmts : Array String
  /-- `src_ref` records: every constant the info trees name, with its declaring module. -/
  refs  : Array String
  /-- `use_attr` records: a constant an attribute registration of this module names, with the
      declaration that carries the attribute. -/
  attrs : Array String
  /-- `open_ns` records: every namespace in force, with each module that declares it. -/
  opens : Array String
  /-- `rn_scope` and `rn_site` records (`RenameRows`): what a rename reads instead of elaborating. -/
  scopes : Array String
  sites  : Array String

/-- One node of the flattened tree. `id` is the node's index in preorder, `parent` the id of the
    enclosing node (-1 for a root command), so a subtree is a contiguous id range and "the innermost
    node covering byte P" is one indexed query rather than a descent. -/
public structure Node where
  id : Nat
  parent : Int
  kind : String
  b0 : Nat
  b1 : Nat
  /-- Hash of the whole subtree, with every identifier blanked and every other token kept. -/
  hash : UInt64
  /-- Nodes in that subtree, itself included — the threshold the duplicate report cuts on. -/
  nodes : Nat

/-- No `atom` column: a token's text is `source[b0:b1]`, and storing it again would roughly double
    the table for nothing. Readers slice the file they are already holding. -/
private def kindOf (stx : Syntax) : String :=
  match stx with
  | .missing    => "missing"
  | .node _ k _ => toString k
  | .atom _ _   => "atom"
  | .ident ..   => "ident"

/-- What a leaf contributes to its subtree hash.

    An `ident` contributes NOTHING but its being an identifier: a proof written for `≤` and its copy
    written for `≥` differ in the constants they name and in nothing else, and that copy is the
    whole reason to look. Every other token contributes its text, so `3` and `5` are not the same
    literal and `+` is not `*` — those are free, since only `ident` and the literal kinds carry text
    a reader cannot recover from the node kind. -/
private def leafHash (stx : Syntax) : UInt64 :=
  match stx with
  | .ident ..    => hash "ident"
  | .atom _ val  => hash val
  | .missing     => hash "missing"
  | .node _ k _  => hash (toString k)

/-- Preorder walk. `id` is the node's index in that order, so a subtree is a contiguous id range and
    "the innermost node covering byte P" is one indexed query rather than a descent.  Each child's
    `parent` is this node's id — the `next` this invocation was given — and the id counter is
    threaded through the children with a fold, so no mutable state is needed.

    An id is assigned on the way DOWN and the subtree hash finished on the way UP, so the node is
    pushed before its children are walked and patched once they are done.  The hash and count come
    back as results rather than being read out of `acc`: rescanning a node's children in the array
    would make the walk quadratic, and one file here runs to ten thousand nodes. -/
private partial def walk (stx : Syntax) (parent : Int) (next : Nat) (acc : Array Node) :
    Nat × Array Node × UInt64 × Nat :=
  let (b0, b1) := match stx.getRange? with
    | some r => (r.start.byteIdx, r.stop.byteIdx)
    | none   => (0, 0)
  let kind := kindOf stx
  let acc := acc.push { id := next, parent, kind, b0, b1, hash := leafHash stx, nodes := 1 }
  let (after, acc, h, nodes) := stx.getArgs.foldl
    (fun (n, acc, h, nodes) child =>
      let (n, acc, kidHash, kidNodes) := walk child next n acc
      (n, acc, mixHash h kidHash, nodes + kidNodes))
    (next + 1, acc, leafHash stx, 1)
  (after, acc.set! next { id := next, parent, kind, b0, b1, hash := h, nodes }, h, nodes)

/-- Flatten the commands of one elaborated file into the preorder node array. -/
public def nodesOfCommands (commands : Array Syntax) : Array Node := Id.run do
  let (_, nodes) := commands.foldl
    (fun (n, acc) cmd => let (n, acc, _, _) := walk cmd (-1) n acc; (n, acc)) (0, #[])
  nodes

/-- One declaration as the tree gives it: where its NAME token starts, the byte range of the
    `declSig`/`optDeclSig` beside it (empty for `def f := e`), and the range of the whole
    `declaration` node, which starts at its `declModifiers` (docstring, attributes, visibility). -/
private structure Sig where
  name : String.Pos.Raw
  b0 : String.Pos.Raw
  b1 : String.Pos.Raw
  lo : String.Pos.Raw
  hi : String.Pos.Raw

/-- The direct children with `optional`'s `null` wrapper looked through: an instance's name is
    `optional declId`, so it sits one level below every other declaration form's. -/
private def parts (stx : Syntax) : Array Syntax :=
  stx.getArgs.foldl (fun acc a => if a.isOfKind nullKind then acc ++ a.getArgs else acc.push a) #[]

/-- The signature beside a declaration's name, when this node is a declaration form at all.  Name
    and signature are SIBLINGS, which reads the pair off without knowing how each form is spelled. -/
private def sigOf (outer : String.Pos.Raw × String.Pos.Raw) (stx : Syntax) : Option Sig := do
  let args := parts stx
  let name ← match args.find? (·.isOfKind ``Lean.Parser.Command.declId) with
    | some declId => declId.getPos?
    -- An anonymous instance has no name token, and `.ilean` puts its selection range on the
    -- `instance` keyword, so that keyword is the position this has to report.
    | none => args.findSome? fun a => match a with
        | .atom _ "instance" => a.getPos?
        | _ => none
  -- `def f := e` has an EMPTY `optDeclSig` and a `structure` has none: no statement, but the
  -- declaration still has a range, which is what `decl_range` takes from here.
  let range := ((args.find? fun a =>
    a.isOfKind ``Lean.Parser.Command.declSig || a.isOfKind ``Lean.Parser.Command.optDeclSig) >>=
    (·.getRange?)).getD ⟨name, name⟩
  return { name, b0 := range.start, b1 := range.stop, lo := outer.1, hi := outer.2 }

/-- Every declaration signature under `stx`.  Recursive because declarations nest: a `mutual` block
    and a `declaration`'s modifiers both stand between a command and the form that carries a name. -/
private partial def sigs (outer : Option (String.Pos.Raw × String.Pos.Raw)) (stx : Syntax) : Array Sig :=
  -- The nearest enclosing `declaration` is the whole declaration; a form outside one is its own.
  let own := (stx.getRange?).map fun r => (r.start, r.stop)
  let outer := if stx.isOfKind ``Lean.Parser.Command.declaration then own else outer
  let here := match outer <|> own with
    | some o => match sigOf o stx with | some s => #[s] | none => #[]
    | none => #[]
  stx.getArgs.foldl (fun acc child => acc ++ sigs outer child) here

/-- Every proper prefix of `n`, innermost first; `anonymous` included, which no `open` can name. -/
private def ancestors : Name → List Name
  | .anonymous => []
  | .str p _ | .num p _ => p :: ancestors p

/-- The namespaces a module declares: its `Lean.namespacesExt` entries.  `namespacesExt` is no longer
    exported (Lean 4.36), so they are read from the module data, where its entries are plain `Name`s. -/
private unsafe def importedNamespacesUnsafe (d : ModuleData) : Array Name :=
  match d.entries.find? (·.1 == `Lean.namespacesExt) with
  | some (_, es) => unsafeCast es
  | none => #[]

@[implemented_by importedNamespacesUnsafe] private opaque importedNamespaces (d : ModuleData) : Array Name

/-- What the file NEEDS beyond its declarations' terms, read off the info trees the elaboration left.
    `dep` is per declaration, so a constant named only by `#eval`/`#check`/`#guard` (or a `simp` lemma
    the proof then dropped) is invisible to it, yet the file stops elaborating without its module.
    And `open N` needs a module declaring `N`: the namespaces come from each info node's
    `ContextInfo.openDecls` — Lean's own resolution, so a namespace-relative `open` is already the
    full name — plus the final scopes, for an `open` no later node sits under.  A namespace has no
    single home, so every module declaring it is a row: a constant under it, or its registration.
    Both sets are what a rename reads to stage a file without elaborating it, so they are complete:
    * `src_ref` also has what each `unrecordedIdents` identifier resolves to in its command's scope —
      `renameEdits` edits such an identifier, and no `.ilean` row says the file names it;
    * `open_ns` also has the namespace each command is IN (`namespace N` puts `N` in force without
      an `open`), which a batch that moves a namespace respells (`namespaceEdits`). -/
private def needRows (moduleName : String) (cmd : Elab.Command.State)
    (unrecorded : Array (Syntax × Elab.CommandContextInfo)) : Array String × Array String :=
  Id.run do
  let env := cmd.env
  -- Once: `moduleNames` builds a fresh array on every call, and `modOf` runs per constant.
  let modules := env.header.moduleNames
  let modOf (n : Name) : Name := match env.getModuleIdxFor? n with
    | some i => modules[i.toNat]!
    | none => moduleName.toName
  let simple (s : NameSet) (ds : List OpenDecl) : NameSet :=
    ds.foldl (fun s d => match d with | .simple ns _ => s.insert ns | _ => s) s
  let (consts, opened) := cmd.infoState.trees.foldl (fun acc t => t.foldInfo (fun ci info (cs, os) =>
    let cs := match info with
      | .ofTermInfo ti => match ti.expr with | .const n _ => cs.insert n | _ => cs
      | _ => cs
    let os := if ci.currNamespace.isAnonymous then os else os.insert ci.currNamespace
    (cs, simple os ci.openDecls)) acc) ((∅ : NameSet), (∅ : NameSet))
  -- Raw names, not `resolvedAt`'s user names: `modOf` and the `.const` rows above key on the raw one.
  let consts := unrecorded.foldl (init := consts) fun cs (stx, c) =>
    (ResolveName.resolveGlobalName c.env c.options c.currNamespace c.openDecls stx.getId).foldl
      (fun cs (n, projs) => if projs.isEmpty then cs.insert n else cs) cs
  let opened := cmd.scopes.foldl (fun s sc => simple s sc.openDecls) opened
  let refs := consts.toArray.filterMap fun n =>
    (env.getModuleIdxFor? n).map fun _ => Db.row #[moduleName, toString n, toString (modOf n)]
  let mut homes : Std.HashSet (Name × Name) := {}
  for (n, _) in env.constants.toList do
    let n := (privateToUserName? n).getD n
    for p in ancestors n do
      if opened.contains p then homes := homes.insert (p, modOf n)
  let mut imported : NameSet := ∅
  for i in [0:modules.size] do
    for ns in importedNamespaces env.header.moduleData[i]! do
      imported := imported.insert ns
      if opened.contains ns then homes := homes.insert (ns, modules[i]!)
  for ns in env.getNamespaces.toArray do
    if opened.contains ns && !imported.contains ns then homes := homes.insert (ns, moduleName.toName)
  return (refs, homes.toArray.map fun (ns, m) => Db.row #[moduleName, toString ns, toString m])

/-- The uses an attribute registration makes, read off the elaborated environment: a `@[csimp]`
    theorem is used by the constant it replaces (its statement `@f = @g` names `f`), and an
    `@[implemented_by g]` constant `f` uses `g`.  Neither occurs in any term, so no `.ilean` row and
    no `dep` edge says the theorem or `g` is used, and a dead-declaration query deletes it.
    One record `(module, used, user, attribute)` per registration made by THIS module's constants. -/
private def attrRows (moduleName : String) (env : Environment) : Array String :=
  let local? (n : Name) := (env.getModuleIdxFor? n).isNone
  let csimp := (Compiler.CSimp.ext.getState env).thmNames.toList.filterMap fun thm => do
    guard (local? thm)
    let (_, .const f _, _) ← (← env.find? thm).type.eq? | none
    pure (Db.row #[moduleName, toString thm, toString f, "csimp"])
  let implBy := env.constants.map₂.foldl (init := #[]) fun acc n _ =>
    match Compiler.getImplementedBy? env n with
    | some impl => acc.push (Db.row #[moduleName, toString impl, toString n, "implemented_by"])
    | none => acc
  csimp.toArray ++ implBy

/-- Elaborate `path` against its imports and flatten every command it parsed.

    One file, one process: the caller forks. Elaborating in a loop retains an `Environment` per file
    and reached 18.3 GB on this repository before the OOM killer chose a different victim.

    No kernel check: the rows read the parse tree, the info trees and the scopes, and the build that
    wrote the `.olean` this run is keyed on already checked every declaration.  Code generation
    stays: a `notation` or `macro` of the file is compiled and run to parse the commands after it.

    With `skipRuns`, `run_cmd`/`run_elab`/`run_meta` are elaborated and not run (`elaborateOnly`),
    and the result counts only if it declares every constant the build's `.olean` of the module
    holds: a run that declares something the later commands use is what that test catches, and then
    this is `none` and the caller elaborates again with the runs. -/
public def ofFile (path moduleName : String) (skipRuns : Bool) : IO (Option Rows) := do
  let source ← IO.FS.readFile path
  initSearchPath (← findSysroot)
  let (inputCtx, _, frontend) ← match ← Elaborate.frontendOf path source moduleName.toName
      (skipRuns := skipRuns) (adjust := (debug.skipKernelTC.set · true)) with
    | .ok result => pure result
    | .error e => throw <| IO.userError <|
        if e.parsed then s!"{path}: cannot import {moduleName}'s dependencies"
        else s!"{path}: cannot parse the import header"
  if skipRuns then
    -- A file no build wrote an `.olean` for has nothing to check against, so its runs run.
    let olean ← findOLean moduleName.toName
    unless ← olean.pathExists do return none
    let (built, _) ← readModuleData olean
    -- The compiler's own names (`match_3`, `_proof_1`) are numbered per elaboration, not per source.
    unless built.constNames.all fun n => OleanRows.generatedName n || frontend.commandState.env.contains n do
      return none
  -- Elaboration errors are NOT fatal here. The tree is what the parser produced, and a file that
  -- fails to elaborate is exactly the file a refactor is about to be pointed at.
  -- The name position is in the 0-based UTF-16 coordinates `.ilean` records, because `decl_range`
  -- is what the index joins these statements against and that is the only key both sides share.
  -- The same coordinates for the declaration's whole range: `decl_range` takes it from here, since
  -- `.ilean`'s own range starts at the declaration keyword for some forms and omits the attributes.
  let stmts := (frontend.commands.foldl (fun acc cmd => acc ++ sigs none cmd) #[]).map fun s =>
    let pos := inputCtx.fileMap.utf8PosToLspPos s.name
    let lo := inputCtx.fileMap.utf8PosToLspPos s.lo
    let hi := inputCtx.fileMap.utf8PosToLspPos s.hi
    Db.row #[moduleName, toString pos.line, toString pos.character, toString lo.line,
             toString lo.character, toString hi.line, toString hi.character,
             String.Pos.Raw.extract source s.b0 s.b1]
  let trees := frontend.commandState.infoState.trees.toArray
  let (references, _) ← (Server.findModuleRefs inputCtx.fileMap trees).toLspModuleRefs
  let (refs, opens) := needRows moduleName frontend.commandState
    (Elaborate.unrecordedIdents inputCtx.fileMap references trees frontend.commands)
  return some { stmts := stmts, refs := refs, opens := opens, attrs := attrRows moduleName frontend.commandState.env,
                scopes := RenameRows.scopeRows moduleName trees,
                sites := RenameRows.siteRows moduleName inputCtx.fileMap references trees frontend.commands,
                nodes := (nodesOfCommands frontend.commands).map (fun n =>
                  Db.row #[moduleName, toString n.id, toString n.parent, n.kind, toString n.b0, toString n.b1,
                           Db.cell n.hash, toString n.nodes]) }

/-- The oracle of `scripts/test-rename-rows.sh`: elaborate `path` and print every way the stored
    `rn_*` rows of `moduleName` differ from the elaboration (`RenameRows.check`); the exit code is the count. -/
public def checkRenameRows (dbPath path moduleName : String) : IO UInt32 := do
  let source ← IO.FS.readFile path
  initSearchPath (← findSysroot)
  let (inputCtx, _, frontend) ← match ← Elaborate.frontendOf path source moduleName.toName
      (adjust := (debug.skipKernelTC.set · true)) with
    | .ok result => pure result
    | .error e => throw <| IO.userError s!"{path}: cannot elaborate (parsed header: {e.parsed})"
  let trees := frontend.commandState.infoState.trees.toArray
  let (references, _) ← (Server.findModuleRefs inputCtx.fileMap trees).toLspModuleRefs
  let bad ← RenameRows.check dbPath moduleName frontend.commandState.env inputCtx.fileMap references trees frontend.commands
  for b in bad do IO.println b
  return bad.size.toUInt32

end LeanRefactor.SyntaxRows
