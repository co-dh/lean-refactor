module

-- `public` because the signature below is spelled in Lean's own types.
public import Lean
import LeanRefactor.Db
import Lake
import Lake.Load

open Lean

namespace LeanRefactor.Elaborate

/-- Why a file's import header could not be used.  `parsed` is false when the header did not even
    parse; `messages` is the log UNPRINTED, so each caller keeps its own reporting. -/
public structure HeaderError where
  parsed : Bool
  messages : MessageLog

/-- The repository-relative spelling of a source path as a module name: right when the source dir is
    the repository root, the only guess available for a file no Lake target builds. -/
private def spellingOfPath (path : String) : Except String String := do
  unless path.endsWith ".lean" do throw s!"not a Lean source file: {path}"
  let relative := if path.startsWith "./" then path.drop 2 else path
  if relative.startsWith "/" then throw "source selector must be relative to the repository root"
  pure <| (relative.dropEnd 5).replace "/" "."

builtin_initialize workspaceRef : IO.Ref (Array (String × Lake.Workspace)) ← IO.mkRef #[]

/-- Lake's workspace of the package at `dir` (`.`: the current directory), loaded once per directory, the way
    `lake` itself loads it. -/
private def lakeWorkspace (dir : System.FilePath := ".") : IO Lake.Workspace := do
  let cwd ← IO.currentDir
  let wsDir := if dir == "." then cwd else cwd / dir
  if let some (_, ws) := (← workspaceRef.get).find? (·.1 == wsDir.toString) then return ws
  let (elan?, lean?, lake?) ← Lake.findInstall?
  let (some lean, some lake) := (lean?, lake?)
    | throw <| IO.userError "loading the lake workspace: no Lean or Lake installation found (run under `lake env`)"
  -- `findInstall?` reads the install from this binary's path, which is no lake's, so it falls back to
  -- `LAKE_HOME` with a lake build's layout (a `libLake.so` no toolchain has, in every setup's plugins).
  -- The lake that ran us (`LAKE`) sits beside its `lean`, which is how lake itself finds its install.
  let lake := if (← IO.getEnv "LAKE").map .mk == some (lean.binDir / Lake.lakeExe) then .ofLean lean else lake
  let env ← match ← (Lake.Env.compute lake lean elan?).toBaseIO with
    | .ok env => pure env
    | .error e => throw <| IO.userError s!"loading the lake workspace: {e}"
  let (ws?, log) ← (Lake.loadWorkspace { lakeEnv := env, wsDir }).captureLog
  let some ws := ws? | throw <| IO.userError s!"loading the lake workspace of {wsDir}:\n{log}"
  workspaceRef.modify (·.push (wsDir.toString, ws))
  return ws

/-- Where the parent keeps what it prepared for its children (`withSetups`): the setups lake
    computed for it (`lakeSetups`), and the module of every path it resolved.  The variable hands that directory
    to the children: set, even empty, it marks a child, which never runs lake. -/
builtin_initialize preparedSetups : IO.Ref (Option System.FilePath) ← IO.mkRef none
public def setupsVar : String := "LEAN_REFACTOR_SETUPS"

/-- The environment a child is spawned with: this process's prepared directory, else the one it
    was handed as a child itself. -/
public def childEnv : IO (Array (String × Option String)) := do
  let inherited := (← IO.getEnv setupsVar).getD ""
  return #[(setupsVar, some ((← preparedSetups.get).map toString |>.getD inherited))]

/-- The directory prepared for this process: its own (a parent in `withSetups`) or the one it was handed. -/
private def preparedDir? : IO (Option System.FilePath) := do
  let own ← preparedSetups.get
  let handed := (← IO.getEnv setupsVar).bind fun d => if d.isEmpty then none else some (System.FilePath.mk d)
  return own.orElse fun _ => handed

/-- `<path>.<ext>` in the directory prepared for this process, where a parent hands a child per file
    what it read for it (`withSetups`); `none` outside one. -/
public def preparedPath? (path ext : String) : IO (Option System.FilePath) :=
  return (← preparedDir?).map fun dir => (dir / path).addExtension ext

private def preparedFile (dir : System.FilePath) (path : String) : System.FilePath :=
  (dir / path).addExtension "setup.json"

/-- The module `path` is a target of (empty: none builds it), as the parent resolved it. -/
private def moduleFile (dir : System.FilePath) (path : String) : System.FilePath :=
  (dir / path).addExtension "module"

/-- The module a Lake target of the root package builds from the source file `path`, read from the
    package's configuration (`Package.findModuleBySrc?`: every `lean_lib` with its `srcDir`, roots and
    globs, and every `lean_exe` root), never from the spelling of the path.  `none`: no target builds it. -/
private def workspaceModule? (path : String) : IO (Option Name) := do
  let relative := if path.startsWith "./" then path.drop 2 else path
  let ws ← lakeWorkspace
  return ws.root.findModuleBySrc? ((← IO.currentDir) / relative.toString) |>.map (·.name)

/-- `workspaceModule?`, or the answer the parent already prepared (`withSetups`): loading the workspace
    runs `git` per dependency, so a child per file must not load it again. -/
public def targetModule? (path : String) : IO (Option Name) := do
  if let some dir ← preparedDir? then
    let f := moduleFile dir path
    if ← f.pathExists then
      let m := (← IO.FS.readFile f).trimAscii.toString
      return if m.isEmpty then none else some m.toName
  workspaceModule? path

/-- The source file, relative to the package at `dir`, of the module `name` that one of its Lake targets
    builds (a `lean_lib` module or a `lean_exe` root); `none`: no target builds `name`. -/
public def targetSource? (dir : System.FilePath) (name : Name) : IO (Option String) := do
  return (← lakeWorkspace dir).root.findTargetModule? name |>.map (·.relLeanFile.toString)

/-- The module of the source file `path`: its target's, else (no target builds it) the path's spelling. -/
public def moduleNameOfPath (path : String) : IO String := do
  match ← targetModule? path with
  | some m => return m.toString
  | none => IO.ofExcept (spellingOfPath path |>.mapError IO.userError)

/-- `moduleNameOfPath` with its failure as a message, for the callers that report it and go on. -/
public def moduleNameOf? (path : String) : IO (Except String String) :=
  return (← (moduleNameOfPath path).toBaseIO).mapError toString

/-- The imports of `is` that a lib of the workspace builds (`Workspace.findModule?`): the
    toolchain's, and a module outside every lib, are no lake target. -/
public def lakeTargets (is : Array Import) : IO (Array Name) := do
  let ws ← lakeWorkspace
  return is.map (·.module) |>.filter (ws.findModule? · |>.isSome)

/-- The lake targets `path` imports; throws, naming the file, when its header does not parse. -/
private def importTargets (path : String) : IO (Array Name) := do
  let (is, _, log) ← Elab.parseImports (← IO.FS.readFile path) path
  if log.hasErrors then
    throw <| IO.userError s!"{path}: the import header does not parse:\n\
      {"\n".intercalate (← log.toList.mapM (·.toString))}"
  lakeTargets is

/-- Stop unless lake would build none of `mods`, the imports of `paths` (`lake build --no-build`):
    lake's setup of a file (`lakeSetups`) fails per file on a stale import, where this names the
    stale imports once and stops the run before any child reads them. -/
private def noBuild (paths : Array String) (mods : Array Name) : IO Unit := do
  let names := mods.toList.eraseDups.map toString
  if names.isEmpty then return
  let out ← IO.Process.output { cmd := "lake", args := #["build", "--no-build"] ++ names.toArray }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"{", ".intercalate paths.toList}: imports that are not up to date \
      (lake names them):\n{out.stdout}{out.stderr}stopped before reading them; build them first: \
      `lake build {" ".intercalate names}`"

/-- Where `withSetups` records why it could not prepare `path`'s setup: its child reports that. -/
private def failedFile (dir : System.FilePath) (path : String) : System.FilePath :=
  (dir / path).addExtension "setup.err"


/-- What `lake setup-file p` prints for each of `paths` (`Lake.setupServerModule`, the setup Lake hands
    the editor), computed in this process on the workspace already loaded: a `lake setup-file` per file
    loaded the workspace again (`git` per dependency) each time.  `checkNoBuild` because it neither
    builds nor exits, where `runBuild` under `noBuild` exits the process on a stale target.  A failure,
    stale or not, is that file's, and names the targets lake registered as failed (caption, own error
    entries) from a job queue of ours, which lake otherwise drains into its progress output, where
    every import's warnings are replayed.  Callers still stop on stale imports first (`noBuild`),
    which lake names; what reaches here is a stale target that is not an import (an extern lib). -/
private def lakeSetups (paths : Array String) : IO (Array (Except String ModuleSetup)) := do
  let ws ← lakeWorkspace
  let cwd ← IO.currentDir
  let jobs ← IO.mkRef (#[] : Array (Lake.Job ModuleSetup))
  -- lake's queue of registered jobs is what its monitor drains and prints; ours is read afterwards
  let reg ← IO.mkRef (#[] : Array Lake.OpaqueJob)
  let build : Lake.FetchM (Lake.Job Unit) := do
    let js ← paths.mapM fun (p : String) => do Lake.setupServerModule p (← IO.FS.realPath (cwd / p)) none
    jobs.set js
    return Lake.Job.mixArray js
  let ok ← ws.checkNoBuild <| Lake.FetchM.ofFn fun fetch pkg? stack store ctx log =>
    build.toFn fetch pkg? stack store {ctx with registeredJobs := reg} log
  let js ← jobs.get
  unless js.size == paths.size do
    throw <| IO.userError s!"lake prepared {js.size} of {paths.size} setups ({", ".intercalate paths.toList})"
  -- A failed job's state is its dependency's, copied by `bind`, so dependents repeat a target's error:
  -- the failure is its error entries (or the rebuild it wanted), and the targets that failed with it
  -- are listed under it, in registration order (dependencies first).
  let mut failed : Array (String × Array String) := #[]
  for j in ← reg.get do
    if let .error _ s ← IO.wait j.task then
      let errs := s.log.entries.filter (·.level == .error) |>.map (·.message)
      let msg := if errs.isEmpty then "it would build a target that is not up to date" else "\n".intercalate errs.toList
      match failed.findIdx? (·.1 == msg) with
      | some i => failed := failed.modify i fun (m, cs) => (m, cs.push j.caption)
      | none => failed := failed.push (msg, #[j.caption])
  -- the first targets of a group are the ones the rest waited on; a long tail is counted, not listed
  let why := "\n".intercalate <| failed.toList.map fun (m, cs) =>
    s!"  {m}\n    (targets: {", ".intercalate (cs.toList.take 3)}{if cs.size > 3 then s!", and {cs.size - 3} more" else ""})"
  (paths.zip js).mapM fun (p, j) => do
    match ← j.wait with
    | .ok setup _ => return .ok setup
    | .error .. => return .error s!"{p}: lake's `setup-file` computation failed (build {if ok then "ok" else "failed"}):\n{why}"

/-- The setup of a file no build wrote one for: the one the parent prepared, else (in the parent
    only) `lakeSetups`'. -/
private def lakeSetupFile (path : String) (built : System.FilePath) : IO ModuleSetup := do
  let env? ← IO.getEnv setupsVar
  if let some dir ← preparedDir? then
    if ← (preparedFile dir path).pathExists then return ← ModuleSetup.load (preparedFile dir path)
    if ← (failedFile dir path).pathExists then throw <| IO.userError (← IO.FS.readFile (failedFile dir path))
  if env?.isSome then
    throw <| IO.userError s!"{path}: {built} does not exist and the parent prepared no setup for it; \
      a child never computes one, which loads the lake workspace (`git` per dependency)"
  noBuild #[path] (← importTargets path)
  match ← lakeSetups #[path] with
  | #[.ok setup] => return setup
  | #[.error e] => throw <| IO.userError s!"{built} does not exist (no build wrote it), and {e}"
  | rs => throw <| IO.userError s!"{path}: lake returned {rs.size} setups for one file"

/-- Every `[name, hash]` pair anywhere in a lake trace: how a trace lists each input it hashed. -/
private partial def hashPairs : Json → Array (String × String)
  | .arr #[.str p, .str h] => #[(p, h)]
  | .arr xs => xs.flatMap hashPairs
  | .obj kvs => kvs.foldl (fun acc _ v => acc ++ hashPairs v) #[]
  | _ => #[]

/-- Refuse a `.lake` that mixes two builds: a library `mainModule`'s trace recorded at its last build
    whose `.hash` now says it was rebuilt since.  A failed or interrupted build leaves exactly that, and
    loading such a set runs native code compiled against another layout of the same structures — a
    segfault in `initialize`, not an error.  A loaded library the trace does not list (an
    `extern_lib`, which lake leaves out of a module's trace) has nothing to compare against. -/
public def checkLibraries (path : String) (mainModule : Name) (setup : ModuleSetup) : IO Unit := do
  let loaded := setup.dynlibs ++ (setup.plugins.map (·.path))
  if loaded.isEmpty then return
  let trace := mainModule.components.foldl (fun p c => p / c.toString) (System.FilePath.mk Db.buildDir)
    |>.addExtension "trace"
  let fix := s!"run `lake build {mainModule}` (with any declaration edited ahead of a refactor stashed: \
    `git stash; lake build {mainModule}; git stash pop`)"
  unless ← trace.pathExists do
    throw <| IO.userError s!"{path}: {trace} does not exist, so which libraries `{mainModule}` was \
      built against is unknown; {fix}"
  let json ← IO.ofExcept <| (Json.parse (← IO.FS.readFile trace)).mapError (s!"{trace}: " ++ ·)
  let recorded := hashPairs (json.getObjValD "inputs")
  -- Lake's resolution of the workspace NOW: each package's `<root>/.lake/build/lib/lean` on the path.
  let resolved := ((← IO.getEnv "LEAN_PATH").map System.SearchPath.parse |>.getD []).filterMap (·.parent)
  for lib in loaded do
    let some (_, built) := recorded.find? (·.1 == lib.toString) | continue
    -- A `.lake` copied from another tree keeps that tree's library paths in its setups while the
    -- imports read THIS tree's `.olean`s, so this tree's copy of the library must match as well.
    -- A library already where the workspace resolves its package (a `require`d package's own
    -- `.lake`) is the one in use; there is no copy of it under this package's `.lake`.
    let parts := lib.components
    let local? := if lib.parent.any resolved.contains then none
      else parts.findIdx? (· == ".lake") |>.map fun i => System.mkFilePath (parts.drop i)
    let copies := match local? with
      | some l => if l.toString != lib.toString then #[lib, l] else #[lib]
      | none => #[lib]
    for copy in copies do
      let hashFile := copy.toString ++ ".hash"
      unless ← System.FilePath.pathExists hashFile do
        throw <| IO.userError s!"{path}: {hashFile} does not exist, so whether {copy} is the build \
          `{mainModule}` was compiled against is unknown; {fix}"
      let now := (← IO.FS.readFile hashFile).trimAscii.toString
      unless now == built do
        throw <| IO.userError s!"{path}: `{mainModule}` was built against {lib} at hash {built}, but \
          {copy} is at {now}: .lake mixes two builds, and loading the library would run native code \
          compiled against another form of the `.olean`s it is imported with.  {fix}"

/-- Where lake wrote `mainModule`'s setup at its last build. -/
public def setupFile (mainModule : Name) : System.FilePath :=
  mainModule.components.foldl (fun p c => p / c.toString) (System.FilePath.mk Db.irDir) |>.addExtension "setup.json"

/-- The setup lake handed `lean` when it last built `mainModule`: `.lake/build/ir/<M>.setup.json`,
    checked against the libraries on disk.  The last build's, a file read, and not lake's, which
    loads the workspace (`git` per dependency); only a file no build wrote a setup for (one no target
    builds) asks lake (`lakeSetups`).
    `refresh` is for the operations that run on a module that does not build (its imports changed
    under it): there the last build's setup is out of date by construction, so lake's is taken. -/
public def setupOf (path : String) (mainModule : Name) (refresh := false) : IO ModuleSetup := do
  let file := setupFile mainModule
  unless ← file.pathExists do return ← lakeSetupFile path file
  let setup ← ModuleSetup.load file
  try checkLibraries path mainModule setup
  catch e =>
    unless refresh do throw e
    IO.eprintln s!"{path}: the setup of its last build is out of date, so lake's is used: {e}"
    return ← lakeSetupFile path file
  return setup

/-- Run `k` with a setup prepared for every file of `paths` no build wrote one for: lake's setup of
    all of them in one in-process build (`lakeSetups`), before `k` forks the children that elaborate
    them, because each child computing it would load the workspace again (`git` per dependency).
    Inside another `withSetups`, it adds to that one's directory.  A stale import stops the run;
    a file whose setup cannot be prepared (its header does not parse, or lake's computation fails)
    gets the reason in `failedFile`, which its child reports. -/
public def withSetups {α : Type} (paths : Array String) (k : IO α) : IO α := do
  let outer ← preparedSetups.get
  let dir ← match outer with | some d => pure d | none => IO.FS.createTempDir
  try
    -- The module of each path is resolved here once and handed to the children, because resolving it in
    -- a child loads the Lake workspace, which runs `git` per dependency.  A path that does not resolve
    -- gets no file: its own use (`moduleNameOf?` below, or its child) raises the error.
    for p in paths do
      match ← (workspaceModule? p).toBaseIO with
      | .ok m =>
        if let some parent := (moduleFile dir p).parent then IO.FS.createDirAll parent
        IO.FS.writeFile (moduleFile dir p) ((m.map toString).getD "")
      | .error _ => pure ()
    -- One `return` per case: a `return` inside a nested action leaves the whole lambda, which once
    -- answered "missing" for exactly the files the outer `withSetups` had prepared.
    let missing ← paths.filterM fun p => do
      let .ok m ← moduleNameOf? p | return false
      if ← (setupFile m.toName).pathExists then return false
      let some d := outer | return true
      return !((← (preparedFile d p).pathExists) || (← (failedFile d p).pathExists))
    unless missing.isEmpty do
      let fail (p : String) (e : IO.Error) : IO Unit := do
        if let some parent := (failedFile dir p).parent then IO.FS.createDirAll parent
        IO.FS.writeFile (failedFile dir p) (toString e)
      let mut checked := #[]
      let mut mods := #[]
      for p in missing do
        try mods := mods ++ (← importTargets p); checked := checked.push p
        catch e => fail p e
      noBuild checked mods
      for (p, r) in checked.zip (← lakeSetups checked) do
        match r with
        | .ok setup =>
          if let some parent := (preparedFile dir p).parent then IO.FS.createDirAll parent
          IO.FS.writeFile (preparedFile dir p) (toJson setup).compress
        | .error e => fail p (IO.userError e)
    if outer.isSome then return ← k
    preparedSetups.set (some dir)
    try k finally preparedSetups.set none
  finally
    if outer.isNone then IO.FS.removeDirAll dir

/-- Elaborate `t` against `ty?` and stop: the term half of a command that then compiles and runs it. -/
private def elabTermOnly (t : Syntax) (ty? : Option Expr) : Elab.Command.CommandElabM Unit :=
  Elab.Command.runTermElabM fun _ => do
    discard <| Elab.Term.elabTermEnsuringType t ty?; Elab.Term.synthesizeSyntheticMVarsNoPostponing

/-- `run_cmd`/`run_elab`/`run_meta`: the `discard do …` term Lean's elaborator runs in monad `m`. -/
private def elabRunOnly (elems : TSyntax ``Lean.Parser.Term.doSeq) (m : Name) :
    Elab.Command.CommandElabM Unit := do
  elabTermOnly (← `(discard do $elems)) (mkApp (mkConst m) (mkConst ``Unit))

/-- The commands that run code — `#guard`, `#print axioms`, and every command Lean elaborates by
    `elabEvalCore` — elaborated as Lean elaborates them, minus the run: their info trees and messages
    are what the tool reads, and the run is what it does not (on rel, `#guard`'s and `run_cmd`'s
    compiled kernels were most of an `index`).  The verifying build still runs them.
    `run_cmd`/`run_elab`/`run_meta` only with `runs`: they exist to change the environment, so a
    caller that skips them checks the result against the build (`SyntaxRows.ofFile`). -/
private def elaborateOnly (runs : Bool) : Array (SyntaxNodeKind × Elab.Command.CommandElab) := #[
  (``Lean.Parser.Command.guardCmd, fun
    | `(command| #guard $e:term) => Elab.Command.liftTermElabM do
        discard <| Elab.Term.elabTermEnsuringType e (mkConst ``Bool)
        Elab.Term.synthesizeSyntheticMVarsNoPostponing
    | _ => Elab.throwUnsupportedSyntax),
  (``Lean.Parser.Command.eval, fun
    | `(#eval $t) => elabTermOnly t none
    | _ => Elab.throwUnsupportedSyntax),
  (``Lean.Parser.Command.evalBang, fun
    | `(#eval! $t) => elabTermOnly t none
    | _ => Elab.throwUnsupportedSyntax),
  (``Lean.Parser.Command.printAxioms, fun
    | `(#print axioms $id) => Elab.Command.liftCoreM <| discard <| Elab.realizeGlobalConstWithInfos id
    | _ => Elab.throwUnsupportedSyntax)] ++ if !runs then #[] else #[
  (``Lean.runCmd, fun
    | `(run_cmd $elems:doSeq) => elabRunOnly elems ``Elab.Command.CommandElabM
    | _ => Elab.throwUnsupportedSyntax),
  (``Lean.runElab, fun
    | `(run_elab $elems:doSeq) => elabRunOnly elems ``Elab.Term.TermElabM
    | _ => Elab.throwUnsupportedSyntax),
  (``Lean.runMeta, fun
    | `(run_meta $elems:doSeq) => elabRunOnly elems ``Meta.MetaM
    | _ => Elab.throwUnsupportedSyntax)]

/-- Build the environment `header` imports, set up as `lean` sets it up under lake: the module's
    `dynlibs` loaded and its `plugins` handed to the import, so an imported `initialize` that calls
    an `@[extern]` finds the native symbol (without them: "Could not find native implementation of
    external declaration"), and the module's options in force.
    Every elaboration the tool runs starts from this import, so `elaborateOnly` is installed here: the
    elaborator table is read into the environment at import, so every command run over it uses
    `elaborateOnly`; the builtin table is put back after, for any later import. -/
public def headerEnv (path : String) (header : Elab.HeaderSyntax) (messages : MessageLog)
    (inputCtx : Parser.InputContext) (mainModule : Name) (refresh := false) (skipRuns := false) :
    IO (Environment × MessageLog × Options) := do
  let setup ← setupOf path mainModule refresh
  -- the toolchain's own libraries (Lake's, for a lakefile) are already this process's: loaded again
  -- they register their environment extensions twice
  let sysroot := (← findSysroot).toString
  let theirs (l : System.FilePath) := !l.toString.startsWith sysroot
  (setup.dynlibs.filter theirs).forM Lean.loadDynlib
  let opts := setup.options.toOptions
  let table := Elab.Command.commandElabAttribute.tableRef
  let builtins ← table.get
  -- `withImporting` switches initializer execution off after every import, so a second import in
  -- this process (a verification after the first elaboration) must switch it on again
  unsafe enableInitializersExecution
  let (env, messages) ← try
      for (kind, run) in elaborateOnly skipRuns do
        Elab.Command.commandElabAttribute.addBuiltin kind (`LeanRefactor.elaborateOnly ++ kind) run
      Elab.processHeader header opts messages inputCtx
        (plugins := setup.plugins.filter (theirs ·.path)) (mainModule := mainModule)
    finally table.set builtins
  return (env, messages, opts)

/-- Parse `source`'s import header, build the environment its imports define, and run the frontend
    over the rest.  Stops there: what a COMMAND error means is the caller's decision, not this one's.
    The environment handed back is the one the IMPORTS built, which is what re-elaborating an edit
    of the same file needs; `frontend.commandState.env` is the one the commands left behind.
    With `stop?`, the commands end after the first that leaves it true of the environment: reading
    one declaration's elaborated form costs the commands up to it, not the whole file.
    `prepare` extends the imported environment before the commands run (declarations the file does
    not write, such as temporary instances); the environment handed back stays the imports' own.
    `refresh` as in `setupOf`, `skipRuns` as `runs` in `elaborateOnly`; `adjust` changes the options
    the commands start with. -/
public def frontendOf (path source : String) (mainModule : Name)
    (stop? : Option (Environment → Bool) := none)
    (prepare : Environment → Options → IO Environment := fun env _ => pure env) (refresh := false)
    (skipRuns := false) (adjust : Options → Options := id) :
    IO (Except HeaderError (Parser.InputContext × Environment × Elab.Frontend.State)) := do
  let inputCtx := Parser.mkInputContext source path
  let (header, parserState, headerMessages) ← Parser.parseHeader inputCtx
  if headerMessages.hasErrors then return .error { parsed := false, messages := headerMessages }
  let (env, headerMessages, opts) ←
    headerEnv path header headerMessages inputCtx mainModule refresh skipRuns
  if headerMessages.hasErrors then return .error { parsed := true, messages := headerMessages }
  let opts := adjust opts
  let commandState := Elab.Command.mkState (← prepare env opts) {} opts
  let some stop := stop?
    | return .ok (inputCtx, env, ← Elab.IO.processCommands inputCtx parserState commandState)
  let mut st : Elab.Frontend.State := { commandState, parserState, cmdPos := parserState.pos }
  repeat
    let (done, st') ← (Elab.Frontend.processCommand.run { inputCtx }).run st
    st := st'
    if done || stop st.commandState.env then break
  return .ok (inputCtx, env, st)

/-! ## The identifiers an elaboration left unrecorded

`rename` (`renameEdits`) and the index (`SyntaxRows`) both read them, so they are defined once: the
index records what each resolves to, and a rename stages a file by that record instead of by text. -/

/-- The scope `p`'s command was elaborated in: its environment, namespace and `open`s, which the
    end-of-file state has already popped.  The innermost command holding `p` counts: `open N in cmd`
    elaborates `cmd` as a command of its own with `N` open, which the outer command has popped. -/
public partial def commandCtxAt? (trees : Array Elab.InfoTree) (p : String.Pos.Raw) :
    Option Elab.CommandContextInfo :=
  trees.findSome? fun
    | .context (.commandCtx c) (.node info children) =>
      info.stx.getRange?.bind fun r =>
        if r.start ≤ p && p < r.stop then (commandCtxAt? children.toArray p).orElse fun _ => some c else none
    | .context _ t => commandCtxAt? #[t] p
    | .node _ children => commandCtxAt? children.toArray p
    | _ => none

/-- The global constants `id` names in `c`'s scope over `env`, by the names their sources declare
    them by (a `private` one's, not its `_private` mangling); a reading that leaves trailing
    components as projections is not a name for a constant. -/
public def resolvedAt (c : Elab.CommandContextInfo) (env : Environment) (id : Name) : List Name :=
  (ResolveName.resolveGlobalName env c.options c.currNamespace c.openDecls id).filterMap fun
    | (n, []) => some ((privateToUserName? n).getD n) | _ => none

public partial def identsIn (stx : Syntax) : Array Syntax :=
  (if stx.isIdent then #[stx] else #[]) ++ stx.getArgs.flatMap identsIn

/-- The identifiers of `stx` in a slot that can REFER to a declaration.  The grammar has slots whose
    identifier is a KEY into something else — `(Q := e)` names a binder of the callee, `{ Q := e }`
    and `s with Q := e` a field of the structure — so resolving that text in scope finds whatever
    unrelated constant happens to be called `Q`.  The value `e` in each is still a term. -/
public partial def referenceIdents (stx : Syntax) : Array Syntax :=
  if stx.isIdent then #[stx]
  else if stx.isOfKind ``Lean.Parser.Term.namedArgument then referenceIdents stx[3]
  else if stx.isOfKind ``Lean.Parser.Term.structInstLVal then
    -- Only an array index `[i]` in a field path is a term; every name in it is a field.
    (stx[1].getArgs.filter (·.isOfKind ``Lean.Parser.Term.structInstArrayRef)).flatMap referenceIdents
  -- A namespace slot names a namespace even where a constant of that name exists (`namespaceEdits`).
  else if [``Lean.Parser.Command.namespace, ``Lean.Parser.Command.section, ``Lean.Parser.Command.end,
      ``Lean.Parser.Command.openSimple, ``Lean.Parser.Command.openScoped].any stx.isOfKind then #[]
  else if [``Lean.Parser.Command.openOnly, ``Lean.Parser.Command.openHiding].any stx.isOfKind then
    referenceIdents stx[2]
  -- `open N renaming a → b`: `b` is the name being introduced, not a reference.
  else if stx.isOfKind ``Lean.Parser.Command.openRenaming then stx[2].getSepArgs.flatMap (referenceIdents ·[0])
  else if stx.isOfKind ``Lean.Parser.Command.export then referenceIdents stx[3]
  else stx.getArgs.flatMap referenceIdents

/-- Every identifier of `commands` in a reference slot that no reference of `refs` (constant OR local)
    starts at — `unfold`'s arguments, template bodies, `open … (x)` lists — with its command's scope.
    A local is recorded, so `fun n => n` is not here however many constants end in `n`. -/
public def unrecordedIdents (fileMap : FileMap) (refs : Lsp.ModuleRefs) (trees : Array Elab.InfoTree)
    (commands : Array Syntax) : Array (Syntax × Elab.CommandContextInfo) := Id.run do
  let mut recorded : Std.HashSet Nat := {}
  for (_, info) in refs do
    for loc in info.usages ++ info.definition?.toArray do
      recorded := recorded.insert (fileMap.lspPosToUtf8Pos loc.range.start).byteIdx
  let mut out := #[]
  for cmd in commands do
    for stx in referenceIdents cmd do
      let some range := stx.getRange? | continue
      unless recorded.contains range.start.byteIdx do
        if let some c := commandCtxAt? trees range.start then out := out.push (stx, c)
  return out

/-- Every `TermInfo` of `trees`, each with the context it was elaborated in. -/
public def termInfos (trees : Array Elab.InfoTree) : Array (Elab.ContextInfo × Elab.TermInfo) :=
  trees.foldl (init := #[]) fun acc tree =>
    tree.foldInfo (fun ci info acc => match info with
      | .ofTermInfo ti => acc.push (ci, ti)
      | _ => acc) acc

/-- The source ranges of every pattern of every `match` the elaborator ran.  `fun ⟨a, b⟩`, `let ⟨a, b⟩ :=`,
    `if let`, a `do` pattern, `intro ⟨a, b⟩` and an equation-style definition all reach the elaborator as
    a `match` whose patterns are the author's own syntax, so their ranges are original. -/
public def patternRanges (infos : Array (Elab.ContextInfo × Elab.TermInfo)) : Array Syntax.Range := Id.run do
  let mut ranges := #[]
  for (_, ti) in infos do
    unless ti.stx.isOfKind ``Lean.Parser.Term.match do continue
    for alts in ti.stx.getArgs do
      unless alts.isOfKind ``Lean.Parser.Term.matchAlts do continue
      for alt in alts[0].getArgs do
        for pats in alt[1].getSepArgs do
          for pat in pats.getSepArgs do
            if let some r := pat.getRange? (canonicalOnly := true) then ranges := ranges.push r
  return ranges

/-- Whether `lctx` has a local named by a prefix of `id`, as Lean's local resolution reads `n.f` as
    the local `n` projected: such a local shadows every global `id` could mean. -/
public def lctxShadows (lctx : LocalContext) (id : Name) : Bool :=
  -- `Name.append` panics on a macro-scoped component (`_@`), so the prefix is rebuilt component by component.
  let rebuild (n : Name) : Name → Name := fun | .str _ s => .str n s | .num _ k => .num n k | .anonymous => n
  (List.range id.getNumParts).any fun i =>
    (lctx.findFromUserName? ((id.components.take (i + 1)).foldl rebuild .anonymous)).isSome

/-- Every identifier some macro expansion's output names under a local that shadows it: what an
    unhygienic template's identifier needs to know, since it resolves where the template is USED. -/
public def expansionShadowed (trees : Array Elab.InfoTree) : NameSet :=
  trees.foldl (init := ∅) fun acc t => t.foldInfo (init := acc) fun _ info acc => match info with
    | .ofMacroExpansionInfo m => (identsIn m.output).foldl (init := acc) fun acc i =>
        if lctxShadows m.lctx i.getId then acc.insert i.getId else acc
    | _ => acc

end LeanRefactor.Elaborate
