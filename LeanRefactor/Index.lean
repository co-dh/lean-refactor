module

import Lean
public import LeanRefactor.Db
import LeanRefactor.Elaborate
import LeanRefactor.Fork
import LeanRefactor.IleanRows
import LeanRefactor.OleanRows
import LeanRefactor.RenameRows
import LeanRefactor.SyntaxRows

open Lean LeanRefactor.Fork

namespace LeanRefactor.Index

/-- A built module found under `buildDir`: its dotted name (the SQL key), the hierarchical name the
    olean header knows (from the path, exactly as the compiler's `moduleNameOfFileName`), the derived
    source path, the two artifact hashes, and the path of its `.ilean` below `buildDir`. -/
private structure Module where
  name      : String
  srcName   : Name
  source    : String
  ileanHash : String
  oleanHash : String
  relPath   : String

/-- Read `p`, trimmed.  A missing hash file is an error, never `""`: an empty hash stored and an
    empty hash scanned compare equal, so the module would count as up to date forever. -/
private def readTrimmed (p : System.FilePath) : IO String := do
  return (← IO.FS.readFile p).trimAscii.toString

/-- The trimmed contents of every existing `X.olean*.hash` file in `dir`, in sorted filename order,
    joined by `,`. Lean 4.28 splits a module into `X.olean`, `X.olean.private` and `X.olean.server`,
    each with its own `.hash`; an ordinary module has only `X.olean.hash`. -/
private def oleanHashes (dir : System.FilePath) (entries : Array IO.FS.DirEntry) (fileBase : String) : IO String := do
  let hashNames := (entries.filter fun e =>
      e.fileName.startsWith (fileBase ++ ".olean") && e.fileName.endsWith ".hash")
    |>.map (·.fileName)
    |>.qsort (· < ·)
  let mut parts := #[]
  for h in hashNames do
    parts := parts.push (← readTrimmed (dir / System.FilePath.mk h))
  return String.intercalate "," parts.toList

/-- Recurse `relDir` ("" for the build root) collecting every `.ilean` as a `Module`.
    A `.ilean` whose module name would be empty is skipped. -/
private partial def scanDir (buildDir relDir : String) : IO (Array Module) := do
  let dir := System.FilePath.mk buildDir / System.FilePath.mk relDir
  let entries ← System.FilePath.readDir dir
  let mut acc := #[]
  for entry in entries do
    if ← entry.path.isDir then
      acc := acc ++ (← scanDir buildDir (relDir ++ entry.fileName ++ "/"))
    else if entry.fileName.endsWith ".ilean" then
      let rel := relDir ++ entry.fileName
      let base := (rel.dropEnd ".ilean".length).toString
      unless base.isEmpty do
        let name := base.replace "/" "."
        let ileanHash ← readTrimmed (dir / System.FilePath.mk (entry.fileName ++ ".hash"))
        let oleanHash ← oleanHashes dir entries ((entry.fileName.dropEnd ".ilean".length).toString)
        acc := acc.push {
          name,
          srcName := (System.FilePath.mk base).components.foldl Name.mkStr Name.anonymous,
          source := name.replace "." "/" ++ ".lean",
          ileanHash, oleanHash, relPath := rel }
  return acc

/-- The directories below the repository `root` that hold a lakefile of their own: nested lake
    packages, relative to `root`.  Their modules resolve through THEIR `.lake`, so the root's search
    path cannot elaborate them; each is a target of its own, reached with `-C <dir>`, and `index`
    reaches it by a child under its `lake env`. -/
public partial def nestedPackages (root : System.FilePath) (rel : System.FilePath := ".") :
    IO (Array System.FilePath) := do
  let mut out := #[]
  for entry in ← (root / rel).readDir do
    if entry.fileName.startsWith "." || !(← entry.path.isDir) then continue
    let sub := System.mkFilePath ((rel / entry.fileName).components.filter (· != "."))
    if ← Db.isPackage entry.path then out := out.push sub
    out := out ++ (← nestedPackages root sub)
  return out

/-- Say, once per line on stderr, which nested package still holds a database of its own: the
    repository has one index, at its root, and a reader that opens the nested file gets stale rows.
    Not deleted here: it is the person's file, and saying so is enough to stop it being read. -/
public def warnStaleIndexes (r : Db.Repo) (packages : Array System.FilePath) : IO Unit := do
  for pkg in packages do
    let stale := r.root / pkg / Db.indexPath
    if ← stale.pathExists then
      IO.eprintln s!"{stale}: stale index of nested package `{pkg}`; the repository's one index is \
        {r.db}, so this file can be deleted"

/-- The innermost nested package (from `nestedPackages`) whose tree holds `path`, compared by path
    component.  Innermost, because a package nested in a nested package owns its own files. -/
public def packageOf (packages : Array System.FilePath) (path : String) : Option System.FilePath :=
  let parts (p : System.FilePath) := p.components.filter (· != ".")
  packages.foldl (init := none) fun best pkg =>
    if (parts path).take (parts pkg).length == parts pkg &&
        best.all (fun b => (parts b).length < (parts pkg).length) then some pkg else best

/-- The `module` table as a map from name to the stored hash pair, restricted to the rows whose
    source is `owned` by the package being refreshed: one database holds every package of the
    repository, and a refresh must neither re-extract nor drop another package's modules. -/
private def storedModules (dbPath : String) (owned : String → Bool) :
    IO (Std.HashMap String (String × String)) := do
  -- A module whose extraction failed keeps its row with no hashes recorded (NULL); '' matches no
  -- scanned hash, so it reads as stale and the next run retries it, as the failure report promises.
  let sql := "select name, source, coalesce(ilean_hash, '') as ilean_hash, \
    coalesce(olean_hash, '') as olean_hash from module;"
  let .arr rows ← Db.query dbPath sql | throw <| IO.userError s!"{dbPath}: `{sql}` did not return an array"
  let mut map : Std.HashMap String (String × String) := {}
  for row in rows do
    let field (k : String) : IO String := match row.getObjValAs? String k with
      | .ok v => pure v
      | .error e => throw <| IO.userError s!"{dbPath}: module row {row.compress}: column {k}: {e}"
    if owned (← field "source") then
      map := map.insert (← field "name") (← field "ilean_hash", ← field "olean_hash")
  return map

/-- The scanned modules whose hash pair differs from the stored pair, plus scanned modules not
    stored at all. -/
private def staleModules (scanned : Array Module) (stored : Std.HashMap String (String × String)) : Array Module :=
  scanned.filter fun m =>
    match stored.get? m.name with
    | none => true
    | some (ileanHash, oleanHash) => ileanHash != m.ileanHash || oleanHash != m.oleanHash

/-- The stored modules the scan no longer found. -/
private def removedModules (scanned : Array Module) (stored : Std.HashMap String (String × String)) : Array String :=
  let scannedNames := scanned.foldl (fun (s : Std.HashSet String) m => s.insert m.name) ∅
  stored.fold (fun acc name _ => if scannedNames.contains name then acc else acc.push name) #[]

/-- SQL deleting every partition row owned by `modules` in one scan per table (for one refresh tx). -/
private def deletePartitionsSql (modules : Array String) : String :=
  if modules.isEmpty then "" else
  let list := String.intercalate ", " (modules.toList.map fun m => s!"'{Db.escaped m}'")
  s!"delete from decl_range where module in ({list});\n" ++
  s!"delete from decl_info where module in ({list});\n" ++
  s!"delete from use_site where use_module in ({list});\n" ++
  s!"delete from dep where module in ({list});\n" ++
  s!"delete from import_edge where src in ({list});\n" ++
  s!"delete from src_ref where module in ({list});\n" ++
  s!"delete from open_ns where module in ({list});\n" ++
  s!"delete from use_attr where module in ({list});\n" ++
  s!"delete from rn_scope where module in ({list});\n" ++
  s!"delete from rn_site where module in ({list});\n" ++
  s!"delete from rn_env where module in ({list});\n" ++
  -- Before the `module` rows they point at, or the ids are gone and the nodes are orphans.
  s!"delete from syntax_node where module in (select id from module where name in ({list}));\n" ++
  s!"delete from module where name in ({list});\n"

/-- SQL moving one batch's staged syntax rows into `syntax_node`, interning module/kind ids. -/
private def internStagedNodesSql : String :=
"insert into syntax_kind (id, name)
  select (select coalesce(max(id), 0) from syntax_kind) + row_number() over (order by kind), kind
  from (select distinct kind from syntax_node_in where kind not in (select name from syntax_kind));
insert into syntax_node (module, id, parent, kind, b0, b1, hash, nodes)
  select m.id, i.id, i.parent, k.id, i.b0, i.b1, i.hash, i.nodes
  from syntax_node_in i
  join module m on m.name = i.module
  join syntax_kind k on k.name = i.kind;
delete from syntax_node_in;\n"

/-- SQL moving one batch's staged statements onto `decl_info` and refining `decl_range`. -/
private def attachStatementsSql : String :=
"update decl_info set stmt = s.stmt
  from decl_stmt_in s
  join decl_range r on r.module = s.module and r.sl1 = s.sl1 and r.sc1 = s.sc1
  where decl_info.name = r.name and decl_info.module = r.module and s.stmt != '';
update decl_range set l1 = s.l1, c1 = s.c1, l2 = s.l2, c2 = s.c2
  from decl_stmt_in s
  where decl_range.module = s.module and decl_range.sl1 = s.sl1 and decl_range.sc1 = s.sc1;
delete from decl_stmt_in;\n"

/-- SQL writing the hash pair of each of `modules`, marking them up to date at commit. -/
private def recordHashesSql (modules : Array Module) : String :=
  modules.foldl (init := "") fun sql m =>
    sql ++ s!"update module set ilean_hash = '{Db.escaped m.ileanHash}', olean_hash = \
      '{Db.escaped m.oleanHash}' where name = '{Db.escaped m.name}';\n"

/-- The runtime's fixed line when an allocation fails (`lean_internal_panic_out_of_memory`).  The
    exit code is a plain 1, so this line is the only thing that tells an OOM from any other failure. -/
private def oomPanic : String := "INTERNAL PANIC: out of memory"

/-- Why a `syntax-rows` child that exited nonzero produced no rows, naming the memory cap when the
    runtime ran out of memory under it.  `cap` exports `CAP_MEM_MB`, the limit it set. -/
private def childCause (o : IO.Process.Output) : IO String := do
  let code := if o.exitCode > 128 then s!"was killed by signal {o.exitCode - 128}" else s!"exited {o.exitCode}"
  unless (o.stderr.splitOn "\n").any (·.trimAscii.toString == oomPanic) do
    return s!"the `syntax-rows` child {code}; its stderr is above"
  match ← IO.getEnv "CAP_MEM_MB" with
  | some mb => return s!"the `syntax-rows` child ran out of memory under cap's address-space \
      limit of {mb} MB (`ulimit -v`); raise it: `CAP_MEM_MB=<more than {mb}> lean-refactor index`"
  | none => return s!"the `syntax-rows` child ran out of memory with no cap limit in effect \
      (CAP_MEM_MB unset): the machine's memory or an outer `ulimit -v` was exhausted"

/-- A build directory outlives the sources that produced it: renaming `Fredy` to `Freyd` left 583
    `Fredy/*.ilean` behind in this repository's `.lake`, one of which still imports a package that is
    no longer required, so importing the scan as a whole failed outright.  An artefact whose source
    file is gone is not part of the repository being indexed — it cannot be edited, so nothing that
    reads this index can act on it.  Dropped, never silently: the count is reported. -/
private def withSources (dir : System.FilePath) (scanned : Array Module) : IO (Array Module × Nat) := do
  let mut kept := #[]
  for m in scanned do
    if ← (dir / m.source).pathExists then kept := kept.push m
    -- the derived path is right only for a `srcDir` at the root: ask the package's targets (`lean_lib` with
    -- its `srcDir`, `lean_exe` roots) before calling the artefact source-less
    else if let some src ← Elaborate.targetSource? dir m.srcName then
      if ← (dir / src).pathExists then kept := kept.push { m with source := src }
  return (kept, scanned.size - kept.size)

/-- Package `me`'s build directory, under its root `dir`, against the rows the database stores for
    it: (every scanned module with a source, the stale ones, the removed names, the source-less
    artefacts).  Reads hash files and one `select`, imports nothing, so it is what a no-op costs. -/
private def compare (dbPath : String) (dir : System.FilePath) (packages : Array System.FilePath)
    (me : Option System.FilePath) : IO (Array Module × Array Module × Array String × Nat) := do
  let (scanned, orphaned) ← withSources dir (← scanDir (dir / Db.buildDir).toString "")
  let stored ← storedModules dbPath fun source => packageOf packages source == me
  return (scanned, staleModules scanned stored, removedModules scanned stored, orphaned)

/-- Build the stale modules whose last build used a library that was rebuilt since (a `.lake` seeded
    from another tree, then partly rebuilt): each `syntax-rows` child would fail on it, once per module.
    ONE `lake build` of them, before the children start, because children that each build the shared
    imports race on the same artefacts.  True when it built, so the caller compares again. -/
private def rebuildMixed (stale : Array Module) : IO Bool := do
  let mut mixed : Array String := #[]
  for m in stale do
    let file := Elaborate.setupFile m.srcName
    unless ← file.pathExists do continue
    try Elaborate.checkLibraries m.source m.srcName (← ModuleSetup.load file)
    catch _ => mixed := mixed.push m.name
  if mixed.isEmpty then return false
  let args := #["build"] ++ mixed.map ("+" ++ ·)
  IO.eprintln s!"{mixed.size} stale module(s) were built against a library rebuilt since; running `lake {" ".intercalate args.toList}`"
  let out ← IO.Process.output { cmd := "lake", args }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"`lake {" ".intercalate args.toList}` exited {out.exitCode}:\n{out.stdout}{out.stderr}"
  return true

/-- The `rn_env` and `rn_closure` rows of every module outside the project that `direct` reaches
    through imports, read once per `.olean` key (`RenameRows.foreignKey`, which includes the schema version, so a reader change re-reads): the modules the key of
    `rn_foreign` still matches are followed through their stored `rn_closure` rows and not read.
    The project is the stored `module` rows and `stale`; the SQL deletes what a re-read replaces.
    Stage rows a module at a time and return the delete SQL. -/
private def stageForeignRows (dbPath : String) (stale : Array String) (direct : Array Name)
    (stage : String → Array String → IO Unit) : IO String := do
  initSearchPath (← findSysroot)
  let pairs (sql a b : String) : IO (Array (String × String)) := do
    let .arr rs ← Db.query dbPath sql | throw <| IO.userError s!"{dbPath}: `{sql}` did not return an array"
    rs.mapM fun r => match r.getObjValAs? String a, r.getObjValAs? String b with
      | .ok x, .ok y => pure (x, y)
      | _, _ => throw <| IO.userError s!"{dbPath}: `{sql}`: row {r.compress} lacks {a} or {b}"
  let storedKey : Std.HashMap String String := (← pairs "select module, olean_hash from rn_foreign;" "module" "olean_hash").foldl
    (fun m (k, v) => m.insert k v) {}
  let storedDeps : Std.HashMap String (Array String) := (← pairs "select module, dep from rn_closure;" "module" "dep").foldl
    (fun m (k, v) => m.insert k ((m.getD k #[]).push v)) {}
  let project : Std.HashSet String := (← pairs "select name, name as n from module;" "name" "n").foldl
    (fun s (k, _) => s.insert k) (stale.foldl (·.insert ·) {})
  let mut todo := direct
  let mut seen : Std.HashSet String := {}
  let mut del := ""
  repeat
    let some m := todo.back? | break
    todo := todo.pop
    let ms := toString m
    if seen.contains ms || project.contains ms then continue
    seen := seen.insert ms
    let key ← tryCatch (RenameRows.foreignKey m) fun e =>
      throw <| IO.userError s!"{ms}: an import of the project, but its .olean is not found: {e}"
    if storedKey[ms]? == some key then
      todo := todo ++ (storedDeps.getD ms #[]).map String.toName
    else
      let (e, c, deps) ← RenameRows.readForeign m
      stage "rn_env" e
      stage "rn_closure" c
      stage "rn_foreign" #[Db.row #[ms, key]]
      let q := Db.escaped ms
      del := del ++ s!"delete from rn_env where module = '{q}';\ndelete from rn_closure where module = '{q}';\n\
        delete from rn_foreign where module = '{q}';\n"
      todo := todo ++ (← deps.mapM fun n => IO.ofExcept (RenameRows.ofNameCell n))
  return del

/-- Refresh the index at `dbPath` from this package's `Db.buildDir`.
    Returns (modules re-extracted, modules dropped, source-less artefacts skipped).

    Each stale module also gets its `syntax_node` rows: the tree is a byproduct of the elaboration
    that built the olean, so the same `(ilean_hash, olean_hash)` key keeps it in step, and the
    DELETE-and-re-insert is the same `deletePartitions` path as every other per-module row.

    `me` is the package being refreshed, as a directory relative to the repository root (`none` for
    the root itself), and `packages` every nested package of that root: the refresh owns exactly the
    stored modules whose source `packageOf` places in `me`, and stores its sources root-relative, so
    one database answers for every package of the repository. -/
public def refresh (dbPath : String) (packages : Array System.FilePath)
    (me : Option System.FilePath) (full : Bool := false) : IO (Nat × Nat × Nat) := do
  let buildDir := Db.buildDir
  let mut cmp ← compare dbPath "." packages me
  let mut stale := if full then cmp.1 else cmp.2.1
  if ← rebuildMixed stale then
    cmp ← compare dbPath "." packages me
    stale := if full then cmp.1 else cmp.2.1
  let (_, _, removed, orphaned) := cmp
  if stale.isEmpty && removed.isEmpty then
    return (0, 0, orphaned)
  -- Numbering from the largest id ever handed out: a deleted and re-inserted module needs a fresh id.
  let firstId ← (· + 1) <$> Db.queryNat dbPath "select coalesce(max(id), 0) as m from module;" "m"
  let moduleRows := stale.mapIdx fun i m =>
    Db.row #[toString (firstId + i), m.name, (me.map (· / m.source |>.toString)).getD m.source, "", ""]
  let self := (← IO.appPath).toString
  let pid ← IO.Process.getPID
  let tmpRef ← IO.mkRef (#[] : Array String)
  let mut failed : Array (String × String) := #[]
  try
    let corePath (table : String) := s!"{dbPath}.{pid}.core.{table}.rows.tmp"
    let coreTables := #["rn_env", "rn_closure", "rn_foreign", "decl_range", "use_site", "decl_info",
      "dep", "import_edge", "module"]
    -- Register the files before writing. Remove leftovers from a previous process with this PID.
    for table in coreTables do
      let path := corePath table
      Db.removeIfPresent path
      tmpRef.modify (·.push path)
    let stageCore (table : String) (records : Array String) := Db.appendCsvTmp (corePath table) records
    let mut direct : Std.HashSet String := ∅
    for m in stale do
      let irows ← IleanRows.ofIlean (System.FilePath.mk buildDir / m.relPath)
      stageCore "use_site" irows.useSites
      let orows ← OleanRows.ofModule m.srcName buildDir
      stageCore "rn_env" orows.envs
      stageCore "decl_range" orows.declRanges
      stageCore "decl_info" orows.declInfos
      stageCore "dep" orows.deps
      stageCore "import_edge" orows.imports
      direct := orows.direct.foldl (·.insert ·) direct
    let imports ← direct.toArray.mapM fun n => IO.ofExcept (RenameRows.ofNameCell n)
    let foreignDelete ← if stale.isEmpty then pure ""
      else stageForeignRows dbPath (stale.map (·.name)) imports stageCore
    stageCore "module" moduleRows
    let stage (tag table : String) (records : Array String) : IO String := do
      if records.isEmpty then return ""
      let p := s!"{dbPath}.{pid}.{tag}.{table}.rows.tmp"
      tmpRef.modify (·.push p)
      Db.writeCsvTmp p records
      return Db.copySql table p
    let mut txSql := "begin;\n" ++
      "delete from syntax_node_in;\n" ++
      "delete from decl_stmt_in;\n" ++
      deletePartitionsSql (stale.map (·.name) ++ removed) ++ foreignDelete
    for table in coreTables do
      let path := corePath table
      if ← (System.FilePath.mk path).pathExists then
        txSql := txSql ++ Db.copySql table path
    let size := (← scanJobs) * 8
    unless stale.isEmpty do
      for i in [0:(stale.size + size - 1) / size] do
        let batch := stale.extract (i * size) ((i + 1) * size)
        let outputs ← mapFilesParallel (← scanJobs) (batch.map (·.source)) fun path => do
          tryCatch (IO.Process.output { cmd := self, args := #["syntax-rows", path], env := (← Elaborate.childEnv) }) fun e =>
            throw <| IO.userError s!"{path}: cannot spawn the `syntax-rows` child: {e}"
        let mut groups : Array (Array String) := Array.replicate Db.childGroupCount #[]
        for (m, output) in batch.zip outputs do
          unless output.stderr.isEmpty do IO.eprint output.stderr
          let parsed ← if output.exitCode == 0 then pure (Db.childGroups output.stdout)
            else Except.error <$> childCause output
          match parsed with
          | .ok gs => groups := (groups.zip gs).map fun (a, b) => a ++ b
          | .error cause => failed := failed.push (m.name, cause)
        let s0 ← stage s!"b{i}" "syntax_node_in" groups[0]!
        let s1 ← stage s!"b{i}" "decl_stmt_in" groups[1]!
        let s2 ← stage s!"b{i}" "src_ref" groups[2]!
        let s3 ← stage s!"b{i}" "open_ns" groups[3]!
        let s4 ← stage s!"b{i}" "use_attr" groups[4]!
        unless s0.isEmpty do txSql := txSql ++ s0 ++ internStagedNodesSql
        unless s1.isEmpty do txSql := txSql ++ s1 ++ attachStatementsSql
        let s5 ← stage s!"b{i}" "rn_scope" groups[5]!
        let s6 ← stage s!"b{i}" "rn_site" groups[6]!
        txSql := txSql ++ s2 ++ s3 ++ s4 ++ s5 ++ s6
    let failedNames := failed.foldl (fun (s : Std.HashSet String) (n, _) => s.insert n) ∅
    txSql := txSql ++ recordHashesSql (stale.filter (!failedNames.contains ·.name)) ++ "commit;\n"
    -- One transaction per refresh: concurrent Quack readers see the previous index until commit.
    Db.exec dbPath txSql
    Db.checkpoint dbPath
  finally
    for f in ← tmpRef.get do Db.removeIfPresent f
  unless failed.isEmpty do
    throw <| IO.userError <| String.intercalate "\n" <|
      (failed.map fun (n, cause) => s!"{n}: {cause}").toList ++
      [s!"{failed.size} of {stale.size} module(s) failed extraction; their hashes are not recorded, \
        so the next `lean-refactor index` retries them"]
  return (stale.size, removed.size, orphaned)

/-- Refresh the modules of one package (`me`, `none` for the root) into `dbPath` and print a
    one-line summary naming the package. -/
private def refreshPackage (dbPath : String) (packages : Array System.FilePath)
    (me : Option System.FilePath) (full : Bool := false) : IO Unit := do
  let t0 ← IO.monoMsNow
  let (reExtracted, dropped, orphaned) ← refresh dbPath packages me full
  let elapsed := (← IO.monoMsNow) - t0
  let sql := "select source from module;"
  let .arr rows ← Db.query dbPath sql | throw <| IO.userError s!"{dbPath}: `{sql}` did not return an array"
  let mut owned := 0
  for r in rows do
    match r.getObjValAs? String "source" with
    | .ok s => if packageOf packages s == me then owned := owned + 1
    | .error e => throw <| IO.userError s!"{dbPath}: module row {r.compress}: column source: {e}"
  IO.println s!"{(me.map toString).getD "."}: indexed {owned} module(s): {reExtracted} re-extracted, \
    {dropped} dropped, {orphaned} skipped as source-less artefacts, in {elapsed} ms"
  -- Before the next package's child writes to the same stream, so the lines keep their order.
  (← IO.getStdout).flush

/-- Package `me` (`none` for the root) of `repo`, as a directory. -/
private def dirOf (repo : Db.Repo) : Option System.FilePath → System.FilePath
  | some p => repo.root / p
  | none => repo.root

/-- Whether lake, run in package `dir`, would build none of `modules` (`lake build --no-build` exits 0):
    its `depHash` check, which also covers artefacts downloaded by `lake exe cache get`, whose
    `.trace` has no `inputs`.  Any other outcome (an edited module, an unknown target) is `false`. -/
private def lakeUpToDate (dir : System.FilePath) (modules : Array String) : IO Bool := do
  let out ← IO.Process.output { cmd := "lake", args := #["build", "--no-build"] ++ modules, cwd := some dir }
  -- lake's own reason (an edited module, an unknown target, a toolchain mismatch) goes out beside the report
  unless out.exitCode == 0 do IO.eprint out.stderr; IO.eprint out.stdout
  return out.exitCode == 0

private def unbuiltMessage (dir : System.FilePath) (label : String) (scanned : Array Module)
    (built : System.FilePath → String → String → IO Bool) : IO (Option String) := do
  let mut old ← scanned.filterM fun m => return !(← built dir m.name m.source)
  -- A trace the cache restored holds no source hash to compare, so the modules the trace check
  -- fails are put to lake itself, which owns the truth (`depHash`): all up to date, none is old.
  if !old.isEmpty && (← lakeUpToDate dir (old.map (·.name))) then old := #[]
  if old.isEmpty then return none
  let names := " ".intercalate (old.map (·.name)).toList
  let artefacts := " ".intercalate (old.map fun m => s!"{dir / Db.buildDir / (m.name.replace "." "/")}.*").toList
  return some s!"{label}: {old.size} module(s) edited since their last build: {names}\n  \
    build them with `lake -d {dir} build {names}`\n  \
    or, for a module no target builds, drop its rows by deleting its artefacts: `rm {artefacts}`"

private def reportUnbuilt (unbuilt : Array String) (strict : Bool) (log : String → IO Unit) : IO Unit := do
  unless unbuilt.isEmpty do
    let report := "\n".intercalate unbuilt.toList ++ "\nthe index holds these modules' rows from their \
      last build"
    if strict then throw <| IO.userError s!"{report}, so it answers for none of them until they are built"
    log s!"{report}; each file this command touches is checked against its build, and an edited one is \
      elaborated rather than read from the index"

private def refreshOne (dbPath : String) (repo : Db.Repo) (self : String) (lakeArgs : Array String)
    (packages : Array System.FilePath) (me : Option System.FilePath) (log : String → IO Unit)
    (full : Bool := false) : IO Unit := do
  let dir := dirOf repo me
  let label := (me.map toString).getD "."
  if me == repo.pkg then
    let (n, d, _) ← refresh dbPath packages me full
    log s!"{label}: index refreshed: {n} module(s) re-extracted, {d} dropped"
  else
    let args := lakeArgs ++ #["env", self, "index-package"] ++
      (if full then #["--full"] else #[]) ++ #[dbPath, label] ++ packages.map toString
    let out ← IO.Process.output { cmd := "lake", args, cwd := some dir }
    unless out.stdout.isEmpty do log out.stdout.trimAsciiEnd.toString
    unless out.stderr.isEmpty do IO.eprint out.stderr
    if out.exitCode != 0 then
      throw <| IO.userError s!"{label}: `lake {" ".intercalate (lakeArgs ++ #["env"]).toList} \
        lean-refactor index-package` exited {out.exitCode}; its stderr is above.  A dependency path \
        its lakefile reads from a configuration option is passed as `lean-refactor index -K key=value`"

private def scanDirty (dbPath : String) (repo : Db.Repo) (packages : Array System.FilePath)
    (allPkgs : Array (Option System.FilePath))
    (built : System.FilePath → String → String → IO Bool) :
    IO (Array (Option System.FilePath × Array String × Array String) × Array String) := do
  let mut dirty := #[]
  let mut unbuilt := #[]
  for me in allPkgs do
    let dir := dirOf repo me
    let label := (me.map toString).getD "."
    unless ← (dir / Db.buildDir).isDir do
      let stored ← storedModules dbPath fun source => packageOf packages source == me
      unless stored.isEmpty do
        unbuilt := unbuilt.push s!"{label}: not built ({dir / Db.buildDir} missing), so none of its \
          {stored.size} indexed module(s) can be checked; build it with `lake -d {dir} build`"
      continue
    let (scanned, stale, removed, _) ← compare dbPath dir packages me
    if let some msg ← unbuiltMessage dir label scanned built then unbuilt := unbuilt.push msg
    if !stale.isEmpty || !removed.isEmpty then dirty := dirty.push (me, stale.map (·.name), removed)
  return (dirty, unbuilt)

/-- Bring the repository's database up to date in place via the Quack server; skips locking when an
    incremental check finds no changed or missing rows so concurrent readers never block on `index`. -/
public def freshen (repo : Db.Repo) (lakeArgs : Array String) (strict : Bool)
    (built : System.FilePath → String → String → IO Bool) (log : String → IO Unit)
    (full : Bool := false) : IO (Nat × Nat) := do
  let dbPath := repo.db
  let packages ← nestedPackages repo.root
  warnStaleIndexes repo packages
  let allPkgs : Array (Option System.FilePath) := #[none] ++ packages.map some
  let self := (← IO.appPath).toString
  if !full && (← Db.schemaCurrent dbPath) then
    let (dirty, unbuilt) ← scanDirty dbPath repo packages allPkgs built
    if dirty.isEmpty then
      reportUnbuilt unbuilt strict log
      return (0, 0)
  Db.withIndexLock repo do
    let current ← Db.schemaCurrent dbPath
    if !current then
      _ ← Db.ensureSchema dbPath
      let mut unbuilt := #[]
      let mut reExtracted := 0
      let mut dropped := 0
      for me in allPkgs do
        let dir := dirOf repo me
        let label := (me.map toString).getD "."
        unless ← (dir / Db.buildDir).isDir do continue
        let (scanned, stale, removed, _) ← compare dbPath dir packages me
        if let some msg ← unbuiltMessage dir label scanned built then unbuilt := unbuilt.push msg
        if stale.isEmpty && removed.isEmpty then continue
        refreshOne dbPath repo self lakeArgs packages me log (full := false)
        reExtracted := reExtracted + stale.size
        dropped := dropped + removed.size
      reportUnbuilt unbuilt strict log
      return (reExtracted, dropped)
    else if full then
      _ ← Db.ensureSchema dbPath
      let mut unbuilt := #[]
      let mut reExtracted := 0
      let mut dropped := 0
      let mut reExtractedNames : Std.HashSet String := {}
      for me in allPkgs do
        let dir := dirOf repo me
        let label := (me.map toString).getD "."
        unless ← (dir / Db.buildDir).isDir do continue
        let (scanned, _, removed, _) ← compare dbPath dir packages me
        if let some msg ← unbuiltMessage dir label scanned built then unbuilt := unbuilt.push msg
        for m in scanned do reExtractedNames := reExtractedNames.insert m.name
        if scanned.isEmpty && removed.isEmpty then continue
        refreshOne dbPath repo self lakeArgs packages me log (full := true)
        reExtracted := reExtracted + scanned.size
        dropped := dropped + removed.size
      let allStored ← storedModules dbPath (fun _ => true)
      let leftovers := allStored.fold (fun acc name _ =>
        if reExtractedNames.contains name then acc else acc.push name) #[]
      unless leftovers.isEmpty do
        Db.exec dbPath ("begin;\n" ++ deletePartitionsSql leftovers ++ "commit;\n")
        Db.checkpoint dbPath
        dropped := dropped + leftovers.size
        log s!"full index: dropped {leftovers.size} module(s) not re-extracted in this run"
      reportUnbuilt unbuilt strict log
      return (reExtracted, dropped)
    else
      let (dirty, unbuilt) ← scanDirty dbPath repo packages allPkgs built
      if dirty.isEmpty then
        reportUnbuilt unbuilt strict log
        return (0, 0)
      _ ← Db.ensureSchema dbPath
      let mut reExtracted := 0
      let mut dropped := 0
      for (me, s, r) in dirty do
        refreshOne dbPath repo self lakeArgs packages me log (full := false)
        reExtracted := reExtracted + s.size
        dropped := dropped + r.size
      reportUnbuilt unbuilt strict log
      return (reExtracted, dropped)

/-- `lean-refactor stale`: what `freshen` would re-extract or drop, printed and not done — a summary line, then
    `stale M` / `removed M` per module and each package's edited-but-unbuilt report.  Prints nothing when the index
    is current.  It takes no lock and imports nothing, so a query can name what its rows miss in seconds where a
    refresh before every query costs a full extract (189.5 s on rel) after a schema change. -/
public def staleReport (built : System.FilePath → String → String → IO Bool) : IO UInt32 := do
  unless ← System.FilePath.isDir Db.buildDir do
    IO.eprintln s!"{Db.buildDir} does not exist; run `lake build` first"
    return 1
  let repo ← Db.locate
  let fix := s!"`lean-refactor -C {repo.root} index` refreshes it"
  unless ← Db.schemaCurrent repo.db do
    IO.println s!"index {repo.db} holds no rows of schema {Db.schemaVersion} (missing or older): every module is stale; {fix}"
    return 0
  let packages ← nestedPackages repo.root
  let (dirty, unbuilt) ← scanDirty repo.db repo packages (#[none] ++ packages.map some) built
  let stale := dirty.flatMap (·.2.1)
  let removed := dirty.flatMap (·.2.2)
  unless stale.isEmpty && removed.isEmpty do
    IO.println s!"index {repo.db}: {stale.size} module(s) stale, {removed.size} removed since it was refreshed; {fix}"
  for m in stale do IO.println s!"stale {m}"
  for m in removed do IO.println s!"removed {m}"
  for u in unbuilt do IO.println u
  return 0

/-- `lean-refactor index [--full] [-K key=value]…`: `freshen` the repository's one database and print
    one line per refreshed package and a summary.  Returns the process exit code: nonzero when a
    module is edited but not built, or a package's refresh failed.  `lakeArgs` (`-K key=value`) go to
    each nested package's `lake`.  `--full` discards the database first, and runs only from the root,
    since the database holds every package's rows. -/
public def run (full : Bool) (lakeArgs : Array String)
    (built : System.FilePath → String → String → IO Bool) : IO UInt32 := do
  unless ← System.FilePath.isDir Db.buildDir do
    IO.eprintln s!"{Db.buildDir} does not exist; run `lake build` first"
    return 1
  let repo ← Db.locate
  if let some me := repo.pkg then
    if full then
      IO.eprintln s!"`index --full` discards the repository's one database, {repo.db}, with every \
        package's rows; run it from the root {repo.root}, not from the nested package `{me}`"
      return 1
  match ← (Db.withIndexLock repo do
    let t0 ← IO.monoMsNow
    let (n, d) ← freshen repo lakeArgs true built IO.println full
    IO.println s!"index up to date: {n} module(s) re-extracted, {d} dropped, in {(← IO.monoMsNow) - t0} ms"
  ).toBaseIO with
  | .error e => IO.eprintln (toString e); return 1
  | .ok () => return 0

/-- `lean-refactor index-package DB PKG PACKAGES…`, the child half of `freshen`: run in the package
    `PKG` (`.` for the root) under its `lake env`, refresh its modules into the root's database `DB`.
    The parent holds the index lock. -/
public def runPackage (dbPath : String) (me : Option System.FilePath) (packages : Array System.FilePath)
    (full : Bool := false) : IO UInt32 := do
  unless ← System.FilePath.isDir Db.buildDir do
    IO.eprintln s!"{(me.map toString).getD "."}/{Db.buildDir} does not exist; run `lake build` there first"
    return 1
  refreshPackage dbPath packages me full
  return 0

end LeanRefactor.Index
