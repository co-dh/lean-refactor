module

import Lean
public import LeanRefactor.Db
import LeanRefactor.Elaborate
import LeanRefactor.Fork
import LeanRefactor.IleanRows
import LeanRefactor.OleanRows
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

/-- Delete every partition row owned by `modules`, in one transaction. Single quotes in a module
    name are escaped by doubling, as SQL string literals require. -/
private def deletePartitions (dbPath : String) (modules : Array String) : IO Unit := do
  unless modules.isEmpty do
    let mut sql := "begin;\n"
    for m in modules do
      let m := m.replace "'" "''"
      sql := sql ++ s!"delete from decl_range where module = '{m}';\n" ++
        s!"delete from decl_info where module = '{m}';\n" ++
        s!"delete from use_site where use_module = '{m}';\n" ++
        s!"delete from dep where module = '{m}';\n" ++
        s!"delete from import_edge where src = '{m}';\n" ++
        s!"delete from src_ref where module = '{m}';\n" ++
        s!"delete from open_ns where module = '{m}';\n" ++
        s!"delete from use_attr where module = '{m}';\n" ++
        -- Before the `module` row it points at, or the id is gone and the nodes are orphans.
        s!"delete from syntax_node where module in (select id from module where name = '{m}');\n" ++
        s!"delete from module where name = '{m}';\n"
    Db.exec dbPath (sql ++ "commit;")

/-- Move one refresh's staged syntax rows into `syntax_node`, interning the module name and the node
    kind on the way.  Both are joins, not lookups the caller could have done: a `syntax-rows` child
    prints one module in one process and knows nothing about the ids this database has handed out. -/
private def internStagedNodes (dbPath : String) : IO Unit :=
  Db.exec dbPath "begin;
insert into syntax_kind (id, name)
  select (select coalesce(max(id), 0) from syntax_kind) + row_number() over (order by kind), kind
  from (select distinct kind from syntax_node_in where kind not in (select name from syntax_kind));
insert into syntax_node (module, id, parent, kind, b0, b1, hash, nodes)
  select m.id, i.id, i.parent, k.id, i.b0, i.b1, i.hash, i.nodes
  from syntax_node_in i
  join module m on m.name = i.module
  join syntax_kind k on k.name = i.kind;
delete from syntax_node_in;
commit;"

/-- Move one refresh's staged statements onto `decl_info`.  Also a join, and for the same reason:
    the child read the source, so it knows a position, never the `_private.`-mangled name the row
    is keyed by — `decl_range`, keyed by both, is what turns the one into the other. -/
private def attachStatements (dbPath : String) : IO Unit :=
  Db.exec dbPath "begin;
update decl_info set stmt = s.stmt
  from decl_stmt_in s
  join decl_range r on r.module = s.module and r.sl1 = s.sl1 and r.sc1 = s.sc1
  where decl_info.name = r.name and decl_info.module = r.module and s.stmt != '';
update decl_range set l1 = s.l1, c1 = s.c1, l2 = s.l2, c2 = s.c2
  from decl_stmt_in s
  where decl_range.module = s.module and decl_range.sl1 = s.sl1 and decl_range.sc1 = s.sc1;
delete from decl_stmt_in;
commit;"

/-- Write the hash pair of each of `modules`, in one transaction: the last write of a refresh, so a
    module counts as up to date only once every row of it is in. -/
private def recordHashes (dbPath : String) (modules : Array Module) : IO Unit := do
  unless modules.isEmpty do
    Db.exec dbPath <| modules.foldl (init := "begin;\n") (fun sql m =>
      sql ++ s!"update module set ilean_hash = '{Db.escaped m.ileanHash}', olean_hash = \
        '{Db.escaped m.oleanHash}' where name = '{Db.escaped m.name}';\n") ++ "commit;"

/-- The runtime's fixed line when an allocation fails (`lean_internal_panic_out_of_memory`).  The
    exit code is a plain 1, so this line is the only thing that tells an OOM from any other failure. -/
private def oomPanic : String := "INTERNAL PANIC: out of memory"

/-- Why a `syntax-rows` child that exited nonzero produced no rows, naming the memory cap when the
    runtime ran out of memory under it.  `scripts/cap` exports `CAP_MEM_MB`, the limit it set. -/
private def childCause (o : IO.Process.Output) : IO String := do
  let code := if o.exitCode > 128 then s!"was killed by signal {o.exitCode - 128}" else s!"exited {o.exitCode}"
  unless (o.stderr.splitOn "\n").any (·.trimAscii.toString == oomPanic) do
    return s!"the `syntax-rows` child {code}; its stderr is above"
  match ← IO.getEnv "CAP_MEM_MB" with
  | some mb => return s!"the `syntax-rows` child ran out of memory under scripts/cap's address-space \
      limit of {mb} MB (`ulimit -v`); raise it: `CAP_MEM_MB=<more than {mb}> lean-refactor index`"
  | none => return s!"the `syntax-rows` child ran out of memory with no scripts/cap limit in effect \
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
    (me : Option System.FilePath) : IO (Nat × Nat × Nat) := do
  let buildDir := Db.buildDir
  _ ← Db.ensureSchema dbPath
  let mut cmp ← compare dbPath "." packages me
  if ← rebuildMixed cmp.2.1 then cmp ← compare dbPath "." packages me
  let (_, stale, removed, orphaned) := cmp
  deletePartitions dbPath (stale.map (·.name) ++ removed)
  let mut useSites := #[]
  for m in stale do
    let rows ← IleanRows.ofIlean (System.FilePath.mk buildDir / System.FilePath.mk m.relPath)
    useSites := useSites ++ rows.useSites
  -- ONE import for the whole stale set: the memory rule of this project is one environment per
  -- refresh, never one per module.
  -- One import for the whole batch means one unimportable module takes the batch with it, so say
  -- which repository state caused it rather than letting Lean's bare search-path error surface.
  let oleanRows ← if stale.isEmpty then pure { declInfos := #[], declRanges := #[], deps := #[], imports := #[] } else
    try OleanRows.ofModules (stale.map (·.srcName))
    catch e => throw <| IO.userError s!"cannot import the modules to index: {e}\n\
      the build directory holds an artefact whose imports no longer resolve; \
      rebuild with `lake build`, or delete the stale artefacts under {buildDir}"
  -- Each module's syntax tree is one full elaboration, so one process must not hold the
  -- environments of many files — measured at 18.3 GB on this repository — and every tree is built
  -- in a CHILD process that prints the flattened rows and exits.  The child is THIS binary, not
  -- `lake exe`: the parent is by construction the up-to-date build.  A child that dies leaves its
  -- module without hashes, so the next refresh retries it, and the refresh throws naming it.
  let self := (← IO.appPath).toString
  Db.importRows dbPath "decl_range" oleanRows.declRanges
  Db.importRows dbPath "use_site" useSites
  Db.importRows dbPath "decl_info" oleanRows.declInfos
  Db.importRows dbPath "dep" oleanRows.deps
  Db.importRows dbPath "import_edge" oleanRows.imports
  -- The `module` rows go in BEFORE the syntax nodes that intern their names against them, but with
  -- EMPTY hashes: the hashes are what marks a module up to date, so `recordHashes` writes them last,
  -- and a write that fails anywhere before it leaves every module stale.
  -- Numbering from the largest id ever handed out, not from the row count: a module deleted and
  -- re-inserted must get a fresh id, or the untouched modules' syntax nodes point at the wrong one.
  let firstId ← (· + 1) <$> Db.queryNat dbPath "select coalesce(max(id), 0) as m from module;" "m"
  Db.importRows dbPath "module" (stale.mapIdx fun i m => Db.row #[toString (firstId + i), m.name, (me.map (· / m.source |>.toString)).getD m.source, "", ""])
  -- The children's rows are staged BATCH by batch, never all held at once: a child prints about 2 KB per
  -- source line (measured on 30 Mathlib modules), so the whole of Mathlib would be gigabytes of text in
  -- this process.  A batch is `scanJobs * 8` modules; `decl_range`/`decl_info` and the `module` rows are
  -- already in, which `internStagedNodes` and `attachStatements` join against, once per batch.
  let mut failed : Array (String × String) := #[]
  let size := (← scanJobs) * 8
  for i in [0:(stale.size + size - 1) / size] do
    let batch := stale.extract (i * size) ((i + 1) * size)
    let outputs ← mapFilesParallel (← scanJobs) (batch.map (·.source)) fun path =>
      tryCatch (IO.Process.output { cmd := self, args := #["syntax-rows", path] }) fun e =>
        throw <| IO.userError s!"{path}: cannot spawn the `syntax-rows` child: {e}"
    let mut groups : Array (Array String) := Array.replicate Db.childGroupCount #[]
    for (m, output) in batch.zip outputs do
      unless output.stderr.isEmpty do IO.eprint output.stderr
      let parsed ← if output.exitCode == 0 then pure (Db.childGroups output.stdout)
        else Except.error <$> childCause output
      match parsed with
      | .ok gs => groups := (groups.zip gs).map fun (a, b) => a ++ b
      | .error cause => failed := failed.push (m.name, cause)
    Db.importRows dbPath "syntax_node_in" groups[0]!
    Db.importRows dbPath "decl_stmt_in" groups[1]!
    Db.importRows dbPath "src_ref" groups[2]!
    Db.importRows dbPath "open_ns" groups[3]!
    Db.importRows dbPath "use_attr" groups[4]!
    internStagedNodes dbPath
    attachStatements dbPath
  let failedNames := failed.foldl (fun (s : Std.HashSet String) (n, _) => s.insert n) ∅
  recordHashes dbPath (stale.filter (!failedNames.contains ·.name))
  unless failed.isEmpty do
    throw <| IO.userError <| String.intercalate "\n" <|
      (failed.map fun (n, cause) => s!"{n}: {cause}").toList ++
      [s!"{failed.size} of {stale.size} module(s) failed extraction; their hashes are not recorded, \
        so the next `lean-refactor index` retries them"]
  return (stale.size, removed.size, orphaned)

/-- Refresh the modules of one package (`me`, `none` for the root) into `dbPath` and print a
    one-line summary naming the package. -/
private def refreshPackage (dbPath : String) (packages : Array System.FilePath)
    (me : Option System.FilePath) : IO Unit := do
  let t0 ← IO.monoMsNow
  let (reExtracted, dropped, orphaned) ← refresh dbPath packages me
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

private def refreshOne (workPath : String) (repo : Db.Repo) (self : String) (lakeArgs : Array String)
    (packages : Array System.FilePath) (me : Option System.FilePath) (log : String → IO Unit) : IO Unit := do
  let dir := dirOf repo me
  let label := (me.map toString).getD "."
  if me == repo.pkg then
    let (n, d, _) ← refresh workPath packages me
    log s!"{label}: index refreshed: {n} module(s) re-extracted, {d} dropped"
  else
    let args := lakeArgs ++ #["env", self, "index-package", workPath, label] ++ packages.map toString
    let out ← IO.Process.output { cmd := "lake", args, cwd := some dir }
    unless out.stdout.isEmpty do log out.stdout.trimAsciiEnd.toString
    unless out.stderr.isEmpty do IO.eprint out.stderr
    if out.exitCode != 0 then
      throw <| IO.userError s!"{label}: `lake {" ".intercalate (lakeArgs ++ #["env"]).toList} \
        lean-refactor index-package` exited {out.exitCode}; its stderr is above.  A dependency path \
        its lakefile reads from a configuration option is passed as `lean-refactor index -K key=value`"

/-- Bring the repository's database up to date; stages `<db>.new` only when some package has
    changed or missing rows, so an unchanged index does no copy, checkpoint, or rename. -/
public def freshen (repo : Db.Repo) (lakeArgs : Array String) (strict : Bool)
    (built : System.FilePath → String → String → IO Bool) (log : String → IO Unit)
    (full : Bool := false) : IO (Nat × Nat) := do
  let dbPath := repo.db
  let workPath := dbPath ++ ".new"
  let cleanup : IO Unit := do
    Db.removeIfPresent workPath
    Db.removeIfPresent (workPath ++ ".wal")
  let publish : IO Unit := do
    try
      Db.exec workPath "checkpoint;"
      Db.removeIfPresent (dbPath ++ ".wal")
      IO.FS.rename workPath dbPath
      Db.removeIfPresent (workPath ++ ".wal")
    catch e =>
      cleanup
      throw <| IO.userError s!"publish staged index ({workPath} -> {dbPath}) failed: {e}"
  let packages ← nestedPackages repo.root
  warnStaleIndexes repo packages
  let allPkgs : Array (Option System.FilePath) := #[none] ++ packages.map some
  let self := (← IO.appPath).toString
  let mut unbuilt : Array String := #[]
  let current ← if full then pure false else Db.schemaCurrent dbPath
  let mut dirty : Array (Option System.FilePath × Nat × Nat) := #[]
  if current then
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
      if !stale.isEmpty || !removed.isEmpty then dirty := dirty.push (me, stale.size, removed.size)
    if dirty.isEmpty then
      reportUnbuilt unbuilt strict log
      return (0, 0)
  -- Phase 1: create/copy `<db>.new` and ensure schema; any failure discards `<db>.new`.
  cleanup
  if full then Db.removeIfPresent (dbPath ++ ".wal")
  if current then
    let cpOut ← IO.Process.output { cmd := "cp", args := #["--reflink=auto", dbPath, workPath] }
    unless cpOut.exitCode == 0 do
      cleanup
      throw <| IO.userError s!"stage copy (`cp --reflink=auto {dbPath} {workPath}`) failed (exit {cpOut.exitCode}): {cpOut.stderr}"
  try
    _ ← Db.ensureSchema workPath
  catch e =>
    cleanup
    throw e
  -- Phase 2: extract stale modules; on partial failure publish any progress already extracted.
  let stage : IO (Nat × Nat) := do
    let mut unbuilt := unbuilt
    let mut reExtracted := 0
    let mut dropped := 0
    if current then
      for (me, n, d) in dirty do
        refreshOne workPath repo self lakeArgs packages me log
        reExtracted := reExtracted + n
        dropped := dropped + d
    else
      for me in allPkgs do
        let dir := dirOf repo me
        let label := (me.map toString).getD "."
        unless ← (dir / Db.buildDir).isDir do continue
        let (scanned, stale, removed, _) ← compare workPath dir packages me
        if let some msg ← unbuiltMessage dir label scanned built then unbuilt := unbuilt.push msg
        if stale.isEmpty && removed.isEmpty then continue
        refreshOne workPath repo self lakeArgs packages me log
        reExtracted := reExtracted + stale.size
        dropped := dropped + removed.size
    reportUnbuilt unbuilt strict log
    return (reExtracted, dropped)
  match ← stage.toBaseIO with
  | .ok counts =>
    publish
    return counts
  | .error e =>
    let hasProgress ← if current then pure true else
      try (· > 0) <$> Db.queryNat workPath "select count(*) as n from module where ilean_hash != '';" "n"
      catch pe => cleanup; throw <| IO.userError s!"{e}\n(checking staged index {workPath} failed: {pe})"
    if hasProgress then publish else cleanup
    throw e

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
public def runPackage (dbPath : String) (me : Option System.FilePath) (packages : Array System.FilePath) :
    IO UInt32 := do
  unless ← System.FilePath.isDir Db.buildDir do
    IO.eprintln s!"{(me.map toString).getD "."}/{Db.buildDir} does not exist; run `lake build` there first"
    return 1
  refreshPackage dbPath packages me
  return 0

end LeanRefactor.Index
