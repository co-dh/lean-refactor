module

import Lean
public import Lean.Data.Json

open Lean

namespace LeanRefactor.Db

/-- Field and record separators for `syntax-rows` child streams (0x1F, 0x1E); `nullCell` marks SQL NULL in CSV staging. -/
public def fieldSep : String := "\x1f"
public def recordSep : String := "\x1e"
public def nullCell : String := "\x1c"

/-- Where `lake` puts the compiled artefacts of the repository being edited, and the index this
    tool derives from them; both relative, because every operation runs in the target's root. -/
public def buildDir : String := ".lake/build/lib/lean"
/-- Where lake keeps each module's IR and the `<M>.setup.json` it handed `lean`. -/
public def irDir : String := ".lake/build/ir"
public def indexPath : String := ".lake/build/refactor-index.duckdb"

/-- Where the current lake package sits in its repository.  `root` is the repository root (absolute),
    `pkg` this package relative to it (`none` at the root).  The repository has ONE index, at
    `root / indexPath`, whichever package a command runs in; the sources in it are root-relative. -/
public structure Repo where
  root : System.FilePath
  pkg  : Option System.FilePath

public def isPackage (dir : System.FilePath) : IO Bool := do
  return (← (dir / "lakefile.lean").pathExists) || (← (dir / "lakefile.toml").pathExists)

/-- The outermost directory holding a lakefile on the way from `dir` up to the git top level (the
    first directory with a `.git`, a file in a worktree), or up to `/` when there is none. -/
private partial def outermostPackage (dir best : System.FilePath) : IO System.FilePath := do
  let best ← if ← isPackage dir then pure dir else pure best
  if ← (dir / ".git").pathExists then return best
  match dir.parent with
  | some up => if up == dir then return best else outermostPackage up best
  | none => return best

private def foldComponents (base : System.FilePath) (tail : List String) : System.FilePath :=
  let rec go (revAcc : List String) : List String → List String
    | [] => revAcc.reverse
    | "." :: rest => go revAcc rest
    | ".." :: rest => go (revAcc.drop 1) rest
    | c :: rest => go (c :: revAcc) rest
  let baseComps := base.components
  let isRoot := baseComps.head? == some "/"
  let initRev := (if isRoot then baseComps.drop 1 else baseComps).reverse
  let finalComps := go initRev tail
  if isRoot then System.mkFilePath ("/" :: finalComps) else System.mkFilePath finalComps

private partial def resolveCanonical (abs : System.FilePath) (tail : List String) : IO System.FilePath := do
  try
    let real ← IO.FS.realPath abs
    return foldComponents real tail
  catch
    | .noFileOrDirectory .. =>
      match abs.parent, abs.fileName with
      | some up, some name =>
        if up == abs then return foldComponents abs tail
        else resolveCanonical up (name :: tail)
      | _, _ => return foldComponents abs tail
    | e => throw e

/-- Canonicalise `path` into an absolute path with symlinks in existing prefixes and `.`/`..` resolved. -/
public def canonicalDbPath (dbPath : String) : IO String := do
  let p := System.FilePath.mk dbPath
  let abs ← if p.isAbsolute then pure p else pure ((← IO.currentDir) / p)
  return (← resolveCanonical abs []).toString

/-- The `Repo` of the current directory, a lake package root. -/
public def locate : IO Repo := do
  let cwd ← IO.FS.realPath (← IO.currentDir)
  let root ← outermostPackage cwd cwd
  let rel := cwd.components.drop root.components.length
  return { root, pkg := if rel.isEmpty then none else some (System.mkFilePath rel) }

/-- The repository's one database, absolute. -/
public def Repo.db (r : Repo) : String := (r.root / indexPath).toString

/-- A root-relative `source` as a path relative to this package, component-wise: inside the package
    its prefix drops, outside it climbs out with `..`. -/
public def Repo.here (r : Repo) (source : String) : String :=
  let pkg := (r.pkg.map (·.components)).getD []
  let s := (System.FilePath.mk source).components
  if s.take pkg.length == pkg then (System.mkFilePath (s.drop pkg.length)).toString
  else (System.mkFilePath (pkg.map (fun _ => "..") ++ s)).toString

/-- A path relative to this package as the root-relative source the index stores. -/
public def Repo.fromHere (r : Repo) (path : String) : String :=
  match r.pkg with | some p => (p / path).toString | none => path

/-- `Repo.here` of the current directory, for the queries that hand sources to path-facing callers. -/
public def localizer : IO (String → String) := return (← locate).here

public structure ServerInfo where
  port  : Nat
  token : String
  pid   : UInt32

public def quackPath (dbPath : String) : String := dbPath ++ ".quack"

private initialize heldLocks : IO.Ref (Std.HashSet String) ← IO.mkRef {}
private initialize serverCache : IO.Ref (Std.HashMap String ServerInfo) ← IO.mkRef {}

private def withLockPath (lockPath : String) (act : IO α) : IO α := do
  if (← heldLocks.get).contains lockPath then
    return ← act
  if let some dir := (System.FilePath.mk lockPath).parent then
    IO.FS.createDirAll dir
  let _ ← IO.FS.Handle.mk lockPath .append
  let h ← IO.FS.Handle.mk lockPath .readWrite
  -- a blocked lock otherwise reads as a hang: `serve --stop` waited out a whole `index` run in silence (QUACK-OOM)
  unless ← h.tryLock do
    IO.eprintln s!"waiting for {lockPath}, held by {(← IO.FS.readFile lockPath).trimAscii} (an `index` run holds it to its end)"
    h.lock
  heldLocks.modify (·.insert lockPath)
  try
    h.rewind
    h.truncate
    h.putStr s!"pid {← IO.Process.getPID}\n"
    h.flush
    act
  finally
    heldLocks.modify (·.erase lockPath)
    h.unlock

/-- Run `act` holding `<db>.lock` exclusively (re-entrant in-process), recording the holder PID. -/
public def withIndexLock (r : Repo) (act : IO α) : IO α := do
  withLockPath ((← canonicalDbPath r.db) ++ ".lock") act

/-- 0x1D between the two record groups a `syntax-rows` child prints — its syntax nodes, then its
    declaration statements.  One stream and one fork: a second run would re-elaborate the file. -/
public def groupSep : String := "\x1d"

/-- The groups a `syntax-rows` child prints, in order: `syntax_node_in`, `decl_stmt_in`, `src_ref`,
    `open_ns`, `use_attr`, `rn_scope`, `rn_site`. -/
public def childGroupCount : Nat := 7

/-- The records of each group a `syntax-rows` child printed.  A child that failed prints nothing,
    and that is an error, never `childGroupCount` empty groups: those read as a module with no rows. -/
public def childGroups (stdout : String) : Except String (Array (Array String)) :=
  let records (s : String) : Array String := ((s.splitOn recordSep).filter (· != "")).toArray
  let groups := stdout.splitOn groupSep
  if groups.length == childGroupCount then .ok (groups.map records).toArray
  else .error s!"the `syntax-rows` child printed {groups.length} record group(s), not {childGroupCount}"

/-- Remove `path` if it exists.  Only a missing file is ignored; any other failure propagates. -/
public def removeIfPresent (path : String) : IO Unit :=
  try IO.FS.removeFile path catch
    | .noFileOrDirectory .. => pure ()
    | e => throw e

/-- Delete the database file and its `.wal` so a stale write-ahead log cannot be replayed into the fresh file. -/
private def removeDbFiles (dbPath : String) : IO Unit := do
  removeIfPresent dbPath
  removeIfPresent (dbPath ++ ".wal")

/-- One row: the cell values joined by `fieldSep`. -/
public def row (cells : Array String) : String :=
  String.intercalate fieldSep cells.toList

/-- Single quotes in a name are escaped by doubling, as SQL string literals require. -/
public def escaped (name : String) : String :=
  name.replace "'" "''"

/-- A hash as a cell, masked below 2^63 to fit DuckDB signed 64-bit `bigint` (`Nat` in JSON). -/
public def cell (h : UInt64) : String :=
  toString (h &&& 0x7fffffffffffffff)

/-- The schema version stored in `meta`. Bump when `schemaSql` changes, and also whenever a stored
    column changes MEANING rather than shape.
    `ensureSchema` reacts by deleting the database, and that is the point: a refresh re-extracts only
    the modules whose artefacts changed, so after a keying change the untouched modules would keep
    rows computed by the old algorithm and a grouping query would silently mix two generations. -/
public def schemaVersion : Nat := 16

/-- The complete DDL (given below verbatim). -/
public def schemaSql : String :=
"create table meta (key text primary key, value text);

-- `id` is what `syntax_node` stores instead of the name, assigned by refresh from `max(id) + 1`.
create table module (
  id         integer unique,
  name       text primary key,
  source     text,
  ilean_hash text,
  olean_hash text
);

-- Distinct node kinds, interned so `select kind, count(*)` still reads without repeating strings.
create table syntax_kind (id integer primary key, name text unique);

create table decl_range (
  name text, module text,
  l1 int, c1 int, l2 int, c2 int,
  sl1 int, sc1 int, sl2 int, sc2 int,
  primary key (name, module)
);

-- `stmt` is the signature as the source spells it. `stmt_key` and `skel` are 63-bit hashes (bigint).
-- `skel_size` is the skeleton's distinct-node count; `conc_head` is the conclusion head constant.
create table decl_info (
  name text, user_name text, module text,
  kind text,
  internal int,
  stmt text,
  stmt_key bigint,
  skel bigint,
  skel_size int,
  conc_head text,
  primary key (name, module)
);

create table use_site (
  name        text,
  decl_module text,
  use_module  text,
  l1 int, c1 int, l2 int, c2 int,
  parent      text,
  is_definition int
);

-- `src` names `dst` in `in_type` (statement) and/or `in_value` (body).
create table dep (src text, dst text, module text, in_type int, in_value int);

-- `src` imports `dst` DIRECTLY, from the header the module was compiled with.
create table import_edge (src text, dst text, primary key (src, dst));

-- Flattened preorder syntax tree per module; columnar storage clusters by module insertion order
-- without a primary-key ART index over millions of rows.
create table syntax_node (
  module int, id int, parent int, kind int, b0 int, b1 int, hash bigint, nodes int
);

-- Staging tables for `syntax-rows` children before `index` interns names/kinds and joins ranges.
create table syntax_node_in (
  module text, id int, parent int, kind text, b0 int, b1 int, hash bigint, nodes int
);

create table decl_stmt_in (module text, sl1 int, sc1 int, l1 int, c1 int, l2 int, c2 int, stmt text);

-- Attribute registrations (`@[csimp]`, `@[implemented_by]`) with no source position in `use_site`.
create table use_attr (module text, name text, user text, attr text);

create table src_ref (module text, name text, dst text);

create table open_ns (module text, ns text, dst text);

-- What `rename` reads instead of elaborating (`RenameRows`).  Byte offsets, as `syntax_node`.
-- A scope per command context: namespace, `open`s and options, names as JSON component arrays.
create table rn_scope (module text, id int, parent int, b0 int, b1 int, ns text, opens text, options text);

-- A site per identifier (`what` = ident), local use (fvar) or match pattern (pattern): see `siteRows`.
create table rn_site (
  module text, b0 int, b1 int, what text, name text, recorded int,
  resolved text, locals text, own text, shadowed int
);

-- Per module, project or not: `what` = const | alias | ns | token.  `last` is the last name component.
create table rn_env (module text, what text, name text, last text, info text, prot int, scope text);

-- A module outside the project (`rn_foreign`, with the key its rows were read under) and its direct imports.
create table rn_foreign (module text primary key, olean_hash text);
create table rn_closure (module text, dep text);

-- Point lookups by constant name (`uses`, `rename`, `inspect`, `silentDependents`).
create index i_use_name on use_site(name);
create index i_dep_dst  on dep(dst);
"

private def duckdbBin : IO String :=
  return (← IO.getEnv "LEAN_REFACTOR_DUCKDB").getD "duckdb"

/-- Quack talks to localhost only; httpfs reads these and fails on a proxy URL with userinfo
    (the Claude Code sandbox sets one), so every duckdb child runs without them. -/
private def noProxy : Array (String × Option String) :=
  #["http_proxy", "https_proxy", "all_proxy", "HTTP_PROXY", "HTTPS_PROXY", "ALL_PROXY"].map (·, none)

private def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private inductive DuckErrKind | transient | connOrAuth | openDb | metaUnreadable | locked | oom
  deriving BEq

private structure DuckError where
  exceptionType    : String
  exceptionMessage : String
  errorSubtype     : Option String := none

private def parseDuckError (stderr : String) : Option DuckError :=
  (stderr.splitOn "\n").findSome? fun line =>
    let s := line.trimAscii.toString
    if !s.startsWith "{" then none
    else match Json.parse s with
      | .ok j =>
        match j.getObjValAs? String "exception_type", j.getObjValAs? String "exception_message" with
        | .ok t, .ok m =>
          some { exceptionType := t, exceptionMessage := m,
                 errorSubtype := (j.getObjValAs? String "error_subtype").toOption }
        | _, _ => none
      | .error _ => none

private def formatDuckStderr (stderr : String) : String :=
  match parseDuckError stderr with
  | some e =>
    let sub := e.errorSubtype.map (s!" [{·}]") |>.getD ""
    s!"{e.exceptionType} Error{sub}: {e.exceptionMessage}"
  | none =>
    let lines := (stderr.splitOn "\n").filter fun l =>
      !l.trimAscii.toString.startsWith "duckdb agent mode on (-agent)"
    (String.intercalate "\n" lines).trimAscii.toString

/-- `exception_message` substrings matched only where `exception_type`/`error_subtype` alone cannot
    distinguish the cause (observed on DuckDB v2.0.1 (Cyanoptera) 8d78114e90). -/
private def duckMsgPatterns : List (DuckErrKind × String) := [
  (.transient,  "Resource temporarily unavailable"),
  (.transient,  "Server returned nothing"),
  (.connOrAuth, "Could not connect to server"),
  (.connOrAuth, "Connection refused"),
  (.connOrAuth, "Authentication failed"),
  (.connOrAuth, "Invalid token"),
  (.connOrAuth, "Unauthorized"),
  (.openDb,     "not a valid DuckDB database file"),
  (.openDb,     "Could not read enough bytes from file"),
  (.openDb,     "Trying to read a database file with storage version number"),
  (.openDb,     "Invalid storage version"),
  (.openDb,     "sqlite_scanner"),
  (.locked,     "Could not set lock on file")
]

private def msgMatches (kind : DuckErrKind) (msg : String) : Bool :=
  duckMsgPatterns.any fun (k, sub) => k == kind && hasSubstr msg sub

private def classifyDuckError (kind : DuckErrKind) (e : DuckError) : Bool :=
  match kind with
  | .openDb =>
    e.exceptionType == "Data Corruption" ||
    ((e.exceptionType == "IO" || e.exceptionType == "Serialization" || e.exceptionType == "Invalid") &&
      msgMatches .openDb e.exceptionMessage)
  | .metaUnreadable =>
    e.exceptionType == "Data Corruption" ||
    e.exceptionType == "Binder" ||
    e.exceptionType == "Catalog" ||
    e.exceptionType == "Conversion" ||
    (e.exceptionType == "IO" && msgMatches .openDb e.exceptionMessage)
  | .connOrAuth =>
    (e.exceptionType == "IO" || e.exceptionType == "Invalid Input" || e.exceptionType == "HTTP") &&
      msgMatches .connOrAuth e.exceptionMessage
  | .locked => e.exceptionType == "IO" && msgMatches .locked e.exceptionMessage
  | .oom => e.exceptionType == "Out of Memory"
  | .transient =>
    (e.exceptionType == "TransactionContext" || e.exceptionType == "Invalid" ||
     e.exceptionType == "IO" || e.exceptionType == "HTTP") &&
      msgMatches .transient e.exceptionMessage

private def oneLine (s : String) : String :=
  String.intercalate " " ((s.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty))

/-- Atomically write `content` to `path` with mode 0600 so tokens stay private to the owner. -/
private def writeSecretFile (path content : String) : IO Unit := do
  let tmp := s!"{path}.{← IO.Process.getPID}.tmp"
  IO.FS.writeFile tmp ""
  try
    IO.setAccessRights tmp { user := { read := true, write := true } }
    IO.FS.writeFile tmp content
    IO.FS.rename tmp path
  catch e =>
    removeIfPresent tmp
    throw e

private def randomToken : IO String := do
  let h ← IO.FS.Handle.mk "/dev/urandom" .read
  let bytes ← h.read 24
  let nibble (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)
  let mut out := ""
  for b in bytes do
    let v := b.toNat
    out := out.push (nibble (v / 16)) |>.push (nibble (v % 16))
  return out

private def isPidAlive (pid : UInt32) : IO Bool := do
  let stat ← try IO.FS.readFile s!"/proc/{pid}/stat"
    catch | .noFileOrDirectory .. => return false | e => throw e
  -- State char immediately follows the last `)` in `/proc/<pid>/stat`; reject zombies (`Z`/`X`).
  let some tail := (stat.splitOn ")").getLast? | return false
  let state := tail.trimAsciiStart
  return !state.isEmpty && !state.startsWith "Z" && !state.startsWith "X"

private def splitNulArgs (bytes : ByteArray) : List String :=
  let rec go (i start : Nat) (acc : List String) : List String :=
    if h : i < bytes.size then
      if bytes[i] == 0 then
        let acc := match String.fromUTF8? (bytes.extract start i) with
          | some s => if s.isEmpty then acc else s :: acc
          | none => acc
        go (i + 1) (i + 1) acc
      else
        go (i + 1) start acc
    else
      let acc := if start < bytes.size then
        match String.fromUTF8? (bytes.extract start bytes.size) with
        | some s => if s.isEmpty then acc else s :: acc
        | none => acc
      else acc
      acc.reverse
  go 0 0 []

private def pidMatchesDb (pid : UInt32) (canonDb : String) : IO Bool := do
  let bytes ← try IO.FS.readBinFile s!"/proc/{pid}/cmdline"
    catch | .noFileOrDirectory .. => return false | e => throw e
  let procCwd? ← try some <$> IO.FS.realPath s!"/proc/{pid}/cwd"
    catch | .noFileOrDirectory .. | .permissionDenied .. => pure none | e => throw e
  for arg in splitNulArgs bytes do
    if arg.startsWith "-" then continue
    if arg == canonDb then return true
    let p := System.FilePath.mk arg
    let abs? := if p.isAbsolute then some p else procCwd?.map (· / p)
    if let some abs := abs? then
      if (← resolveCanonical abs []).toString == canonDb then
        return true
  return false

private def sendSignal (sig : String) (pid : UInt32) : IO Unit := do
  let out ← IO.Process.output { cmd := "kill", args := #[sig, toString pid] }
  if out.exitCode != 0 then
    -- ESRCH means the process already exited; any other failure (e.g. EPERM) propagates.
    if hasSubstr out.stderr "No such process" || !(← isPidAlive pid) then
      return
    throw <| IO.userError s!"kill {sig} {pid} failed (exit {out.exitCode}): {out.stderr}"

private def killPid (pid : UInt32) : IO Unit := do
  sendSignal "-TERM" pid
  for _ in [0:30] do
    unless ← isPidAlive pid do return
    IO.sleep 100
  sendSignal "-KILL" pid
  for _ in [0:10] do
    unless ← isPidAlive pid do return
    IO.sleep 100
  if ← isPidAlive pid then
    throw <| IO.userError s!"server pid {pid} still alive after SIGKILL"

private def readServerInfo? (dbPath : String) : IO (Option ServerInfo) := do
  let path := quackPath dbPath
  let raw ← try IO.FS.readFile path
    catch | .noFileOrDirectory .. => return none | e => throw e
  let trimmed := raw.trimAscii.toString
  let bad := IO.userError s!"malformed Quack server file {path}: {repr trimmed}"
  match trimmed.splitOn "\n" with
  | [head, served] =>
    -- a `.quack` copied with `.lake` (a worktree seed) names the original's server: not this db's
    if served != dbPath then return none
    match (head.splitOn " ").filter (!·.isEmpty) with
    | [pStr, tok, pidStr] =>
      match pStr.toNat?, pidStr.toNat? with
      | some port, some pid => return some { port, token := tok, pid := UInt32.ofNat pid }
      | _, _ => throw bad
    | _ => throw bad
  | _ => throw bad

/-- Quack has no unix-socket transport (its URI is `host:port`, HTTP only) and ignores `http_proxy`, while a
    Claude Code sandbox command has a private network namespace whose only exit is the sandbox's HTTP proxy.
    So the one thing that reaches a server outside it is a CONNECT through that proxy: `socat` listens on a
    loopback port of this namespace and tunnels each connection to `localhost:<server port>` via the proxy. -/
private structure ProxyUrl where
  host : String
  port : Nat
  auth : Option String

/-- `http://[user:pass@]host:port` -/
private def parseProxyUrl (url : String) : Except String ProxyUrl := do
  let some rest := url.dropPrefix? "http://" | throw s!"proxy URL is not http://[user:pass@]host:port: {url}"
  let (auth, hp) := match rest.toString.splitOn "@" with
    | [hp] => (none, hp)
    | parts => (some ("@".intercalate parts.dropLast), parts.getLast!)
  match hp.trimAsciiEnd.toString.splitOn ":" with
  | [host, p] =>
    let some port := p.toNat? | throw s!"proxy URL has no numeric port: {url}"
    return { host, port, auth }
  | _ => throw s!"proxy URL is not http://[user:pass@]host:port: {url}"

/-- Does anything answer an HTTP request on `host:port` of this namespace? (A Quack server answers any; it binds `localhost`, which may be ::1 only.) -/
private def answers (host : String) (port : Nat) : IO Bool := do
  let o ← IO.Process.output { cmd := "bash", args := #["-c",
    "exec 3<>/dev/tcp/$1/$2 && printf 'GET / HTTP/1.0\\r\\n\\r\\n' >&3 && IFS= read -r -t 3 l <&3 && [ -n \"$l\" ]",
    "probe", host, toString port] }
  return o.exitCode == 0

public def stopRelay (r : IO.Process.Child ⟨.piped, .null, .piped⟩) : IO Unit := do
  let (stdin, r) ← r.takeStdin
  stdin.flush  -- its last use: the handle is freed here, which closes the pipe, before `wait`
  _ ← r.wait

/-- The status line the proxy answers to `CONNECT localhost:<port>`.  Measured on the Claude Code sandbox proxy:
    `200` for a listening port, `502 Bad Gateway` for a port nobody listens on, `403` + `X-Proxy-Error:
    blocked-by-allowlist` for a host outside allowedDomains. -/
private def connectStatus (proxy : ProxyUrl) (port : Nat) : IO String := do
  let o ← IO.Process.output { cmd := "bash", args := #["-c",
    "exec 3<>/dev/tcp/$1/$2 || exit 2\n\
     a=; [ -z \"$LR_PROXY_AUTH\" ] || a=\"Proxy-Authorization: Basic $(printf %s \"$LR_PROXY_AUTH\" | base64 -w0)\r\n\"\n\
     printf 'CONNECT localhost:%s HTTP/1.1\\r\\nHost: localhost:%s\\r\\n%s\\r\\n' \"$3\" \"$3\" \"$a\" >&3\n\
     IFS= read -r -t 5 l <&3 || exit 3\n\
     printf '%s\\n' \"${l%$'\\r'}\"",
    "connect", proxy.host, toString proxy.port, toString port], env := #[("LR_PROXY_AUTH", proxy.auth.getD "")] }
  unless o.exitCode == 0 do
    throw <| IO.userError s!"CONNECT localhost:{port} via the proxy {proxy.host}:{proxy.port} got no status line (exit {o.exitCode}): {o.stderr.trimAscii}"
  return o.stdout.trimAscii.toString

/-- The port a client of the Quack server on `port` connects to, and the relay child that provides it:
    `port` itself when the server answers directly (no sandbox); else a loopback port tunnelled through the
    proxy of `http_proxy` (the child ends with its owner).  `.error` when nothing listens on `port` (no direct
    answer, and the proxy's CONNECT fails upstream, 5xx); throws when the proxy refuses the CONNECT (4xx). -/
public def startRelay (port : Nat) : IO (Except String (Nat × Option (IO.Process.Child ⟨.piped, .null, .piped⟩))) := do
  if ← answers "localhost" port then return .ok (port, none)
  let url? ← match ← IO.getEnv "http_proxy" with
    | some u => pure (some u)
    | none => IO.getEnv "HTTP_PROXY"
  let some url := url?.filter (!·.isEmpty) | return .ok (port, none)
  let proxy ← IO.ofExcept (parseProxyUrl url |>.mapError IO.userError)
  let status ← connectStatus proxy port
  match ((status.splitOn " ").getD 1 "").toNat? with
  | some 200 => pure ()
  | some c =>
    if c / 100 == 4 then
      throw <| IO.userError s!"the proxy {proxy.host}:{proxy.port} refuses CONNECT localhost:{port} ({status}): \
        add \"localhost\" to sandbox.network.allowedDomains in the Claude Code settings, or run this command outside the sandbox"
    -- the proxy reached no listener: what a direct connect reports as a refusal, worded as duckdb words it, so
    -- every caller's restart on `connOrAuth` applies unchanged
    return .error s!"Could not connect to server localhost:{port}: nothing answers there directly, and the proxy {proxy.host}:{proxy.port} answers CONNECT with {status}"
  | none => throw <| IO.userError s!"the proxy {proxy.host}:{proxy.port} answered CONNECT localhost:{port} with {repr status}, not an HTTP status line"
  let pid ← IO.Process.getPID
  let mut last := ""
  for i in [0:16] do
    let lp := 20000 + (pid.toNat * 7 + i * 131) % 40000
    let authOpt := proxy.auth.elim "" fun a => ",proxyauth=" ++ a
    let target := s!"PROXY:{proxy.host}:localhost:{port},proxyport={proxy.port}" ++ authOpt
    -- `sh` ends socat when its stdin closes (`stopRelay`, or this process dying): `Child.kill` is SIGKILL and would orphan it
    let script := "exec 3<&0; socat \"$@\" 3<&- & p=$!; { read -r _ <&3; kill $p; } & wait $p"
    let args := #["-c", script, "relay", s!"TCP-LISTEN:{lp},bind=127.0.0.1,reuseaddr,fork", target]
    let child ← IO.Process.spawn { cmd := "sh", args, stdin := .piped, stdout := .null, stderr := .piped }
    let mut up := false
    let mut exited : Option UInt32 := none  -- `tryWait` reaps: ask once per exit
    for _ in [0:150] do
      exited ← child.tryWait
      if exited.isSome then break
      if ← answers "127.0.0.1" lp then up := true; break
      IO.sleep 20
    if up then return .ok (lp, some child)
    if let some rc := exited then
      last := s!"socat exit {rc}: {(← child.stderr.readToEnd).trimAscii}"
      continue
    stopRelay child
    throw <| IO.userError s!"the relay on 127.0.0.1:{lp} got no answer from localhost:{port}, though the proxy {proxy.host}:{proxy.port} accepted CONNECT to it ({status})"
  throw <| IO.userError s!"no free loopback port for the Quack relay after 16 tries; last: {last}"

/-- A `duckdb` CLI kept open on pipes for the life of this process, attached to one Quack server: every
    query of this process goes through it, so a process starts one `duckdb` (the extensions and the
    `ATTACH` once), not one per query.  `-bail`: the first error ends the client, so a statement after
    a failed one never runs; the next query starts a fresh client.  Its stderr is read only after it ended:
    a thread blocked on that pipe would keep this process from exiting. -/
private structure Client where
  child : IO.Process.Child ⟨.piped, .piped, .piped⟩
  port  : Nat
  ep    : Nat   -- the port the client connects to: `port`, or the loopback end of the sandbox relay
  relay : Option (IO.Process.Child ⟨.piped, .null, .piped⟩)
  token : String
  seq   : IO.Ref Nat

private def Client.stop (c : Client) : IO Unit := do
  c.child.kill; _ ← c.child.wait
  c.relay.forM stopRelay

/-- Clients by db path.  The lock is held for a whole request, so threads never interleave on a pipe. -/
private initialize clients : Std.Mutex (Std.HashMap String Client) ← Std.Mutex.new {}

/-- `.error` (a duckdb-style JSON error on stderr) when nothing listens on the server's port. -/
private def spawnClient (info : ServerInfo) : IO (Except String Client) := do
  let bin ← duckdbBin
  match ← startRelay info.port with
  | .error why => return .error (Json.compress (Json.mkObj [("exception_type", "IO"), ("exception_message", why)]))
  | .ok (ep, relay) =>
    let child ← try IO.Process.spawn { cmd := bin, args := #["-no-agent", "-json", "-bail"], env := noProxy, stdin := .piped, stdout := .piped, stderr := .piped }
      catch e => do relay.forM stopRelay; throw e
    return .ok { child, port := info.port, ep, relay, token := info.token, seq := ← IO.mkRef 0 }

/-- The output lines before `line` (the answer to the marker query), `none` when the stream ends first. -/
private partial def readUntil (h : IO.FS.Handle) (line : String) (acc : String := "") : IO (Option String) := do
  let l ← h.getLine
  if l.isEmpty then return none
  if l.trimAscii.toString == line then return some acc
  readUntil h line (acc ++ l)

/-- Send `sql` (and, on a fresh client, its init) and read until the marker row `ask` appended; a dead or
    timed-out client yields exit code, `err` text, never an empty answer.  The query is written by its own
    thread, because the client answers while it still reads: one thread doing both deadlocks once a pipe fills. -/
private def ask (c : Client) (init sql : String) (timeoutSecs? : Option Nat) : IO (UInt32 × String × String) := do
  let mark := s!"lr_end_{← IO.Process.getPID}_{← c.seq.modifyGet fun n => (n, n + 1)}"
  let line := s!"[\{\"lr_end\":\"{mark}\"}]"
  let sent ← IO.asTask (prio := .dedicated) do
    c.child.stdin.putStr s!"{init}{sql}\n;\nSELECT '{mark}' AS lr_end;\n"
    c.child.stdin.flush
  let reader ← IO.asTask (prio := .dedicated) (readUntil c.child.stdout line)
  let mut note := ""
  if let some secs := timeoutSecs? then
    let deadline := (← IO.monoMsNow) + secs * 1000
    while !(← IO.hasFinished reader) && (← IO.monoMsNow) < deadline do IO.sleep 5
    unless ← IO.hasFinished reader do
      c.child.kill
      note := s!"\ntimed out after {secs} s"
  let ans ← IO.ofExcept reader.get
  if let some out := ans then return (0, out, "")
  if let .error e := sent.get then note := note ++ s!"\nwriting the query to the client failed: {e}"
  let rc ← c.child.wait
  let err ← c.child.stderr.readToEnd
  return (if rc == 0 then 1 else rc, "", err ++ note)

/-- Run `sql` on the server of `info` through this process's client for `dbPath`, starting it if needed:
    `(exit code, stdout, stderr, the client's description)`; the client is dropped when it ended. -/
private def clientRun (dbPath : String) (info : ServerInfo) (sql : Nat → String) (timeoutSecs? : Option Nat := none) :
    IO (UInt32 × String × String × String) :=
  clients.atomically do
    let old? := (← get).get? dbPath
    if let some c := old?.filter fun c => c.port != info.port || c.token != info.token then
      c.stop; modify (·.erase dbPath)
    let fresh : Except String (Client × String) ← match (← get).get? dbPath with
      | some c => pure (.ok (c, ""))
      | none => do
        match ← spawnClient info with
        | .error err => pure (.error err)
        | .ok c =>
          modify (·.insert dbPath c)
          pure (.ok (c, s!"SET errors_as_json = true;\nLOAD httpfs;\nLOAD quack;\nATTACH 'quack:localhost:{c.ep}' AS r (TOKEN '{escaped info.token}');\nUSE r;\n"))
    let (c, init) ← match fresh with
      | .ok ci => pure ci
      | .error err => return (1, "", err, s!"proxied connect to quack:localhost:{info.port}")
    let (rc, out, err) ← ask c init (sql c.ep) timeoutSecs?
    -- `ask` already reaped the client when rc ≠ 0: `Child.kill` on it is ESRCH, so only its relay is left to stop
    if rc != 0 then liftM (c.relay.forM stopRelay); modify (·.erase dbPath)
    return (rc, out, err, s!"duckdb client of quack:localhost:{info.port}")

/-- End this process's client for `dbPath`, if any (its server is going away). -/
private def closeClient (dbPath : String) : IO Unit :=
  clients.atomically do
    if let some c := (← get).get? dbPath then
      c.stop; modify (·.erase dbPath)

private def runQuackQueryRaw (dbPath : String) (info : ServerInfo) (sql : String)
    (timeoutSecs? : Option Nat := none) : IO (UInt32 × String × String × String) :=
  clientRun dbPath info (fun ep => s!"FROM quack_query('quack:localhost:{ep}', '{escaped sql}', token = '{escaped info.token}');") timeoutSecs?

/-- `none` when the server answers, else why it did not (the failed command's exit code and stderr). -/
private def pingServer (dbPath : String) (info : ServerInfo) (timeoutSecs : Nat := 2) : IO (Option String) := do
  let (rc, _, err, cmd) ← runQuackQueryRaw dbPath info "SELECT 1 AS ok" (some timeoutSecs)
  if rc == 0 then return none
  if (parseDuckError err).any (classifyDuckError .transient) then
    IO.sleep 50
    let (rc2, _, err2, cmd2) ← runQuackQueryRaw dbPath info "SELECT 1 AS ok" (some timeoutSecs)
    return if rc2 == 0 then none else some s!"{cmd2} exit {rc2}: {oneLine (formatDuckStderr err2)}"
  return some s!"{cmd} exit {rc}: {oneLine (formatDuckStderr err)}"

private def parseListenPort (text : String) : Option Nat :=
  match ((text.trimAscii.toString.splitOn "\n").headD "").splitOn "quack:localhost:" with
  | ["", pStr] => pStr.toNat?
  | _ => none

private def readIfPresent (path : String) : IO String :=
  try IO.FS.readFile path
  catch | .noFileOrDirectory .. => pure "" | e => throw e

/-- Every client writes `<db>.quack.used` before a query; the watchdog reads its mtime. -/
public def usedPath (dbPath : String) : String := dbPath ++ ".quack.used"

/-- The server's address-space limit and `memory_limit`, written at its start on the host (a sandboxed client cannot
    see its pid), read when it reports out of memory. -/
def limitsPath (dbPath : String) : String := dbPath ++ ".quack.limits"

/-- DuckDB `memory_limit` of a server: half of physical RAM, from `getconf`.  Its default (80 %) leaves too little
    for the Lean builds beside it; the measured peak of the rel server was 7.4 GB of 31 GB. -/
private def serverMemLimitMB : IO Nat := do
  let conf (k : String) : IO Nat := do
    let o ← IO.Process.output { cmd := "getconf", args := #[k] }
    let some n := o.stdout.trimAscii.toString.toNat?
      | throw <| IO.userError s!"getconf {k} failed (exit {o.exitCode}): {o.stdout.trimAscii} {o.stderr.trimAscii}"
    pure n
  return (← conf "_PHYS_PAGES") * (← conf "PAGE_SIZE") / 2 / 1048576

/-- A server idle this long is stopped: each holds ~250 MB of buffer pool (measured on rel), one per worktree. -/
def serverIdleSecs : Nat := 1800

/-- Detached loop beside the server: stops it (`serve --stop`, which checkpoints) once `usedPath` is
    `serverIdleSecs` old, kills it when the db file is gone (a removed worktree), exits when it is dead. -/
private def spawnWatchdog (dbPath : String) (srvPid : UInt32) : IO Unit := do
  -- the env override lets a test see the stop without waiting half an hour
  let idle := ((← IO.getEnv "LEAN_REFACTOR_IDLE_SECS").bind String.toNat?).getD serverIdleSecs
  let script :=
    "setsid sh -c '\n\
     while sleep \"$5\"; do\n\
       [ -d \"/proc/$2\" ] || exit 0\n\
       if [ ! -e \"$3\" ]; then kill \"$2\"; rm -f \"$3.quack\" \"$3.quack.used\" \"$3.quack.limits\"; exit 0; fi\n\
       [ \"$(head -1 \"$3.quack\" | cut -d\" \" -f3)\" = \"$2\" ] || exit 0\n\
       [ $(( $(date +%s) - $(stat -c %Y \"$3.quack.used\") )) -lt \"$4\" ] && continue\n\
       exec \"$1\" serve --stop \"$3\"\n\
     done\n\
     ' _ \"$1\" \"$2\" \"$3\" \"$4\" \"$5\" >>\"$3.quack.watch.log\" 2>&1 </dev/null &"
  let out ← IO.Process.output { cmd := "sh", args := #["-c", script, "_", (← IO.appPath).toString, toString srvPid, dbPath, toString idle, toString (min idle 60)], env := noProxy }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"spawning the idle watchdog of {dbPath} failed (exit {out.exitCode}): {out.stderr}"

private def startServerOnce (dbPath : String) : IO (Except String ServerInfo) := do
  if let some dir := (System.FilePath.mk dbPath).parent then
    IO.FS.createDirAll dir
  let bin ← duckdbBin
  let token ← randomToken
  let myPid ← IO.Process.getPID
  let initSql := s!"{dbPath}.{myPid}.init.sql"
  let uriFile := s!"{dbPath}.{myPid}.uri"
  let fifo := s!"{dbPath}.{myPid}.fifo"
  let errLog := dbPath ++ ".quack.err"
  removeIfPresent fifo
  removeIfPresent uriFile
  removeIfPresent errLog
  let memMB ← serverMemLimitMB
  writeSecretFile initSql
    s!"SET memory_limit = '{memMB}MB';\nLOAD httpfs;\nLOAD quack;\nCOPY (SELECT listen_uri FROM quack_serve('quack:localhost:0', token = '{escaped token}')) TO '{escaped uriFile}' (HEADER false);\n"
  let mkOut ← IO.Process.output { cmd := "mkfifo", args := #["-m", "600", fifo] }
  unless mkOut.exitCode == 0 do
    removeIfPresent initSql
    throw <| IO.userError s!"mkfifo -m 600 {fifo} failed (exit {mkOut.exitCode}): {mkOut.stderr}"
  -- Close inherited lock/cap fds > 2 in bash (`sh`/dash errors on multi-digit fds) before `exec duckdb`.
  -- The server outlives its caller, so it drops the caller's soft rlimits: under `cap` it kept a 12 GiB address-space
  -- limit for life and failed every allocation at 150 MB resident (QUACK-OOM); `memory_limit` bounds it instead.
  let spawnScript :=
    "setsid bash -c '\n\
     for f in /proc/$$/fd/*; do\n\
       fd=${f##*/}\n\
       if [ \"$fd\" -gt 2 ] 2>/dev/null; then eval \"exec ${fd}>&-\" 2>/dev/null || true; fi\n\
     done\n\
     { ulimit -S -v \"$(ulimit -H -v)\" && ulimit -S -d \"$(ulimit -H -d)\"; } 2>\"$5\" || exit 1\n\
     unset CAP_MEM_MB\n\
     exec \"$1\" -agent -json -init \"$2\" \"$3\" <>\"$4\" >/dev/null 2>\"$5\"\n\
     ' _ \"$1\" \"$2\" \"$3\" \"$4\" \"$5\" >/dev/null 2>&1 </dev/null &\n\
     echo $!"
  let srvPid ← try
    let spOut ← IO.Process.output { cmd := "bash", args := #["-c", spawnScript, "_", bin, initSql, dbPath, fifo, errLog], env := noProxy }
    unless spOut.exitCode == 0 do
      throw <| IO.userError s!"spawning {bin} -agent -json {dbPath} failed (exit {spOut.exitCode}): {spOut.stderr}"
    let some p := spOut.stdout.trimAscii.toString.toNat?
      | throw <| IO.userError s!"spawning {bin} -agent -json {dbPath} returned invalid PID: {spOut.stdout}"
    pure (UInt32.ofNat p)
  catch e =>
    removeIfPresent fifo
    removeIfPresent initSql
    removeIfPresent uriFile
    throw e
  try
    let mut port? : Option Nat := none
    for _ in [0:100] do
      if port?.isNone then
        let uriText ← readIfPresent uriFile
        if !uriText.trimAscii.isEmpty then
          port? := parseListenPort uriText
      if let some port := port? then
        let info : ServerInfo := { port, token, pid := srvPid }
        if (← pingServer dbPath info).isNone then
          let pl ← IO.Process.output { cmd := "prlimit", args := #["--pid", toString srvPid, "--as", "--raw", "--noheadings", "-o", "SOFT,HARD"] }
          unless pl.exitCode == 0 do
            killPid srvPid
            throw <| IO.userError s!"prlimit --pid {srvPid} --as failed (exit {pl.exitCode}): {pl.stdout.trimAscii} {pl.stderr.trimAscii}"
          IO.FS.writeFile (limitsPath dbPath) s!"address-space limit (soft hard) {pl.stdout.trimAscii}, memory_limit {memMB} MB\n"
          writeSecretFile (quackPath dbPath) s!"{info.port} {info.token} {info.pid}\n{dbPath}\n"
          IO.FS.writeFile (usedPath dbPath) ""
          spawnWatchdog dbPath srvPid
          serverCache.modify (·.insert dbPath info)
          return .ok info
      unless ← isPidAlive srvPid do
        let errText ← readIfPresent errLog
        return .error errText
      IO.sleep 50
    killPid srvPid
    let errText ← readIfPresent errLog
    throw <| IO.userError s!"{bin} -agent -json {dbPath} timed out waiting for Quack server: {formatDuckStderr errText}"
  finally
    removeIfPresent fifo
    removeIfPresent initSql
    removeIfPresent uriFile

/-- Some process holds the db's lock: a read-only open takes the shared lock and fails on an exclusive one.
    Asked of duckdb itself, not `/proc/locks`, which hides a lock held by a process in another pid namespace
    (a server started outside the sandbox) — the very case this guards.  Starting a second duckdb on a held
    lock can only fail, and its failure overwrites `.quack.err`. -/
private def dbLockHeld (dbPath : String) : IO Bool := do
  unless ← System.FilePath.pathExists dbPath do return false
  let out ← IO.Process.output { cmd := ← duckdbBin, args := #["-agent", "-json", "-readonly", "-c", "SELECT 1", dbPath], env := noProxy }
  return out.exitCode != 0 && (parseDuckError out.stderr).any (classifyDuckError .locked)

/-- The fatal error for a db whose lock is held by a server this process cannot reach; `ping` is why the
    server named by `.quack` did not answer (`pingServer`'s stderr), `detail` what else failed. -/
private def lockedMsg (dbPath : String) (old? : Option ServerInfo) (ping detail : String) : String :=
  let srv := match old? with
    | some i => s!"the Quack server in {quackPath dbPath} (port {i.port}, pid {i.pid}) does not answer this process{ping}"
    | none => s!"{quackPath dbPath} is missing"
  s!"{dbPath} is locked by another process and {srv}; a server in another namespace (a Claude Code sandboxed Bash command) cannot be reached from outside it, so run this command outside the sandbox: alone, by its full path, with no `cd`, `;`, `&&`, pipe or redirect, so `sandbox.excludedCommands` matches it{detail}"

/-- The initial pid namespace: its inode is fixed by the kernel (`PROC_PID_INIT_INO`, include/linux/proc_ns.h). -/
private def hostPidNs : String := "pid:[4026531836]"

private def pidNs : IO String := do
  let o ← IO.Process.output { cmd := "readlink", args := #["/proc/self/ns/pid"] }
  unless o.exitCode == 0 do throw <| IO.userError s!"readlink /proc/self/ns/pid failed (exit {o.exitCode}): {o.stderr.trimAscii}"
  return o.stdout.trimAscii.toString

/-- `startServerOnce`, on the host only.  A process in another pid namespace dies with that namespace's init (for a
    Claude Code sandboxed command: when the command ends), while `.quack` is on a filesystem every namespace shares. -/
private def startOnHost (dbPath : String) (old? : Option ServerInfo) (ping : String) : IO (Except String ServerInfo) := do
  let ns ← pidNs
  if ns == hostPidNs then return ← startServerOnce dbPath
  let idxSql := (← IO.getEnv "LEAN_REFACTOR_IDX_SQL").getD "idx-sql"
  let stale := match old? with
    | some i => s!"; {quackPath dbPath} is a stale server file: its server (port {i.port}, pid {i.pid}) answers neither directly nor through the proxy{ping}, so it exited or was started in another namespace and died with it"
    | none => ""
  throw <| IO.userError s!"{dbPath}: no Quack server answers{stale}. This process runs in pid namespace {ns}, not the host's {hostPidNs} (a Claude Code sandboxed command): a server started here would die with this command, so none is started. Start it on the host with this exact command, run alone (no `cd`, `;`, `&&`, pipe or redirect, so `sandbox.excludedCommands` matches it): {idxSql} --no-refresh --db {dbPath} \"select 1\""

/-- Ensure a detached DuckDB Quack server is running for `dbPath` and return its connection info.
    Spawns one server per database under `<db>.lock`, saving `port token pid` in `<db>.quack` (0600). -/
public def ensureServer (dbPath : String) : IO ServerInfo := do
  let dbPath ← canonicalDbPath dbPath
  if let some info ← readServerInfo? dbPath then
    if (← pingServer dbPath info 2).isNone then
      serverCache.modify (·.insert dbPath info)
      return info
  withLockPath (dbPath ++ ".lock") do
    let mut why := ""
    if let some info ← readServerInfo? dbPath then
      let p ← pingServer dbPath info 2
      if p.isNone then
        serverCache.modify (·.insert dbPath info)
        return info
      why := p.getD ""
      if ← isPidAlive info.pid then
        IO.sleep 250
        let p ← pingServer dbPath info 10
        if p.isNone then
          serverCache.modify (·.insert dbPath info)
          return info
        why := p.getD ""
        if (← isPidAlive info.pid) && (← pidMatchesDb info.pid dbPath) then
          killPid info.pid
    -- `.quack` stays until a new server holds the db lock (its start overwrites it): a pid missing from
    -- this process's /proc (another pid namespace, e.g. a sandbox) is not a dead server.
    let old? ← readServerInfo? dbPath
    let bin ← duckdbBin
    let existed := (← System.FilePath.pathExists dbPath) || (← System.FilePath.pathExists (dbPath ++ ".wal"))
    let ping := if why.isEmpty then "" else s!" ({why})"
    -- a held lock and no server that answers: a live server out of reach; starting one would fail and clobber `.quack.err`
    if ← dbLockHeld dbPath then throw <| IO.userError (lockedMsg dbPath old? ping "")
    match ← startOnHost dbPath old? ping with
    | .ok info => return info
    | .error errText =>
      let derr? := parseDuckError errText
      if derr?.any (classifyDuckError .locked) then
        throw <| IO.userError (lockedMsg dbPath old? ping s!" ({formatDuckStderr errText})")
      if existed && derr?.any (classifyDuckError .openDb) then
        removeDbFiles dbPath
        removeIfPresent (quackPath dbPath)
        removeIfPresent (dbPath ++ ".quack.err")
        IO.eprintln s!"{dbPath}: unopenable DuckDB file ({oneLine (formatDuckStderr errText)}); deleted {dbPath} and {dbPath}.wal, recreating"
        match ← startOnHost dbPath none "" with
        | .ok info => return info
        | .error err2 => throw <| IO.userError s!"{bin} -agent -json {dbPath} exited while starting Quack server: {formatDuckStderr err2}"
      else
        throw <| IO.userError s!"{bin} -agent -json {dbPath} exited while starting Quack server: {formatDuckStderr errText}"

/-- Retry `CHECKPOINT` briefly with backoff; warn rather than throw so committed data and `stopServer` proceed. -/
private def checkpointWithInfo (dbPath : String) (info : ServerInfo) : IO Unit := do
  let delays : Array UInt32 := #[100, 200, 400]
  let mut lastRc : UInt32 := 0
  let mut lastErr := ""
  let mut lastCmd := ""
  for i in [0:delays.size + 1] do
    let (rc, _, err, cmd) ← runQuackQueryRaw dbPath info "CHECKPOINT"
    if rc == 0 then return
    lastRc := rc; lastErr := err; lastCmd := cmd
    if let some ms := delays[i]? then IO.sleep ms
  IO.eprintln s!"warning: {lastCmd} (CHECKPOINT) failed (exit {lastRc}): {oneLine (formatDuckStderr lastErr)}; data is committed and a later checkpoint will flush it"

/-- Stop the Quack server for `dbPath` (if running) and remove `<db>.quack`. -/
public def stopServer (dbPath : String) : IO Unit := do
  let dbPath ← canonicalDbPath dbPath
  withLockPath (dbPath ++ ".lock") do
    serverCache.modify (·.erase dbPath)
    if let some info ← readServerInfo? dbPath then
      if ← isPidAlive info.pid then
        if (← pingServer dbPath info).isNone then
          checkpointWithInfo dbPath info
          let (rc2, _, err2, cmd2) ← runQuackQueryRaw dbPath info s!"CALL quack_stop('quack:localhost:{info.port}')"
          unless rc2 == 0 do
            IO.eprintln s!"warning: {cmd2} (quack_stop) failed (exit {rc2}): {oneLine (formatDuckStderr err2)}"
        killPid info.pid
    closeClient dbPath
    removeIfPresent (quackPath dbPath)
    removeIfPresent (dbPath ++ ".quack.err")
    removeIfPresent (usedPath dbPath)
    removeIfPresent (limitsPath dbPath)

private def runClientRaw (dbPath : String) (info : ServerInfo) (sql : String)
    (retryTransient : Bool) : IO (Except (String × Option DuckError) String) := do
  IO.FS.writeFile (usedPath dbPath) ""
  let pid ← IO.Process.getPID
  let once : IO (Except (String × Option DuckError) String) := do
    let (rc, out, err, cmd) ← clientRun dbPath info fun _ => sql
    if rc == 0 then return .ok out
    return .error (s!"{cmd} failed (exit {rc}): {formatDuckStderr err}", parseDuckError err)
  let rec go : Nat → IO (Except (String × Option DuckError) String)
    | 0 => once
    | n + 1 => do
      match ← once with
      | .error e =>
        if e.2.any (classifyDuckError .transient) then
          IO.sleep (UInt32.ofNat (50 * (5 - n) + (pid.toNat % 37)))
          go n
        else return .error e
      | ok => return ok
  go (if retryTransient then 4 else 0)

private def getServerInfo (dbPath : String) : IO ServerInfo := do
  if let some info := (← serverCache.get).get? dbPath then
    return info
  if let some info ← readServerInfo? dbPath then
    serverCache.modify (·.insert dbPath info)
    return info
  ensureServer dbPath

private def runQuackRaw (dbPath : String) (sql : String) (retryTransient : Bool) :
    IO (Except (String × Option DuckError) String) := do
  let info ← getServerInfo dbPath
  match ← runClientRaw dbPath info sql retryTransient with
  | .ok out => return .ok out
  | .error (msg, derr?) =>
    if derr?.any (classifyDuckError .connOrAuth) then
      serverCache.modify (·.erase dbPath)
      let fresh ← ensureServer dbPath
      runClientRaw dbPath fresh sql retryTransient
    else if derr?.any (classifyDuckError .oom) then
      let lim := (← readIfPresent (limitsPath dbPath)).trimAscii.toString
      let lim := if lim.isEmpty then s!"its limits are unknown ({limitsPath dbPath} is missing: started by a lean-refactor before QUACK-OOM)" else lim
      return .error (s!"{msg}\nThe Quack server of {dbPath} (pid {info.pid}) ran out of memory; {lim}. Restart it on the host (outside the sandbox): lean-refactor serve --stop {dbPath} (it waits for a running `index`); the next query starts a fresh one", derr?)
    else
      return .error (msg, derr?)

private def runQuack (dbPath : String) (sql : String) (retryTransient : Bool) : IO String := do
  match ← runQuackRaw dbPath sql retryTransient with
  | .ok out => return out
  | .error (msg, _) => throw <| IO.userError msg

private def queryRaw (dbPath : String) (sql : String) :
    IO (Except (String × Option DuckError) Json) := do
  match ← runQuackRaw dbPath sql true with
  | .error e => return .error e
  | .ok stdout =>
    if stdout.trimAscii.isEmpty then
      return .ok (Json.arr #[])
    match Json.parse stdout with
    | .ok j => return .ok j
    | .error e => throw <| IO.userError s!"duckdb on {dbPath} returned invalid JSON: {e}"

/-- Run `CHECKPOINT` on the server owning `dbPath` so WAL pages flush into the database file. -/
public def checkpoint (dbPath : String) : IO Unit := do
  let dbPath ← canonicalDbPath dbPath
  let info ← getServerInfo dbPath
  checkpointWithInfo dbPath info

/-- Run `sql` against the database via its Quack server.
    Throws `IO.userError` carrying DuckDB's stderr on non-zero exit. -/
public def exec (dbPath : String) (sql : String) : IO Unit := do
  let dbPath ← canonicalDbPath dbPath
  _ ← runQuack dbPath sql false

/-- Run `sql` via the Quack server and return the rows DuckDB prints in `-json` mode (`Json.arr #[]` on empty). -/
public def query (dbPath : String) (sql : String) : IO Json := do
  let dbPath ← canonicalDbPath dbPath
  match ← queryRaw dbPath sql with
  | .ok j => return j
  | .error (msg, _) => throw <| IO.userError msg

/-- The rows a `select` returned, decoded by `row`; a row it rejects is dropped. -/
public def queryRows {α : Type} (dbPath sql : String) (row : Json → Option α) : IO (Array α) := do
  match ← query dbPath sql with
  | .arr rows => pure (rows.filterMap row)
  | _ => pure #[]

/-- The first row's `column` as a `Nat`, `0` when the query returns no row — the shape every scalar
    `select` has.  A row whose `column` does not decode is an error, never `0`. -/
public def queryNat (dbPath sql column : String) : IO Nat := do
  let .arr rows ← query dbPath sql | throw <| IO.userError s!"{dbPath}: `{sql}` did not return an array"
  let some row := rows[0]? | return 0
  match row.getObjValAs? Nat column with
  | .ok n => pure n
  | .error e => throw <| IO.userError s!"{dbPath}: `{sql}`: column {column} of {row.compress}: {e}"

/-- `query` of `dbPath` that also keeps each select with its rows in `seen`, for `answersJson`. -/
public def recording (dbPath : String) (seen : IO.Ref (Array (String × Json))) (sql : String) : IO Json := do
  let rows ← query dbPath sql
  seen.modify (·.push (sql, rows))
  return rows

/-- The selects a parent ran for a child, with their rows: the file `replay` answers from. -/
public def answersJson (answers : Array (String × Json)) : Json :=
  .arr (answers.map fun (sql, rows) => Json.mkObj [("sql", sql), ("rows", rows)])

/-- A `query` answering from the `answersJson` file a parent wrote, so the child opens no client.  A
    select the parent did not run is an error naming it and the file, never a read of the database. -/
public def replay (file : System.FilePath) : IO (String → IO Json) := do
  let .ok (.arr entries) := Json.parse (← IO.FS.readFile file)
    | throw <| IO.userError s!"{file}: not the JSON array of selects and rows a parent writes"
  let answers ← entries.foldlM (init := (∅ : Std.HashMap String Json)) fun m e =>
    match e.getObjValAs? String "sql", e.getObjVal? "rows" with
    | .ok sql, .ok rows => pure (m.insert sql rows)
    | _, _ => throw <| IO.userError s!"{file}: an entry is not `\{sql, rows}`: {e.compress.take 200}"
  return fun sql => match answers[sql]? with
    | some rows => pure rows
    | none => throw <| IO.userError s!"{file}: the parent read no rows for `{sql.take 300}`"

/-- The graph both clients draw, as views, so the Lean page and `scripts/graphdb.py` cannot drift.
    Re-applied on EVERY `ensureSchema`, not guarded by `schemaVersion`: a view stores nothing, so
    there is no stale generation of rows to invalidate and a bump would force a full re-extract. -/
public def viewSql : String :=
"-- Written here, beside the views that read it, so the cut is always in step with the binary; an
-- older database that never got the row would leave `graph_hub` comparing against NULL.
insert or replace into meta (key, value) values ('hub_deg', '100');

drop view if exists graph_edge;
create view graph_edge as
select distinct a.user_name as s, b.user_name as t
from dep d
join decl_info a on a.name = d.src and a.module = d.module and a.internal = 0
join decl_info b on b.name = d.dst and b.internal = 0
where a.user_name != b.user_name;

-- Composition, equality and the like are named by nearly everything, so drawn they bury every other
-- edge.  In-degree counts EVERY edge, so what is a hub does not depend on what was already dropped.
drop view if exists graph_hub;
create view graph_hub as
select t as n from graph_edge
group by t
having count(*) > (select cast(value as integer) from meta where key = 'hub_deg');

-- One row per `user_name`: a name declared in two modules is one node, and the edges of both meet
-- on it.  `row_number` rather than `group by`, which would let sqlite pick an arbitrary row.
drop view if exists graph_node;
create view graph_node as
select n, k, s, l, t from (
  select i.user_name as n, i.kind as k, m.source as s,
         coalesce(r.sl1 + 1, 0) as l, i.stmt as t,
         row_number() over (partition by i.user_name
                            order by m.source, coalesce(r.sl1 + 1, 0)) as rn
  from decl_info i
  join module m on m.name = i.module
  left join decl_range r on r.name = i.name and r.module = i.module
  where i.internal = 0 and i.user_name not in (select n from graph_hub)
)
where rn = 1
order by s, l;

-- Module `src` needs module `dst`, and why.  A view so it is never stale.  `grp` is NULL except for
-- `open`, an any-of need: one row per module declaring the namespace `grp`, and one suffices.
--   const  — a declaration of `src` uses a constant declared in `dst` (`dep`)
--   syntax — `src` uses a syntax kind whose parser `dst` declares
--   eval   — `src`'s elaboration names a constant of `dst` that no declaration keeps (`#eval` …);
--            a constant a declaration also keeps is already a `const` row for the same pair
--   open   — `src` opens namespace `grp`, which `dst` declares.  Kept even when `src` declares `grp`
--            itself: an `open Freyd` above the file's own `namespace Freyd` still needs an import,
--            and the rows do not say which came first, so the need errs on the side of keeping it.
drop view if exists module_need;
create view module_need as
select p.module as src, i.module as dst, 'const' as kind, null as grp
  from dep p join decl_info i on i.name = p.dst where p.module <> i.module
union
select mm.name, d.module, 'syntax', null
  from syntax_node n join module mm on mm.id = n.module
  join syntax_kind k on k.id = n.kind join decl_info d on d.name = k.name
  where mm.name <> d.module
union
select r.module, r.dst, 'eval', null from src_ref r
  where r.module <> r.dst and r.dst in (select name from module)
    and not exists (select 1 from dep p where p.module = r.module and p.dst = r.name)
union
select o.module, o.dst, 'open', o.ns from open_ns o where o.module <> o.dst;
"

/-- True when `dbPath` exists, has a `meta` table, and records `schemaVersion`.
    Returns `false` when the file, `meta` or its row is missing, or the stored version is older; a newer
    stored version and DuckDB errors throw. -/
public def schemaCurrent (dbPath : String) : IO Bool := do
  let dbPath ← canonicalDbPath dbPath
  if !(← System.FilePath.pathExists dbPath) && (← readServerInfo? dbPath).isNone then
    return false
  let hasMetaSql :=
    "select count(*) as n from information_schema.tables where table_catalog = 'r' and table_schema = 'main' and table_name = 'meta';"
  let resetIfBroken (msg : String) (derr? : Option DuckError) : IO Bool := do
    if derr?.any fun d => classifyDuckError .metaUnreadable d || classifyDuckError .openDb d then
      withLockPath (dbPath ++ ".lock") do
        stopServer dbPath
        removeDbFiles dbPath
      IO.eprintln s!"{dbPath}: unreadable meta/database ({oneLine msg}); deleted {dbPath} and {dbPath}.wal, recreating"
      return false
    throw <| IO.userError msg
  let hasMeta ← match ← queryRaw dbPath hasMetaSql with
    | .error (msg, derr?) => return ← resetIfBroken msg derr?
    | .ok j =>
      let .arr rows := j | throw <| IO.userError s!"{dbPath}: `{hasMetaSql}` did not return an array"
      match rows[0]? with
      | none => pure 0
      | some row => match row.getObjValAs? Nat "n" with
        | .ok n => pure n
        | .error e => throw <| IO.userError s!"{dbPath}: `{hasMetaSql}`: column n of {row.compress}: {e}"
  if hasMeta == 0 then return false
  match ← queryRaw dbPath "select value from meta where key = 'schema_version';" with
  | .error (msg, derr?) => resetIfBroken msg derr?
  | .ok (.arr rows) =>
    let some row := rows[0]? | return false
    let stored ← match row.getObjValAs? String "value" with
      | .ok v => pure v
      | .error e => throw <| IO.userError s!"{dbPath}: meta.schema_version row {row.compress}: {e}"
    let some v := stored.toNat? | throw <| IO.userError s!"{dbPath}: meta.schema_version is '{stored}', not a number"
    -- Only an older index is this binary's to delete: two binaries that each delete the other's index
    -- re-extract every module in turn (205 s on rel), so a caller with a 120 s timeout never sees a commit.
    if v > schemaVersion then
      throw <| IO.userError s!"{dbPath}: index schema {v} is newer than schema {schemaVersion} of {← IO.appPath}; \
        run the lean-refactor that wrote it, or `lean-refactor serve --stop {dbPath}`, delete it and run \
        `lean-refactor index` to rebuild it with this one"
    return v == schemaVersion
  | .ok j => throw <| IO.userError s!"{dbPath}: `select value from meta` did not return an array: {j.compress}"

/-- Apply `schemaSql` when the database is new or its `meta.schema_version` differs from `schemaVersion`.
    Returns `true` when the schema was (re)created, `false` when the existing database was already current.
    Recreating means: stop any server, delete the database file, and start over. -/
public def ensureSchema (dbPath : String) : IO Bool := do
  let dbPath ← canonicalDbPath dbPath
  if ← schemaCurrent dbPath then
    -- Transactional so concurrent readers never observe views mid-drop/recreate.
    exec dbPath ("begin;\n" ++ viewSql ++ "\ncommit;")
    return false
  else
    stopServer dbPath
    removeDbFiles dbPath
    exec dbPath ("begin;\n" ++ schemaSql ++ s!"\ninsert into meta (key, value) values ('schema_version', '{schemaVersion}');\n" ++ viewSql ++ "\ncommit;")
    return true

private def csvCell (s : String) : String :=
  if s == nullCell then "\\N"
  else "\"" ++ s.replace "\"" "\"\"" ++ "\""

private def csvRecord (r : String) : String :=
  String.intercalate fieldSep ((r.splitOn fieldSep).map csvCell)

public def writeCsvTmp (path : String) (records : Array String) : IO Unit :=
  IO.FS.writeFile path (String.intercalate "\n" (records.map csvRecord).toList ++ "\n")

public def appendCsvTmp (path : String) (records : Array String) : IO Unit := do
  unless records.isEmpty do
    IO.FS.withFile path .append fun out =>
      records.forM fun record => out.putStrLn (csvRecord record)

public def copySql (table csvPath : String) : String :=
  -- Literal `fieldSep` char: DuckDB single-quoted strings do not expand `\x1f`.
  s!"copy {table} from '{escaped csvPath}' (format csv, header false, delim '{fieldSep}', quote '\"', escape '\"', nullstr '\\N', allow_quoted_nulls false, auto_detect false);\n"

/-- Bulk-load `fieldSep`-separated `records` into `table` via DuckDB `COPY`.
    Empty strings stay `''`, so non-text columns must emit `nullCell` (never `""`) for SQL NULL. -/
public def importRows (dbPath : String) (table : String) (records : Array String) : IO Unit := do
  unless records.isEmpty do
    let dbPath ← canonicalDbPath dbPath
    let rowsTmp := s!"{dbPath}.{← IO.Process.getPID}.{table}.rows.tmp"
    writeCsvTmp rowsTmp records
    try
      exec dbPath (copySql table rowsTmp)
    finally
      removeIfPresent rowsTmp

end LeanRefactor.Db
