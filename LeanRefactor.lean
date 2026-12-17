module

import Lake
import Lean
import LeanRefactor.Elaborate
import LeanRefactor.Fork
import LeanRefactor.Graph
import LeanRefactor.Halstead
import LeanRefactor.Index
import LeanRefactor.Query
import LeanRefactor.SiteIndex
import LeanRefactor.SyntaxQuery
import LeanRefactor.SyntaxRows

/-!
`lean-refactor` performs conservative source edits using two pieces of information produced by Lean:

* `.ilean` reference data identifies uses of a particular global declaration semantically;
* the fully elaborated command syntax tree identifies the enclosing application and its explicit arguments.

The tool previews by default and refuses an edit if a resolved reference is not an ordinary application,
the requested argument is absent, or an original source range is unavailable.  It intentionally does not
fall back to textual matching.
-/

open Lean Lean.Parser Lean.Server LeanRefactor.Fork LeanRefactor.SyntaxQuery LeanRefactor.Elaborate
open LeanRefactor.Index (nestedPackages packageOf)

namespace LeanRefactor

structure ReferenceSite where
  range : Lean.Lsp.Range
  parent? : Option String
  deriving Repr

structure Edit where
  start : String.Pos.Raw
  stop : String.Pos.Raw
  line : Nat
  replacement : String := ""
  deriving Repr

structure WarningSelector where
  path : String
  line? : Option Nat := none
  column? : Option Nat := none

structure HintWidgetProps where
  range : Lsp.Range
  suggestion : String
  deriving FromJson

/-- The last component of a declaration name — what the source actually writes when the enclosing
    namespace is open, and so what every textual pass has to look for. -/
private def shortName (declName : String) : String := (declName.splitOn ".").getLastD declName

/-- Every spelling of `declName` a file may legally write, longest first: the full name and each of
    its component-boundary suffixes.  Inside `namespace Freyd` the source writes `Alg.foo` for
    `Freyd.Alg.foo`, and with `open Freyd.Alg` it writes `foo`; which of the three appears is a fact
    about the file, not about the declaration, so a pass that looks for only the two ends misses the
    middle. -/
private def spellingsOf (declName : String) : List String :=
  let parts := declName.splitOn "."
  (List.range parts.length).map fun i => String.intercalate "." (parts.drop i)

private def siteOf (loc : Lsp.RefInfo.Location) : ReferenceSite :=
  { range := loc.range, parent? := loc.parentDecl? }

private def usageSitesIn (references : Lsp.ModuleRefs) (declModule declName : String) : Array ReferenceSite :=
  match references.get? (.const declModule declName) with
  | none => #[]
  | some info => info.usages.map siteOf

/-- The name a reference record's constant is written by. A `private` declaration's records carry
    `_private.<module>.0.<name>`, which no source spells, so without this every site of one is
    invisible to a command given the name the source declares it by. -/
private def userNameOf (name : String) : String :=
  if name.startsWith "_private." then
    match name.splitOn ".0." with
    | _ :: rest@(_ :: _) => ".0.".intercalate rest
    | _ => name
  else name

/-- The sites of `declName` whatever module declared it, with `part` picking which end of the record
    is wanted: `usages` where the name is used, `definition?` the BINDING site where it is introduced.
    They are separate edits — moving the uses alone leaves the file naming a declaration that no
    longer exists, moving the binding site alone leaves the uses dangling. -/
private def sitesNamed (references : Lsp.ModuleRefs) (declName : String)
    (part : Lsp.RefInfo → Array Lsp.RefInfo.Location) : Array ReferenceSite := Id.run do
  let mut sites := #[]
  for (ident, info) in references do
    if let .const _ name := ident then
      if userNameOf name == declName then sites := sites ++ (part info).map siteOf
  return sites

/-- Uses written through NOTATION.  `∇ n` is `CartBicat.«∇» n` after expansion, but the source has
    no identifier to match — the head is an atom the notation declared — so the semantic passes do
    not see it, and a call-argument edit would silently skip every such
    use.  Matching the atom finds them; the enclosing application is then read as usual. -/
private partial def tokenSitesNamed (fileMap : FileMap) (token : String) (stx : Syntax) :
    Array ReferenceSite := Id.run do
  let mut sites := #[]
  for child in stx.getArgs do sites := sites ++ tokenSitesNamed fileMap token child
  match stx with
  | .atom _ val =>
    if val.trimAscii.toString == token then
      if let some range := stx.getRange? then
        sites := sites.push {
          range := ⟨fileMap.utf8PosToLspPos range.start, fileMap.utf8PosToLspPos range.stop⟩
          parent? := none
        }
  | _ => pure ()
  return sites

private partial def syntaxAt
    (pos : String.Pos.Raw) (stx : Syntax) (parents : List Syntax := []) : Option (Syntax × List Syntax) :=
  let here := match stx.getPos?, stx.getTailPos? with
    | some start, some stop => start ≤ pos && pos < stop
    | _, _ => false
  if !here then none
  else findChild stx.getArgs 0
where
  findChild (children : Array Syntax) (i : Nat) : Option (Syntax × List Syntax) :=
    match children[i]? with
    | none => some (stx, parents)
    | some child => syntaxAt pos child (stx :: parents) |>.orElse fun _ => findChild children (i + 1)

/-- Dot-separated components taken LITERALLY, unlike `String.toName`, which unescapes `«…»`, reads
    an all-digit component as a numeric one, and answers `anonymous` for input it cannot parse. -/
private def parseName (s : String) : Name :=
  (s.splitOn ".").foldl (fun n part => Name.str n part) Name.anonymous

/-- The application whose FUNCTION is the use at `site`.  The innermost application around a use is
    not enough: in `h f` the use `f` is `h`'s argument, and taking that node removed `h`'s argument. -/
private def enclosingApp (fileMap : FileMap) (site : ReferenceSite)
    (commands : Array Syntax) : Option Syntax := do
  let pos := fileMap.lspPosToUtf8Pos site.range.start
  let (_, parents) ← commands.findSome? (syntaxAt pos)
  let app ← parents.find? (·.isOfKind ``Lean.Parser.Term.app)
  let fn ← app[0].getRange?
  guard (fn.start ≤ pos && pos < fn.stop)
  some app

/-- The `(f a)` that wraps the application, when the parentheses hold nothing else.  Removing an
    application's SOLE argument leaves the parentheses redundant — `(Δ n)` must become `Δ`, not
    `(Δ)` — and only the parent chain can say whether they are there. -/
private def enclosingParen (fileMap : FileMap) (site : ReferenceSite)
    (commands : Array Syntax) (app : Syntax) : Option Syntax := do
  let pos := fileMap.lspPosToUtf8Pos site.range.start
  let (_, parents) ← commands.findSome? (syntaxAt pos)
  let appRange ← app.getRange?
  let paren ← parents.find? fun parent =>
    parent.isOfKind ``Lean.Parser.Term.paren &&
      (match parent.getArgs[1]?.bind (·.getRange?) with
        | some inner => inner.start == appRange.start && inner.stop == appRange.stop
        | none => false)
  some paren

private def appArgs (app : Syntax) : Option (Array Syntax) := do
  guard (app.isOfKind ``Lean.Parser.Term.app)
  let argsNode ← app.getArgs[1]?
  some <| argsNode.getArgs.filter fun arg => !arg.isOfKind ``Lean.Parser.Term.namedArgument

private partial def binderCandidates (binderName : String) (stx : Syntax)
    (parents : List Syntax := []) : Array Syntax := Id.run do
  let mut found := #[]
  if stx.isIdent && stx.getId.toString == binderName then
    if let some binder := parents.find? (fun p =>
        p.isOfKind ``Lean.Parser.Term.explicitBinder ||
        p.isOfKind ``Lean.Parser.Term.implicitBinder ||
        p.isOfKind ``Lean.Parser.Term.instBinder) then
      found := found.push binder
  for child in stx.getArgs do
    found := found ++ binderCandidates binderName child (stx :: parents)
  found

private def binderIdentifiers (binder : Syntax) : Array Syntax :=
  binder.getArgs[1]?.map (·.getArgs.filter (·.isIdent)) |>.getD #[]

/-- Back up over the spaces and tabs before `p`, so removing a binder takes its separator with it. -/
private def spacesBefore (source : String) (p : String.Pos.Raw) : String.Pos.Raw := Id.run do
  let mut p := p
  while p.byteIdx > 0 do
    let previous := p.unoffsetBy ⟨1⟩
    let char := String.Pos.Raw.extract source previous p
    if char == " " || char == "\t" then p := previous else break
  return p

private def declarationBinderEdit (source : String) (fileMap : FileMap) (site : ReferenceSite)
    (commands : Array Syntax) (binderName : String) : Except String Edit := do
  let pos := fileMap.lspPosToUtf8Pos site.range.start
  let some (_, parents) := commands.findSome? (syntaxAt pos)
    | throw "declaration has no original syntax node"
  let some declaration := parents.find? (fun p => p.isOfKind ``Lean.Parser.Command.declaration)
    | throw "resolved definition is not inside a declaration command"
  let candidates := binderCandidates binderName declaration
  if candidates.size != 1 then
    throw s!"expected exactly one binder named `{binderName}` in the declaration, found {candidates.size}"
  let binder := candidates[0]!
  let identifiers := binderIdentifiers binder
  if identifiers.size > 1 then
    throw s!"refusing grouped binder `{binderName}`; split it into a single-name binder first"
  let some range := binder.getRange?
    | throw s!"binder `{binderName}` has no original source range"
  pure { start := spacesBefore source range.start, stop := range.stop,
         line := (fileMap.toPosition range.start).line }

private def binderEditAt (source : String) (fileMap : FileMap) (binder ident : Syntax) : Except String Edit := do
  let some identRange := ident.getRange? | throw "warned binder identifier has no source range"
  let identifiers := binderIdentifiers binder
  if identifiers.size <= 1 then
    let some binderRange := binder.getRange? | throw "warned binder has no source range"
    pure { start := spacesBefore source binderRange.start, stop := binderRange.stop,
           line := (fileMap.toPosition identRange.start).line }
  else
    let some index := identifiers.findIdx? fun candidate => candidate.getRange? == some identRange
      | throw "warned identifier is absent from its binder"
    let (start, stop) ← if let some next := identifiers[index + 1]? then
      let some nextRange := next.getRange? | throw "next binder identifier has no source range"
      pure (identRange.start, nextRange.start)
    else
      let some previous := identifiers[index - 1]? | throw "internal grouped-binder error"
      let some previousRange := previous.getRange? | throw "previous binder identifier has no source range"
      pure (previousRange.stop, identRange.stop)
    pure { start, stop, line := (fileMap.toPosition identRange.start).line }

private def positionalBinderRemovalEdit (source : String) (fileMap : FileMap)
    (ident : Syntax) : Except String Edit := do
  let some range := ident.getRange? | throw "positional binder has no source range"
  let stop := Id.run do
    let mut p := range.stop
    while !p.atEnd source do
      let next := p.next source
      let char := String.Pos.Raw.extract source p next
      if char == " " || char == "\t" then p := next else break
    return p
  pure { start := range.start, stop, line := (fileMap.toPosition range.start).line }

private partial def explicitBinderIndexAt (pos : String.Pos.Raw) (stx : Syntax)
    (count : Nat := 0) : Option Nat × Nat := Id.run do
  let mut count := count
  if stx.isOfKind ``Lean.Parser.Term.explicitBinder then
    for child in binderIdentifiers stx do
      if child.isIdent then
        if let some range := child.getRange? then
          if range.start <= pos && pos < range.stop then return (some count, count)
        count := count + 1
    return (none, count)
  for child in stx.getArgs do
    let (found?, nextCount) := explicitBinderIndexAt pos child count
    if found?.isSome then return (found?, nextCount)
    count := nextCount
  return (none, count)

private def declarationAtPosition? (ilean : Ilean) (pos : Lsp.Position) : Option String := Id.run do
  let mut best : Option (String × Nat) := none
  for (name, info) in ilean.decls do
    let range := info.range
    if range.start <= pos && pos <= range.end then
      let span := range.end.line - range.start.line
      if best.all fun previous => span <= previous.2 then best := some (name, span)
  return best.map (·.1)

private def editForSite (fileMap : FileMap) (site : ReferenceSite)
    (commands : Array Syntax) (argIndex : Nat) (source : String) : Except String Edit := do
  let some app := enclosingApp fileMap site commands
    | throw s!"line {site.range.start.line + 1}: the use is not the function of an application"
  let some args := appArgs app
    | throw s!"line {site.range.start.line + 1}: unsupported application syntax"
  let some target := args[argIndex]?
    | throw s!"line {site.range.start.line + 1}: application has only {args.size} explicit argument(s)"
  let some targetRange := target.getRange?
    | throw s!"line {site.range.start.line + 1}: argument has no original source range"
  -- The SOLE argument is a different edit from any other: what is left is not an application at
  -- all but the bare function, so the span runs from the end of the function, and the parentheses
  -- that existed only to hold the application go with it.  This is the shape a parameter takes
  -- when it becomes implicit — `Δ n` becomes `Δ`, `(Δ n)` becomes `Δ`.
  if argIndex == 0 && args.size == 1 then
    let some fn := app.getArgs[0]?
      | throw s!"line {site.range.start.line + 1}: application has no function part"
    let some fnRange := fn.getRange?
      | throw s!"line {site.range.start.line + 1}: function part has no source range"
    let fnText := String.Pos.Raw.extract source fnRange.start fnRange.stop
    match enclosingParen fileMap site commands app with
    | some paren =>
      let some parenRange := paren.getRange?
        | throw s!"line {site.range.start.line + 1}: parenthesis has no source range"
      return { start := parenRange.start, stop := parenRange.stop,
               line := site.range.start.line + 1, replacement := fnText }
    | none =>
      return { start := fnRange.stop, stop := targetRange.stop,
               line := site.range.start.line + 1 }
  let start ← if argIndex > 0 then
      let some previous := args[argIndex - 1]?
        | throw "internal argument-index error"
      let some previousRange := previous.getRange?
        | throw s!"line {site.range.start.line + 1}: preceding argument has no source range"
      pure previousRange.stop
    else if let some next := args[1]? then
      let some _ := next.getRange?
        | throw s!"line {site.range.start.line + 1}: following argument has no source range"
      pure targetRange.start
    else
      throw s!"line {site.range.start.line + 1}: refusing to remove the application's sole argument"
  let stop ← if argIndex == 0 then
      let some next := args[1]? | throw "internal argument-index error"
      let some nextRange := next.getRange? | throw "internal source-range error"
      pure nextRange.start
    else pure targetRange.stop
  pure { start, stop, line := site.range.start.line + 1 }

private def unusedVariableEdits (source : String) (fileMap : FileMap) (commands : Array Syntax)
    (ilean? : Option Ilean) (moduleName binderName : String) (warningPos : Position)
    (tryRemoval := false) : Except String (Array Edit) := do
  let pos := fileMap.ofPosition warningPos
  let some (ident, parents) := commands.findSome? (syntaxAt pos)
    | throw "unused warning has no original syntax node"
  unless ident.isIdent && ident.getId.toString == binderName do
    throw s!"unused warning does not point at binder `{binderName}`"
  -- Safe default: prefix the flagged identifier with `_`.  A name beginning with `_` is exempt from
  -- the unused-variable linter, so this one edit silences the warning for every binder kind — a
  -- top-level parameter, a nested `fun`/`let` binder, or a tactic/pattern binder — while keeping the
  -- original name for documentation.  The linter fires only when the binder has zero references, so
  -- renaming it is always type-correct, and it rewrites no call site, so no `.ilean` data is needed.
  let some range := ident.getRange? | throw "unused binder identifier has no source range"
  -- The safe edit itself, shared by every branch that falls back to it rather than removing.
  let underscored : Array Edit :=
    #[{ start := range.start, stop := range.stop, line := warningPos.line, replacement := "_" }]
  if !tryRemoval then
    return #[{ start := range.start, stop := range.start, line := warningPos.line, replacement := "_" }]
  let binder? := parents.find? fun parent =>
    parent.isOfKind ``Lean.Parser.Term.explicitBinder ||
    parent.isOfKind ``Lean.Parser.Term.implicitBinder ||
    parent.isOfKind ``Lean.Parser.Term.instBinder
  let some binder := binder? | do
    if tryRemoval then return #[← positionalBinderRemovalEdit source fileMap ident]
    return underscored
  let isTopLevelParameter :=
    parents.any (·.isOfKind ``Lean.Parser.Command.declSig) &&
      !parents.any (·.isOfKind ``Lean.Parser.Term.forall)
  unless isTopLevelParameter do
    if tryRemoval then return #[← binderEditAt source fileMap binder ident]
    return underscored
  let binderRemoval ← binderEditAt source fileMap binder ident
  unless binder.isOfKind ``Lean.Parser.Term.explicitBinder do return #[binderRemoval]
  let some declaration := parents.find? (·.isOfKind ``Lean.Parser.Command.declaration)
    | throw "explicit unused binder is not inside a declaration"
  let (some argumentIndex, _) := explicitBinderIndexAt pos declaration | return underscored
  let some ilean := ilean?
    | throw "binder removal needs semantic reference data (.ilean); rebuild the module first"
  let some declName := declarationAtPosition? ilean (fileMap.leanPosToLspPos warningPos)
    | throw "cannot resolve the enclosing declaration name"
  let mut edits := #[binderRemoval]
  for site in usageSitesIn ilean.references moduleName declName do
    edits := edits.push (← editForSite fileMap site commands argumentIndex source)
  pure edits

private def unusedBinderName? (message : String) : Option String := do
  guard (message.contains "unused variable `")
  (message.splitOn "`")[1]?

private def applyEdits (source : String) (edits : Array Edit) : String :=
  let edits := edits.qsort fun a b => b.start.byteIdx < a.start.byteIdx
  edits.foldl (init := source) fun text edit =>
    String.Pos.Raw.extract text 0 edit.start ++ edit.replacement ++
      String.Pos.Raw.extract text edit.stop text.rawEndPos

private def independentEdits (edits : Array Edit) : Array Edit × Nat := Id.run do
  let ordered := edits.qsort fun a b =>
    a.start.byteIdx < b.start.byteIdx ||
      (a.start.byteIdx == b.start.byteIdx && a.stop.byteIdx < b.stop.byteIdx)
  let mut accepted := #[]
  let mut deferred := 0
  for edit in ordered do
    if accepted.any fun prior =>
        edit.start == prior.start && edit.stop == prior.stop &&
          edit.replacement == prior.replacement then
      continue
    else if accepted.any fun prior => edit.start < prior.stop && prior.start < edit.stop then
      deferred := deferred + 1
    else
      accepted := accepted.push edit
  return (accepted, deferred)

/-- Ordinary glob semantics: `*` stays inside one path segment, `**` crosses separators.  The
    distinction is what lets a pattern name a directory without swallowing its subdirectories —
    `Freyd/*.lean` is the 226 section files, `Freyd/**.lean` those plus the six deliberately
    un-imported `Freyd/tool` modules, which have no `.olean` and cannot be elaborated at all. -/
private def globMatches (pattern value : String) : Bool :=
  go pattern.toList value.toList
where
  go : List Char → List Char → Bool
    | [], [] => true
    | [], _ => false
    | '*' :: '*' :: ps, cs => go ps cs || match cs with | [] => false | _ :: cs => go ('*' :: '*' :: ps) cs
    | '*' :: ps, cs => go ps cs || match cs with
      | [] => false
      | c :: cs => c != '/' && go ('*' :: ps) cs
    | '?' :: ps, c :: cs => c != '/' && go ps cs
    | '?' :: _, [] => false
    | p :: ps, c :: cs => p == c && go ps cs
    | _ :: _, [] => false

/-- The module path `lake env` would give, for a run outside it: the target repository's own build
    and each of its packages', read from the `.lake` of the current directory. -/
private def targetSearchPath : IO SearchPath := do
  if (← IO.getEnv "LEAN_PATH").isSome then return []
  let root := (← IO.currentDir) / ".lake"
  let pkgs := root / "packages"
  let deps ← if ← pkgs.isDir then (← pkgs.readDir).toList.mapM fun e => pure (e.path / ".lake" / "build" / "lib" / "lean")
    else pure []
  return (root / "build" / "lib" / "lean") :: deps

private partial def leanFilesUnder (dir : System.FilePath) : IO (Array String) := do
  let mut files := #[]
  for entry in ← dir.readDir do
    if entry.fileName.startsWith "." then
      continue  -- skip .lake, .git, .claude, … : build artefacts and VCS never hold source we edit
    if ← entry.path.isDir then
      files := files ++ (← leanFilesUnder entry.path)
    else if entry.path.extension == some "lean" then
      files := files.push entry.path.toString
  pure files


/-- Paths under `dir` whose name ends in `suffix`.  Separate from `leanFilesUnder`, which skips
    dot-directories on purpose: this one has to walk INSIDE `.lake` to see build artefacts. -/
private partial def filesEndingIn (dir : System.FilePath) (suffix : String) : IO (Array String) := do
  let mut out := #[]
  for entry in ← dir.readDir do
    if ← entry.path.isDir then out := out ++ (← filesEndingIn entry.path suffix)
    else if entry.fileName.endsWith suffix then out := out.push entry.path.toString
  return out

/-- Whether a source is on the module system.  The keyword stands alone on its own line above the
    imports, so the line test is exact — and it is the same question three callers ask: the pass
    refusing a file it already converted, the same pass refusing to convert a file whose import is
    not converted yet, and the artefact check deciding whether split `.olean` parts belong to it. -/
private def sourceIsModule (source : String) : Bool :=
  (source.splitOn "\n").any (·.trimAsciiStart.toString.startsWith "module")

/-- Repository-relative `.lean` paths matching `pattern` — the one file selector, `--in`.  A pattern
    with no metacharacter matches exactly one path, so naming a single file and naming a glob are
    the same operation, and there is no second spelling of either.

    Reports and returns empty if none match, so every command shares one selection rule and message.

    `mentioning` is the set of texts an edit must rewrite — a declaration's short name, a notation
    token.  A file whose source contains none of them cannot yield a single edit, so scanning it is
    pure waste, and scanning is the ENTIRE cost of a glob run: one file is a full Lean elaboration,
    0.2 s to 5 s.  Measured on this repository: `mono_comp` occurs in 8 of 500 files, so the filter
    is what turns a repository-wide rename from minutes into seconds.  Plain substring containment,
    not identifier matching, on purpose — it also covers notation tokens, and being too generous only
    costs a scan that finds nothing, while being too clever would drop a real edit. -/
private def selectedFiles (pattern : String) (mentioning : Array String := #[]) :
    IO (Array String) := do
  let files ← leanFilesUnder "."
  -- `*` crosses `/`, so a single pattern cannot name two directories, and a batch that must be
  -- closed under imports rarely fits inside one.  Commas union several patterns; no path holds one.
  let all := (pattern.splitOn ",").map (·.trimAscii.toString)
  -- A `!` pattern subtracts. `Freyd/*.lean,!Freyd/S1_573_PrimRec.lean` is the batch minus one file,
  -- which enumerating the other 217 by hand is not: the exclusion says WHICH file is special and why
  -- a reader should look there, and it survives the next file added to the directory.
  let (excluded, patterns) := all.partition (·.startsWith "!")
  let excludes := excluded.map (·.drop 1 |>.toString)
  let inPattern := files.map (fun path => if path.startsWith "./" then (path.drop 2).toString else path)
    |>.filter fun path =>
      -- Lake's package configuration is no module of the package: it is elaborated by Lake alone.
      path != "lakefile.lean" && patterns.any (globMatches · path) && !excludes.any (globMatches · path)
  let mentions (path : String) : IO Bool := do
    if mentioning.isEmpty then return true
    let source ← IO.FS.readFile path
    return mentioning.any (fun token => source.contains token)
  let wanted := String.intercalate ", " (mentioning.toList.map fun token => s!"`{token}`")
  -- A nested package's file would elaborate against THIS package's search path and fail on its own
  -- imports (`unknown module prefix`); it is named with the command that reaches it instead.
  let repo ← Db.locate
  let packages ← nestedPackages repo.root
  let pkgOf (path : String) := packageOf packages (repo.fromHere path)
  let (matched, foreign) := inPattern.partition (pkgOf · == repo.pkg)
  for pkg in packages do
    let mut theirs := #[]
    for path in foreign do
      -- Named outright, a nested file is reported whatever it mentions: the caller meant that package.
      if pkgOf path == some pkg && (matched.isEmpty || (← mentions path)) then
        theirs := theirs.push path
    unless theirs.isEmpty do
      IO.eprintln s!"{theirs.size} file(s) matching `{pattern}`{if mentioning.isEmpty || matched.isEmpty then "" else s!" that mention {wanted}"} \
        are in the nested lake package `{pkg}`, which has its own lakefile and `.lake`; this run skips \
        them. Run `lean-refactor -C {pkg} …` for those (e.g. {theirs[0]!})"
  if matched.isEmpty then
    IO.eprintln s!"`--in {pattern}` matched no Lean file of this package"
    return matched
  if mentioning.isEmpty then return matched
  let mut selected := #[]
  for path in matched do
    if ← mentions path then selected := selected.push path
  if selected.isEmpty then
    IO.eprintln s!"no file matching `{pattern}` mentions {wanted}"
  else if selected.size < matched.size then
    IO.println s!"scanning {selected.size} of {matched.size} file(s) matching `{pattern}`; the rest do not mention {wanted}"
  return selected

/-- Print `context` before the error and give back `none`, so the caller keeps the exit code:
    `let some x ← okOr s!"{path}: " e | return 1`. -/
private def okOr {α : Type} (context : String) : Except String α → IO (Option α)
  | .ok value => pure (some value)
  | .error message => do IO.eprintln s!"{context}{message}"; pure none

private def parseWarningSelector (selector : String) : Except String WarningSelector := do
  let parts := selector.splitOn ":"
  match parts.reverse with
  | column :: line :: restRev =>
      if let some lineNum := line.toNat? then
        let some columnNum := column.toNat?
          | throw s!"invalid warning column in selector: {selector}"
        if lineNum == 0 || columnNum == 0 then throw "warning positions are 1-based"
        pure { path := (String.intercalate ":" restRev.reverse), line? := some lineNum, column? := some columnNum }
      else pure { path := selector }
  | _ => pure { path := selector }

private def tryThisEdits (frontend : Elab.Frontend.State) (fileMap : FileMap) : Array Edit :=
  frontend.commandState.infoState.trees.toArray.foldl (init := #[]) fun edits tree =>
    tree.foldInfo (init := edits) fun _ info edits => Id.run do
      let .ofCustomInfo { value, .. } := info | return edits
      let some hint := value.get? Meta.Tactic.TryThis.TryThisInfo | return edits
      let start := fileMap.lspPosToUtf8Pos hint.edit.range.start
      let stop := fileMap.lspPosToUtf8Pos hint.edit.range.end
      return edits.push { start := start, stop := stop, line := hint.edit.range.start.line + 1, replacement := hint.edit.newText }

private partial def messageHintEdits (data : MessageData) (fileMap : FileMap) : IO (Array Edit) := do
  match data with
  | .ofWidget widget fallback =>
      let (props, _) := widget.props {}
      let fromWidget := match fromJson? props with
        | .ok (hint : HintWidgetProps) =>
            let start := fileMap.lspPosToUtf8Pos hint.range.start
            let stop := fileMap.lspPosToUtf8Pos hint.range.end
            #[{ start := start, stop := stop, line := hint.range.start.line + 1, replacement := hint.suggestion }]
        | .error _ => #[]
      pure (fromWidget ++ (← messageHintEdits fallback fileMap))
  | .withContext _ data | .withNamingContext _ data | .nest _ data | .group data |
      .tagged _ data => messageHintEdits data fileMap
  | .compose left right =>
      pure ((← messageHintEdits left fileMap) ++ (← messageHintEdits right fileMap))
  | .trace _ data children =>
      let mut edits ← messageHintEdits data fileMap
      for child in children do edits := edits ++ (← messageHintEdits child fileMap)
      pure edits
  | _ => pure #[]

/-- The options the module's build runs under (lakefile `leanOptions`, e.g. `relaxedAutoImplicit`),
    from the setup of `env`'s main module: `frontendOf` elaborates under them, so a re-elaboration
    under `{}` reports errors the build does not (and the reverse). -/
private def moduleOptions (env : Environment) (path : String) : IO Options :=
  return (← Elaborate.setupOf path env.mainModule).options.toOptions

/-- Re-elaborate `source` (against the already-imported `env`) and return its errors.  Used to reject
    an edit that would break the build — chiefly an unused-variable *false positive* (a binder the
    linter flags yet a `letI`/`haveI` body actually uses) or a parameter referenced by name at a call
    site.  This is a single in-process elaboration, far cheaper than a `lake build`. -/
private def elaborationErrors (env : Environment) (path source : String) :
    IO (Array (Position × String)) := do
  let ctx := Parser.mkInputContext source path
  let (_, parserState, headerMessages) ← Parser.parseHeader ctx
  let errorsOf (log : MessageLog) : IO (Array (Position × String)) :=
    (log.toList.filter (·.severity == .error)).toArray.mapM fun m => return (m.pos, ← m.toString)
  if headerMessages.hasErrors then return ← errorsOf headerMessages
  let frontend ← Elab.IO.processCommands ctx parserState (Elab.Command.mkState env {} (← moduleOptions env path))
  errorsOf frontend.commandState.messages

/-- `source` elaborated against `env` with no options, as `elaborationErrors` elaborates it, kept
    whole.  With `old?`, such an elaboration of another text, the commands before the first byte
    the texts differ in are reused instead of elaborated again: the language server's reuse. -/
private def elaborateReusing (env : Environment) (path source : String)
    (old? : Option Elab.IncrementalState := none) : IO (Except MessageLog Elab.IncrementalState) := do
  let ctx := Parser.mkInputContext source path
  let (_, parserState, headerMessages) ← Parser.parseHeader ctx
  if headerMessages.hasErrors then return .error headerMessages
  return .ok (← Elab.IO.processCommandsIncrementally ctx parserState (Elab.Command.mkState env {} {}) old?)

/-- A progress line on stderr, flushed now: a staging that runs for minutes otherwise says nothing. -/
private def progress (line : String) : IO Unit := do
  let e ← IO.getStderr; e.putStrLn line; e.flush

private def elaboratesCleanly (env : Environment) (path source : String) : IO Bool := do
  return (← elaborationErrors env path source).isEmpty

/-- Keep the largest prefix-safe subset of `edits` whose combined application still elaborates.
    Fast path: if applying them all elaborates cleanly, keep them all (one extra elaboration).  Only
    when that fails do we add edits one at a time, re-checking, so a single breaking edit (a linter
    false positive, a name-referenced parameter) is dropped without discarding the file's safe fixes. -/
private def verifiedEdits (env : Environment) (path source : String) (edits : Array Edit) :
    IO (Array Edit) := do
  if edits.isEmpty then return edits
  if ← elaboratesCleanly env path (applyEdits source edits) then return edits
  let mut kept := #[]
  for edit in edits do
    let candidate := kept.push edit
    if ← elaboratesCleanly env path (applyEdits source candidate) then kept := candidate
  pure kept

/-- `cap <args>`, the installed command found on `PATH` like any other.  A spawn that cannot exec
    comes back as a failed `Output`, not an exception, so a failure with no `cap` on `PATH` gets the
    fix appended and every caller's restore-and-report path still runs. -/
private def capped (args : Array String) : IO IO.Process.Output := do
  let o ← IO.Process.output { cmd := "cap", args }
  if o.exitCode == 0 then return o
  let path := System.SearchPath.parse ((← IO.getEnv "PATH").getD "")
  if ← path.anyM fun d => (d / "cap").pathExists then return o
  return { o with stderr := o.stderr ++ s!"`cap` is not on PATH ({path}); cc-guard's `make install` puts it in \
    ~/.local/bin, add that directory to PATH\n" }

/-- Elaborating ONE file has to load the precompiled dynlibs and plugins its imports need itself:
    `lake build` passes them, `lake env lean <file>` does not, so every `@[extern]` in the cone fails
    as "could not find native implementation of external declaration".  They come from the setup lake
    wrote at the module's last build, because a dependency package's libraries (a nested package's
    `require`) live in THAT package's `.lake`, which no listing of this one's finds. -/
private def leanArgs (path : String) : IO (Array String) := do
  let mainModule := (← moduleNameOfPath path).toName
  let setup ← Elaborate.setupOf path mainModule
  let flags := setup.dynlibs.map (s!"--load-dynlib={·}") ++ setup.plugins.map (s!"--plugin={·.path}")
  pure (#["lake", "env", "lean"] ++ flags ++ #[path])

/-- The check every transactional refactor is measured against.  NO TARGET is named on purpose: the
    package has four lib roots (`Freyd`, `AOP`, `leet`, `rel`) plus `diag`, and `lake build Freyd`
    builds one of them — a rename that broke `diag` was reported as "build passed". -/
private def repositoryBuild : IO IO.Process.Output := do
  capped #["lake", "build"]

/-- Put a rejected edit's build artefacts back with its source.  `lake build` writes the `.olean` of
    every file it compiled BEFORE the one that failed, so restoring the source alone leaves a tree
    whose artefacts describe the rejected edit: the next `index` then reports declarations that do
    not exist and misses ones that do, and the command after that fails on a phantom repository. -/
private def restoreAfterBuild (path source : String) : IO Unit := do
  IO.FS.writeFile path source
  discard repositoryBuild

/-- The transaction every single-file operation ends with: write `updated`, keep it only if the file
    elaborates and the capped repository build passes.  `action` names the edit in every message. -/
private def gatedWrite (path source updated action : String) : IO UInt32 := do
  IO.FS.writeFile path updated
  let check ← capped (← leanArgs path)
  unless check.exitCode == 0 do
    IO.FS.writeFile path source
    unless check.stdout.isEmpty do IO.eprintln check.stdout
    unless check.stderr.isEmpty do IO.eprintln check.stderr
    IO.eprintln s!"{path}: the source after {action} does not elaborate; restored"
    return 1
  IO.println s!"verifying the capped repository build after {action}..."
  let build ← repositoryBuild
  if build.exitCode == 0 then
    IO.println s!"whole-repository build passed after {action}"
    return 0
  restoreAfterBuild path source
  unless build.stdout.isEmpty do IO.eprintln build.stdout
  unless build.stderr.isEmpty do IO.eprintln build.stderr
  IO.eprintln s!"whole-repository build failed after {action}; restored"
  return 1

/-! ## Renaming a module

A module rename changes a module's repository-relative filename and every Lean `import` that names
it; `renameModules`, beside `renameAll`, does a whole group as one transaction. -/

private def modulePath (moduleName : String) : Except String String := do
  if moduleName.isEmpty then throw "module name must not be empty"
  let parts := moduleName.splitOn "."
  unless parts.all fun part => !part.isEmpty do
    throw s!"invalid module name: {moduleName}"
  pure <| moduleName.replace "." "/" ++ ".lean"

/-! ## Moving a declaration between files

The dedup report (`scripts/dep_dup.py`) flags duplicate groups where no member is importable from all
the others: collapsing those needs the survivor RELOCATED to a module every caller already imports.
That is the one edit the subcommands above cannot express, and the one the skill calls the riskiest
to do by hand, so it is mechanised here: cut the declaration with its docstring, splice it into the
target namespace selected by `move` or explicit `--into`, and refuse the edit unless BOTH files
still elaborate. -/

/-- Distinct files whose `Environment` this process has built.  Re-elaborating the SAME file is
    routine — `verifiedEdits` does it once per candidate edit — so only distinct paths are counted. -/
initialize elaboratedFiles : IO.Ref (Array String) ← IO.mkRef #[]

/-- `move` legitimately elaborates two files (the source and the target).  Nothing legitimately
    elaborates more, so this cap bounds a process to a constant number of environments. -/
private def maxElaboratedFiles : Nat := 2

/-- Record that `path`'s environment is about to be built; refuse once the cap is reached.

    An `Environment` is retained for as long as anything derived from it lives, so a loop that
    elaborates file after file IN-PROCESS accumulates one per file: `rename --glob 'Freyd/*.lean'`
    reached 18.3 GB resident of 30 GB and was OOM-killed by the kernel twenty minutes in, taking a
    running agent down with it.  `forkPerFile` is the cure, but a convention cannot enforce itself —
    the next in-process loop would reintroduce the leak silently and fail the same slow way.  So the
    bound is CHECKED, here, at the one operation that costs the memory, and a violation fails on the
    third file with the fix named in the message. -/
private def claimElaboration (path : String) : IO Unit := do
  -- One appended line per elaboration, across every forked child: the gate that the index path
  -- elaborates nothing reads this file, since a child's own count dies with the child.
  if let some log ← IO.getEnv "LEAN_REFACTOR_ELAB_LOG" then
    (← IO.FS.Handle.mk log .append).putStrLn path
  let claimed ← elaboratedFiles.get
  if claimed.contains path then return
  if claimed.size ≥ maxElaboratedFiles then
    throw <| IO.userError <|
      s!"lean-refactor: refusing to build a {claimed.size + 1}th file environment in one process " ++
      s!"({path}; already elaborated {claimed}).  Each one is retained, so looping over files " ++
      "in-process accumulates them and runs the machine out of memory.  Drive the loop with " ++
      "`forkPerFile` instead — one child process per file."
  elaboratedFiles.set (claimed.push path)

/-- Source text, file map and command syntax of `path`.  Lean's parser is extensible, so a file
    using custom notation cannot be parsed without the environment its imports build — hence a full
    elaboration rather than a bare parse. -/
private def elaborateFile (path : String) : IO (String × FileMap × Array Syntax × Environment) := do
  claimElaboration path
  let moduleName ← moduleNameOfPath path
  let source ← IO.FS.readFile path
  let (ctx, _, frontend) ← match ← Elaborate.frontendOf path source (parseName moduleName) with
    | .ok result => pure result
    | .error e =>
        for msg in e.messages.toList do IO.eprintln (← msg.toString)
        throw <| IO.userError s!"{path}: imports failed to elaborate"
  pure (source, ctx.fileMap, frontend.commands, frontend.commandState.env)

/-- The environment the imports of candidate `source` text build from their `.olean`s; `none` once the
    header does not parse or an import does not load, each message printed on stderr naming the file. -/
private def importsEnv? (path source : String) : IO (Option Environment) := do
  claimElaboration path
  -- not left to an earlier `scanFile`: a rename staged from the index rows elaborates nothing before this
  initSearchPath (← findSysroot) (← targetSearchPath)
  let ctx := Parser.mkInputContext source path
  let (header, _, messages) ← Parser.parseHeader ctx
  let report (what : String) (log : MessageLog) : IO (Option Environment) := do
    for m in log.toList.filter (·.severity == .error) do IO.eprintln s!"{path}: {what}: {← m.toString}"
    return none
  if messages.hasErrors then return ← report "header does not parse" messages
  let moduleName := (← moduleNameOf? path).toOption.getD path
  let (env, messages, _) ← Elaborate.headerEnv path header messages ctx (parseName moduleName)
  if messages.hasErrors then return ← report "imports do not load" messages
  return some env

/-- Re-elaborate a whole file (imports included) from candidate `source` text.  Every refusal prints
    its cause on stderr, naming the file: a bare "does not elaborate" hides which message decided. -/
private def fileElaboratesCleanly (path source : String) : IO Bool := do
  let some env ← importsEnv? path source | return false
  let errors ← elaborationErrors env path source
  for (_, e) in errors do IO.eprintln s!"{path}: {e}"
  return errors.isEmpty

/-- Namespace in force after `cmd`, given the namespace before it and the stack of enclosing scopes.
    `section` is tracked too: it consumes an `end`, so ignoring it would pop the wrong scope. -/
private def scopeStep (state : Name × List Name) (cmd : Syntax) : Name × List Name :=
  let (ns, saved) := state
  if cmd.isOfKind ``Lean.Parser.Command.namespace then
    match cmd.getArgs[1]? with
    | some ident => (ns ++ ident.getId, ns :: saved)
    | none => state
  else if cmd.isOfKind ``Lean.Parser.Command.section then (ns, ns :: saved)
  else if cmd.isOfKind ``Lean.Parser.Command.end then
    match saved with
    | previous :: rest => (previous, rest)
    | [] => state
  else state

/-- The name a `declaration` command introduces, relative to its enclosing namespace. -/
private partial def declIdName? (stx : Syntax) : Option Name :=
  if stx.isOfKind ``Lean.Parser.Command.declId then stx.getArgs[0]?.map (·.getId)
  else stx.getArgs.findSome? declIdName?

/-- Extend a declaration's range to whole lines, absorbing the blank line that follows it, so a cut
    leaves neither a half-line nor a widening run of blanks. -/
private def wholeLines (source : String) (range : Lean.Syntax.Range) : String.Pos.Raw × String.Pos.Raw :=
  let start := Id.run do
    let mut p := range.start
    while p.byteIdx > 0 do
      let previous := p.unoffsetBy ⟨1⟩
      if String.Pos.Raw.extract source previous p == "\n" then break else p := previous
    return p
  let stop := Id.run do
    let mut p := range.stop
    let mut newlines := 0
    while !p.atEnd source && newlines < 2 do
      let next := p.next source
      let char := String.Pos.Raw.extract source p next
      if char == "\n" then newlines := newlines + 1
      else if char != " " && char != "\t" then break
      p := next
    return p
  (start, stop)

/-- Locate `declName` in `commands`: its cut range and the namespace open around it. -/
private def declarationSite (source : String) (commands : Array Syntax) (declName : String) :
    Except String ((String.Pos.Raw × String.Pos.Raw) × Name) := Id.run do
  let wanted := parseName declName
  let mut state := (Name.anonymous, ([] : List Name))
  for cmd in commands do
    -- Command wrappers such as `omit [...] in` contain the declaration syntax rather than being
    -- `Command.declaration` themselves.  Search recursively and retain the wrapper's range so
    -- structural operations move the binder-control command together with its declaration.
    if let some short := declIdName? cmd then
      if state.1 ++ short == wanted then
        let some range := cmd.getRange? | return .error s!"`{declName}` has no source range"
        return .ok (wholeLines source range, state.1)
    state := scopeStep state cmd
  return .error s!"no declaration named `{declName}` in this file"

/-- Locate the parsed command that introduces `declName`. -/
private def declarationSyntax (commands : Array Syntax) (declName : String) :
    Except String Syntax := Id.run do
  let wanted := parseName declName
  let mut state := (Name.anonymous, ([] : List Name))
  for cmd in commands do
    if let some short := declIdName? cmd then
      if state.1 ++ short == wanted then return .ok cmd
    state := scopeStep state cmd
  return .error s!"no declaration named `{declName}` in this file"

private partial def firstSyntaxOfKind? (kind : SyntaxNodeKind) (stx : Syntax) : Option Syntax :=
  if stx.isOfKind kind then some stx
  else stx.getArgs.findSome? (firstSyntaxOfKind? kind)

private partial def syntaxHasIdent (name : String) (stx : Syntax) : Bool :=
  (stx.isIdent && stx.getId.toString == name) ||
    stx.getArgs.any (syntaxHasIdent name)

/-- The edit that replaces `declName`'s parsed term after `:=` (`body`) or its whole command. -/
private def replacementEdit (path source : String) (fileMap : FileMap) (commands : Array Syntax)
    (body : Bool) (declName replacement : String) : Except String Edit := do
  unless body do
    let ((start, stop), _) ← (declarationSite source commands declName).mapError (s!"{path}: " ++ ·)
    -- the command's range runs on to the next command, so the blank lines that separate the two
    -- are part of it: they are kept, or every replaced declaration ran into the one after it
    let old := String.Pos.Raw.extract source start stop
    let gap := old.drop (old.trimAsciiEnd.toString.length)
    return { start, stop, line := (fileMap.toPosition start).line + 1,
             replacement := replacement.trimAscii.toString ++ gap.toString }
  let declaration ← (declarationSyntax commands declName).mapError (s!"{path}: " ++ ·)
  let some declVal := firstSyntaxOfKind? ``Lean.Parser.Command.declValSimple declaration
    | throw s!"{path}: `{declName}` has no simple `:=` body"
  let some term := declVal.getArgs[1]?
    | throw s!"{path}: `{declName}` has a malformed simple body"
  let some range := term.getRange?
    | throw s!"{path}: `{declName}` body has no source range"
  return { start := range.start, stop := range.stop,
           line := (fileMap.toPosition range.start).line + 1, replacement }

/-- Replace declarations of one file, each its whole command or (`body`) only the parsed term after
    `:=`.  Several pairs are one transaction: every replacement is applied to the one elaboration of
    the file and the result is gated once, so a change that spans declarations -- a helper and its
    callers -- costs one repository build and lands or is restored whole.  Preview by default. -/
private def replaceDeclarations (path : String) (pairs : Array (String × String)) (body : Bool)
    (apply : Bool) : IO UInt32 := do
  initSearchPath (← findSysroot) (← targetSearchPath)
  let (source, fileMap, commands, _) ← elaborateFile path
  let what := if body then "body of " else "declaration "
  let mut edits := #[]
  for (declName, replacement) in pairs do
    match replacementEdit path source fileMap commands body declName replacement with
    | .error message => IO.eprintln message; return 1
    | .ok edit =>
        IO.println s!"replace {what}`{declName}` in {path} (line {edit.line})"
        edits := edits.push edit
  unless apply do
    IO.println "preview only; pass --apply to write"
    return 0
  let names := ", ".intercalate (pairs.map (s!"`{·.1}`")).toList
  gatedWrite path source (applyEdits source edits) s!"replacing the {what}{names}"

/-- Remove one complete parsed declaration command. Preview by default; on application, restore the
    source if either the edited file or the capped repository build fails. -/
private def removeDeclaration (path declName : String) (apply : Bool) : IO UInt32 := do
  initSearchPath (← findSysroot) (← targetSearchPath)
  let (source, _, commands, _) ← elaborateFile path
  let some ((start, stop), _) ← okOr s!"{path}: " (declarationSite source commands declName) | return 1
  let edit : Edit := { start, stop, line := 0, replacement := "" }
  let updated := applyEdits source #[edit]
  IO.println s!"remove declaration `{declName}` from {path}"
  unless apply do
    IO.println "preview only; pass --apply to write"
    return 0
  gatedWrite path source updated s!"removing declaration `{declName}`"

/-- Locate a named `section` command and the namespace in force immediately before it. -/
private def sectionSite (source : String) (commands : Array Syntax) (sectionName : String) :
    Except String ((String.Pos.Raw × String.Pos.Raw) × Name) := Id.run do
  let mut state := (Name.anonymous, ([] : List Name))
  for cmd in commands do
    if cmd.isOfKind ``Lean.Parser.Command.section then
      if syntaxHasIdent sectionName cmd then
        let some range := cmd.getRange?
          | return .error s!"section `{sectionName}` has no source range"
        return .ok (wholeLines source range, state.1)
    state := scopeStep state cmd
  return .error s!"no section named `{sectionName}` in this file"

/-- Move a declaration within its file to immediately before an ANCHOR in the same namespace: either
    another declaration or a named `section`.  Which one the anchor is, is asked of the file rather
    than of the caller — a `section` name is not a declaration name, so a hit in the section table
    settles it.

    Both boundaries come from parsed command syntax; preview and rollback follow the same
    transaction contract as the other structural operations. -/
private def relocateDeclarationBefore (path declName anchorName : String) (apply : Bool) :
    IO UInt32 := do
  initSearchPath (← findSysroot) (← targetSearchPath)
  let (source, _, commands, _) ← elaborateFile path
  let some ((start, stop), ns) ← okOr s!"{path}: " (declarationSite source commands declName) | return 1
  let (anchorKind, (anchorStart, _), anchorNs) ← match sectionSite source commands anchorName with
    | .ok (range, ns) => pure ("section ", range, ns)
    | .error _ => match declarationSite source commands anchorName with
      | .ok (range, ns) => pure ("", range, ns)
      | .error message => IO.eprintln s!"{path}: {message}"; return 1
  unless ns == anchorNs do
    IO.eprintln s!"{path}: `{declName}` is in `{ns}`, but {anchorKind}`{anchorName}` is in `{anchorNs}`"
    return 1
  unless stop ≤ anchorStart || anchorStart < start do
    IO.eprintln s!"{path}: `{declName}` already contains or precedes `{anchorName}`"
    return 1
  let text := String.Pos.Raw.extract source start stop
  let updated := applyEdits source #[
    { start := start, stop := stop, line := 0 },
    { start := anchorStart, stop := anchorStart, line := 0, replacement := text }
  ]
  IO.println s!"relocate `{declName}` before {anchorKind}`{anchorName}` in {path}"
  unless apply do
    IO.println "preview only; pass --apply to write"
    return 0
  gatedWrite path source updated s!"relocating `{declName}`"

/-- Where to splice a declaration whose namespace is `ns`: after the LAST command of the target that
    sits in exactly that namespace, so the surrounding `namespace`/`end` already match and the
    arrival is in scope for nothing that precedes it.  `none` if the target never opens `ns`.

    Scope commands are skipped, not just tested: `end ns` is itself reached with `ns` still open, so
    counting it puts the declaration one line PAST the `end` — at the root namespace, where it
    elaborates perfectly well under the wrong name and only fails at its call sites. -/
private def insertionPoint? (commands : Array Syntax) (ns : Name) : Option String.Pos.Raw := Id.run do
  let mut state := (Name.anonymous, ([] : List Name))
  let mut best := none
  for cmd in commands do
    let isScope := cmd.isOfKind ``Lean.Parser.Command.namespace ||
      cmd.isOfKind ``Lean.Parser.Command.section || cmd.isOfKind ``Lean.Parser.Command.end
    if state.1 == ns && !isScope then
      if let some tail := cmd.getTailPos? then best := some tail
    else if state.1 == ns && cmd.isOfKind ``Lean.Parser.Command.end then
      -- An otherwise empty namespace still has a legal insertion point: immediately before its
      -- matching `end`.  Using the start (not tail) keeps the declaration inside the namespace.
      if let some start := cmd.getPos?.orElse fun _ => cmd.getRange?.map (·.start) then
        best := some start
    state := scopeStep state cmd
  return best

/-- A `private` declaration moved to another file is out of reach of every use it leaves behind in
    its own, so it arrives without the modifier: the first line of its header that starts with
    `private`, after any doc comment and attributes, loses it. -/
private def public_ (text : String) : String :=
  let lines := text.splitOn "\n"
  match lines.findIdx? (·.startsWith "private ") with
  | some i => "\n".intercalate (lines.set i ((lines[i]!.drop "private ".length).toString))
  | none => text

private def moveDeclaration (sourcePath declName targetPath : String) (apply : Bool)
    (omitBinders? : Option String := none) (targetNamespace? : Option String := none) : IO UInt32 := do
  initSearchPath (← findSysroot) (← targetSearchPath)
  let (source, _, sourceCommands, _) ← elaborateFile sourcePath
  let some ((start, stop), ns) ←
    okOr s!"{sourcePath}: " (declarationSite source sourceCommands declName) | return 1
  let declarationText := (String.Pos.Raw.extract source start stop).trimAscii.toString
  let declarationText := if sourcePath == targetPath then declarationText else public_ declarationText
  let text := match omitBinders? with
    | some binders => "omit " ++ binders ++ " in\n" ++ declarationText
    | none => declarationText
  let targetNs := targetNamespace?.map parseName |>.getD ns
  let (target, _, targetCommands, _) ← elaborateFile targetPath
  let some anchor := insertionPoint? targetCommands targetNs
    | IO.eprintln s!"{targetPath}: never opens namespace `{targetNs}`, so `{declName}` has nowhere to land"
      return 1
  let newSource := applyEdits source #[{ start, stop, line := 0 }]
  let newTarget := applyEdits target #[{ start := anchor, stop := anchor, line := 0,
                                         replacement := "\n\n" ++ text ++ "\n" }]
  IO.println s!"move `{declName}` ({text.length} bytes, namespace `{ns}` → `{targetNs}`)"
  IO.println s!"  from {sourcePath}  to {targetPath}"
  unless apply do IO.println "preview only; pass --apply to write"; return 0
  -- Not `gatedWrite`: two files are written and restored together, and the elaboration gate runs on
  -- the target, whose failure names a cause (missing `variable`s) the uniform message cannot.
  IO.FS.writeFile targetPath newTarget
  IO.FS.writeFile sourcePath newSource
  let restore : IO Unit := do
    IO.FS.writeFile targetPath target; IO.FS.writeFile sourcePath source
  -- The declaration may have leaned on `variable`s of the section it is leaving, or on dependencies
  -- the target cannot reach; both surface here, in one cheap elaboration, before any build.
  let targetCheck ← capped (← leanArgs targetPath)
  unless targetCheck.exitCode == 0 do
    restore
    unless targetCheck.stdout.isEmpty do IO.eprintln targetCheck.stdout
    unless targetCheck.stderr.isEmpty do IO.eprintln targetCheck.stderr
    IO.eprintln (s!"{targetPath} does not elaborate with `{declName}` added (it needs `variable`s " ++
      "or dependencies not available there); both files restored")
    return 1
  -- The SOURCE cannot be checked in-process: it now resolves the declaration through the target's
  -- `.olean`, which is still the pre-move one until the target is recompiled.  So the gate for that
  -- side is a real build, as for binder removal.
  IO.println "verifying the repository after the move..."
  let build ← repositoryBuild
  if build.exitCode == 0 then
    IO.println s!"whole-repository build passed; `{declName}` now lives in {targetPath}"
    return 0
  restore
  IO.eprintln build.stdout
  IO.eprintln s!"whole-repository build failed after moving `{declName}`; both files restored"
  return 1

/-- One declaration to rename, and what to rename it to. -/
private structure Rename where
  declName : String
  replacement : String

private def renameList (renames : Array Rename) : String :=
  String.intercalate ", " (renames.toList.map fun r => s!"`{r.declName}` to `{r.replacement}`")

/-- `<declaration> <replacement> <declaration> <replacement> …`.  Renames are taken as a BATCH
    because scanning is the whole cost: each pair used to mean another elaboration of every file in
    the glob, so `n` renames cost `n` full passes over the repository for one pass worth of work. -/
private def parseRenames : List String → Except String (Array Rename)
  | [] => .error "expected at least one <declaration> <replacement> pair"
  | args => go args #[]
where
  go : List String → Array Rename → Except String (Array Rename)
    | [], acc => .ok acc
    | [unpaired], _ =>
        .error s!"`{unpaired}` has no replacement; renames come in <declaration> <replacement> pairs"
    | declName :: replacement :: rest, acc => go rest (acc.push { declName, replacement })

/-- The batch as `parseRenames` reads it back, for handing it to a child process. -/
private def renameArgs (renames : Array Rename) : Array String := Id.run do
  let mut args := #[]
  for r in renames do args := args ++ #[r.declName, r.replacement]
  return args

/-- Take `--<name> <value>` out of an argument list, leaving the positional arguments alone.  Every
    value-taking flag is read this way, so a flag may sit anywhere the caller finds natural — the
    same freedom `--apply` has. -/
private def stripFlag (name : String) : List String → List String × Option String
  | arg :: value :: rest =>
      if arg == name then (rest, some value)
      else let (rest, found) := stripFlag name (value :: rest); (arg :: rest, found)
  | rest => (rest, none)

/-- Everything one elaboration of a file yields that a rename needs.  It is kept as a value so a
    BATCH of renames shares it: the elaboration costs seconds, deriving the sites costs nothing. -/
private structure ScannedFile where
  source : String
  fileMap : FileMap
  commands : Array Syntax
  /-- Constant AND local-variable references: a field's laws name it as a local bound at the field. -/
  references : Lsp.ModuleRefs
  trees : Array Elab.InfoTree
  /-- The env of the file's IMPORTS, not of the file itself — `elaboratesCleanly` re-elaborates the
      candidate text against it, which the file's own declarations in scope would make impossible. -/
  env : Environment
  /-- Each identifier in a reference slot that no `.ilean` reference starts at, its scope, and the
      constants it resolves to there (`resolvedAt`): read off the elaborated environment, or off
      the `rn_site` rows, which stored that very answer. -/
  unrecorded : Array (Syntax × Elab.CommandContextInfo × List Name)
  /-- The ranges of the patterns of every `match` the elaborator ran. -/
  patterns : Array Syntax.Range
  /-- The names some macro expansion binds a shadowing local for (`expansionShadowed`). -/
  shadowed : NameSet
  /-- Whether `s` is a token of the scope `c`, which `Name.toStringWithToken` must quote. -/
  isToken : Elab.CommandContextInfo → String → Bool

/-- The identifier a site's text is, read by the term parser, and whether it is `@`-explicit. -/
private def siteIdent? (env : Environment) (text : String) : Option (Bool × Name) := do
  let stx ← (Parser.runParserCategory env `term text).toOption
  if stx.isIdent then return (false, stx.getId)
  if stx.isOfKind ``Lean.Parser.Term.explicit && stx[1].isIdent then return (true, stx[1].getId)
  none

/-- The namespace slots of every `open`/`export` in `stx`, each with whether it is an `open N₁ N₂ …`,
    which may open several namespaces per identifier and needs none of those already open. -/
private partial def namespaceSlots (stx : Syntax) : Array (Array Syntax × Bool) :=
  if stx.isOfKind ``Lean.Parser.Command.openSimple then #[(identsIn stx, true)]
  else if stx.isOfKind ``Lean.Parser.Command.openScoped then #[(identsIn stx, false)]
  else if [``Lean.Parser.Command.openOnly, ``Lean.Parser.Command.openHiding,
      ``Lean.Parser.Command.openRenaming].any stx.isOfKind then #[(#[stx[0]], false)]
  else if stx.isOfKind ``Lean.Parser.Command.export then #[(#[stx[1]], false)]
  else stx.getArgs.flatMap namespaceSlots

/-- `φ`: where the batch's namespace moves `(old, new)` put `n`; the longest moved prefix wins. -/
private def movedName (moves : List (Name × Name)) (n : Name) : Name :=
  match (moves.filter (·.1.isPrefixOf n)).foldl (init := none) fun b m =>
      if b.any (·.1.getNumParts ≥ m.1.getNumParts) then b else some m with
  | some (o, w) => n.replacePrefix o w
  | none => n

/-- `c` as it reads once the batch has moved its namespaces: `namespaceEdits` respells every header
    and `open` to the moved names, so the scope's namespace and opens move with them. -/
private def movedOpens (moves : List (Name × Name)) (opens : List OpenDecl) : List OpenDecl :=
  opens.map fun
    | .simple ns ex => .simple (movedName moves ns) ex
    | .explicit id d => .explicit id (movedName moves d)

private def movedScope (moves : List (Name × Name)) (c : Elab.CommandContextInfo) : Elab.CommandContextInfo :=
  { c with currNamespace := movedName moves c.currNamespace, openDecls := movedOpens moves c.openDecls }

/-- `ResolveName.resolveNamespace` once the namespaces of `moves` have moved: a moved namespace no
    longer exists and its image does.  Lean's procedure is restated because it reads `isNamespace` off
    an `Environment`, which cannot have a namespace taken out. -/
private def namespacesAfter (env : Environment) (moves : List (Name × Name)) (ns : Name)
    (opens : List OpenDecl) (id : Name) : List Name :=
  let isNs (n : Name) := !moves.any (·.1.isPrefixOf n) && (env.isNamespace n ||
    moves.any fun (o, w) => w.isPrefixOf n && env.isNamespace (n.replacePrefix w o))
  let rec scope : Name → Option Name
    | s@(.str p _) => if isNs (s ++ id) then some (s ++ id) else scope p
    | .anonymous => let n := id.replacePrefix rootNamespace .anonymous; if isNs n then some n else none
    | .num .. => none
  (scope ns).toList ++ opens.filterMap fun
    | .simple o ex => if isNs (o ++ id) && !ex.contains id then some (o ++ id) else none
    | _ => none

/-- The edits that move the batch's namespaces `moves` through the file's NAMESPACE slots, which name
    a namespace and never a constant:
    * `namespace X` in scope `C` declares `C ++ X`; it is respelled to declare `φ(C ++ X)` inside
      `φ(C)`, and its `end` follows it off the scope stack Lean checks `end` against;
    * an `open`/`export` identifier opens what `resolveNamespace` finds in the scope BEFORE it — the
      opens of the commands above and of the identifiers to its left — and is respelled when, after
      the move, it would not open the moved images of those: by the shortest name of each image that
      is not already open, and nothing else. -/
private def namespaceEdits (scan : ScannedFile) (moves : List (Name × Name)) : Except String (Array Edit) := do
  if moves.isEmpty then return #[]
  let lineOf (p : String.Pos.Raw) := (scan.fileMap.toPosition p).line
  let mut edits : Array Edit := #[]
  let push (edits : Array Edit) (stx : Syntax) (r : String) : Array Edit := Id.run do
    let some range := stx.getRange? | return edits
    if String.Pos.Raw.extract scan.source range.start range.stop == r then return edits
    edits.push { start := range.start, stop := range.stop, line := lineOf range.start, replacement := r }
  -- (namespace?, header component, its moved spelling); `opens` is the scope after the last command
  let mut scopes : Array (Bool × Name × Name) := #[]
  let mut opens : List OpenDecl := []
  for cmd in scan.commands do
    let some p := cmd.getPos? | continue
    let currNs := scopes.foldl (fun n (isNs, h, _) => if isNs then n ++ h else n) .anonymous
    let ctx? := commandCtxAt? scan.trees p
    let env := (ctx?.map (·.env)).getD scan.env
    let header := (identsIn cmd)[0]?
    if cmd.isOfKind ``Lean.Parser.Command.namespace then
      let x := cmd[1].getId
      let (c', n') := (movedName moves currNs, movedName moves (currNs ++ x))
      let x' := n'.replacePrefix c' .anonymous
      unless c'.isPrefixOf n' && x'.getNumParts == x.getNumParts do
        throw s!"line {lineOf p}: `namespace {x}` declares `{currNs ++ x}`, which moves to `{n'}`: \
          not a header of {x.getNumParts} component(s) inside `{c'}`"
      scopes := scopes ++ (x.components.zip x'.components).toArray.map fun (a, b) => (true, a, b)
      edits := push edits cmd[1] x'.toString
    else if cmd.isOfKind ``Lean.Parser.Command.section then
      scopes := scopes ++ ((header.map (·.getId.components)).getD [.anonymous]).toArray.map fun h => (false, h, h)
    else if cmd.isOfKind ``Lean.Parser.Command.end then
      let k := (header.map (·.getId.getNumParts)).getD 1
      let x' := (scopes.extract (scopes.size - k) scopes.size).foldl (fun n (_, _, b) => n ++ b) .anonymous
      scopes := scopes.extract 0 (scopes.size - k)
      if let some h := header then edits := push edits h x'.toString
    let c' := movedName moves currNs
    for (idents, additive) in namespaceSlots cmd do
      let mut decls := opens
      for id in idents do
        let found := ResolveName.resolveNamespace env currNs decls id.getId
        let target := (found.map (movedName moves)).eraseDups
        let after := movedOpens moves decls
        let already := if additive then after.filterMap (fun | .simple n [] => some n | _ => none) else []
        -- Opening a namespace that encloses the scope adds no name, so one is never an unwanted extra.
        let fits (must : List Name) (r : List Name) := must.all r.contains &&
          r.all fun n => target.contains n || already.contains n || n.isPrefixOf c'
        let need := target.filter (!already.contains ·)
        unless fits need (namespacesAfter env moves c' after id.getId) do
          let spell (n : Name) := ((List.range n.getNumParts).reverse.map fun i =>
            (n.components.drop i).foldl Name.append .anonymous).find? fun s => fits [n] (namespacesAfter env moves c' after s)
          match need.mapM spell with
          | some names@(_ :: _) =>
            unless additive || names.length == 1 do
              throw s!"line {lineOf p}: `{id.getId}` must name one namespace and opens {found}"
            edits := push edits id (" ".intercalate (names.map toString))
          | _ => throw s!"line {lineOf p}: `{id.getId}` opens {found}; after the move no name opens \
              {need} alone in that scope"
        if additive then decls := found.map (.simple · []) ++ decls
    opens := (ctx?.map (·.openDecls)).getD opens
  return edits

/-- The scope a top-level command at `p` LEFT: the outermost command context recorded there. -/
private partial def outerCommandCtx? (trees : Array Elab.InfoTree) (p : String.Pos.Raw) :
    Option Elab.CommandContextInfo :=
  trees.findSome? fun
    | .context (.commandCtx c) (.node info _) => if info.stx.getPos? == some p then some c else none
    | .context _ t => outerCommandCtx? #[t] p
    | _ => none

/-- `open-qualify` inside one command: the namespace tokens of every `open`/`export` in `stx`, read
    in scope `c` with the opens `d`; returns the opens that follow `stx` within its parent.  An
    `openDecl` (and the `open` command around it) adds its opens for its later siblings — the body of
    `open … in` — and any other node keeps its own opens to itself, as Lean's `in` does. -/
private partial def openQualifyWalk (scan : ScannedFile) (c : Elab.CommandContextInfo) (stx : Syntax)
    (d : List OpenDecl) : StateT (Array Edit) (Except String) (List OpenDecl) := do
  let line (s : Syntax) := (scan.fileMap.toPosition (s.getPos?.getD 0)).line
  let resolve (d : List OpenDecl) (id : Name) := (ResolveName.resolveNamespace c.env c.currNamespace d id).eraseDups
  -- `_root_.n` resolves to `n` alone in every scope, so the search always ends by that spelling.
  let spell (d : List OpenDecl) (n : Name) : Name :=
    (((List.range n.getNumParts).reverse.map fun i => (n.components.drop i).foldl Name.append .anonymous).find?
      (resolve d · == [n])).getD (rootNamespace ++ n)
  let write (id : Syntax) (names : List Name) : StateT (Array Edit) (Except String) Unit := do
    let some r := id.getRange? | throw s!"line {line id}: `{id.getId}` has no source range"
    let text := " ".intercalate (names.map toString)
    unless String.Pos.Raw.extract scan.source r.start r.stop == text do
      modify (·.push { start := r.start, stop := r.stop, line := line id, replacement := text })
  let found (d : List OpenDecl) (id : Syntax) : StateT (Array Edit) (Except String) (List Name) :=
    match resolve d id.getId with
    | [] => throw s!"line {line id}: `{id.getId}` names no namespace in its scope"
    | nss => pure nss
  if [``Lean.Parser.Command.openSimple, ``Lean.Parser.Command.openScoped].any stx.isOfKind then
    -- `open X…` opens every interpretation in turn, each seen by what follows; `scoped` opens none.
    let additive := stx.isOfKind ``Lean.Parser.Command.openSimple
    let mut d := d
    for id in identsIn stx do
      let nss ← found d id
      if nss.length > 1 then
        let mut e := d
        let mut names := #[]
        for n in nss do
          names := names.push (spell e n)
          if additive then e := .simple n [] :: e
        write id names.toList
      if additive then d := nss.foldl (fun e n => .simple n [] :: e) d
    return d
  else if [``Lean.Parser.Command.openOnly, ``Lean.Parser.Command.export].any stx.isOfKind then
    -- Each listed name comes from the one interpretation Lean's `resolveId` finds it in.
    let (ns, ids) := if stx.isOfKind ``Lean.Parser.Command.export then (stx[1], stx[3].getArgs) else (stx[0], stx[2].getArgs)
    let nss ← found d ns
    if nss.length > 1 then
      let has (n : Name) (id : Syntax) := c.env.contains (n ++ id.getId) ||
        (resolvedAt { c with openDecls := d } c.env (n ++ id.getId)).length == 1
      match nss.filter fun n => ids.any (has n) with
      | [n] => write ns [spell d n]
      | used => throw s!"line {line ns}: `{ns.getId}` takes its names from {used}, which one token \
          cannot name; split the command by hand"
    return d
  else if stx.isOfKind ``Lean.Parser.Command.openHiding then
    -- Lean demands one interpretation here (`resolveUniqueNamespace`), so the token is left as it is.
    return (← found d stx[0]).foldl (fun e n => .simple n (stx[2].getArgs.map (·.getId)).toList :: e) d
  else if stx.isOfKind ``Lean.Parser.Command.openRenaming then return d
  else
    let e ← stx.getArgs.foldlM (fun e a => openQualifyWalk scan c a e) d
    return if [``Lean.Parser.Command.open, ``Lean.Parser.Command.openDecl].any stx.isOfKind then e else d

/-- The edits of `open-qualify`: every namespace token of an `open`/`export` written as the namespaces
    Lean opens by it (`resolveNamespace` in the scope in force there), so a later move of one of them
    can respell it alone.  A token with several interpretations becomes one token per namespace,
    each the shortest suffix that resolves to it alone, else `_root_.`-qualified; a token with one is
    left alone.  A command reads the scope the command before it left, as the elaborator recorded it. -/
private def openQualifyEdits (scan : ScannedFile) : Except String (Array Edit) := do
  let mut prev? : Option Elab.CommandContextInfo := none
  let mut edits := #[]
  for cmd in scan.commands do
    if cmd.isOfKind ``Lean.Parser.Module.header then continue
    let some p := cmd.getPos? | continue
    let some here := outerCommandCtx? scan.trees p
      | throw s!"line {(scan.fileMap.toPosition p).line}: no command scope recorded"
    let pre := prev?.getD { here with env := scan.env, currNamespace := .anonymous, openDecls := [] }
    edits := (← (openQualifyWalk scan pre cmd pre.openDecls).run edits).2
    prev? := some here
  return edits

/-- How the site whose text is `text` writes `new` in place of `old`.  Where the identifier resolves
    to `old` in its command's scope, the answer is asked of name resolution in that scope as the batch
    leaves it (`new` added, the old names gone, moved namespaces moved): the text itself if it already
    resolves to `new` alone, else the source's own qualification if it does, else the shortest suffix
    of `new` that does.  A binding site declares its
    text, so it is written relative to its (moved) prefix instead.  Anywhere else — a binder, a field access `x.f`, a local bound at a field —
    the qualifier is relative to something resolution does not see, so only the last component
    moves, which is sound only when `old` and `new` share their namespace.
    An entry of an `open`/`export` list (`opener`, its kind) names `old` relative to the opened
    namespace: kept while `old` stays, respelled while `new` is in that namespace, else dropped (the
    answer `""`; `dropOpenEntries` removes the entry, or the whole list once it is empty).  A use of
    the entry's alias (`renaming`, `export`) is itself a site, so it is respelled like any other.
    `recorded`: the info trees recorded the site as `old`, so it needs no resolution to say so. -/
private def spellingFor (trees : Array Elab.InfoTree) (start : String.Pos.Raw)
    (old new : Name) (text : String) (survivor := false) (opener : Option SyntaxNodeKind := none)
    (oldStays := false) (moved : List (Name × Name) := [])
    (nsMoves : List (Name × Name) := []) (removed : List Name := []) (binding := false) (field := false)
    (recorded := false) (declares := true) (lctx : LocalContext := {})
    (isToken : Elab.CommandContextInfo → String → Bool := fun c s => (Lean.Parser.getTokenTable c.env).find? s |>.isSome) :
    Except String String := do
  let some c := commandCtxAt? trees start | .error s!"no command scope recorded at byte {start.byteIdx} (`{text}`)"
  -- A field access `x.f` reads `f` in the namespace of `x`'s type; when the same batch renames that type
  -- to `new`'s namespace, `x`'s type moves with it, so only the last component moves here too.
  let sameNs := old.getPrefix == new.getPrefix || moved.contains (old.getPrefix, new.getPrefix)
  -- `.c` and the `f` of `x.f` resolve in the namespace of a type, so only the last component moves.
  if text.startsWith "." || field then
    unless sameNs do
      .error s!"`{text}` names `{old}` in its type's namespace, and `{new}` is in another"
    return s!"{if field then "" else "."}{new.updatePrefix .anonymous}"
  -- `| _ =>` of a `cases … with` is recorded as a use of every constructor it covers; it names none.
  if (Parser.runParserCategory c.env `term text).toOption.any (·.isOfKind ``Lean.Parser.Term.hole) then return text
  let some (explicit, id) := siteIdent? c.env text
    | .error s!"`{text}` does not parse as an identifier"
  -- A part that is a token of the scope (`prefix`) is written `«prefix»`, or the edit does not parse.
  let at_ (n : Name) := (if explicit then "@" else "") ++ n.toStringWithToken (isToken := isToken c)
  if opener.isSome then
    if oldStays then return text
    -- `old` is `N ++ id`; the site names `new` relative to the same `N`.
    let n := movedName nsMoves <|
      (old.components.take (old.components.length - id.components.length)).foldl Name.append .anonymous
    -- A collapse's survivor is another declaration: hiding or opening it changes the scope the
    -- file's other sites were resolved in, so the entry for `old` goes rather than moving to it.
    if n.isPrefixOf new && !survivor then return at_ (new.replacePrefix n .anonymous)
    return ""
  -- A binding site is not resolved: it declares its text inside a prefix — the namespace, or for a
  -- field the structure — which is respelled by its own edit, so `new` is written relative to that.
  if binding then
    if id.getRoot == `_root_ then return at_ (`_root_ ++ new)
    let p := (old.components.take (old.getNumParts - id.getNumParts)).foldl Name.append .anonymous
    let p' := movedName nsMoves p
    if p'.isPrefixOf new then return at_ (new.replacePrefix p' .anonymous)
    if p == c.currNamespace then return at_ (`_root_ ++ new)
    .error s!"`{text}` declares `{old}` inside `{p}`, and `{new}` is not in `{p'}`"
  -- A recorded site means `old` even where its text alone resolves to several constants (an
  -- overloaded short name the elaborator picked by type), so it goes to the candidate search.
  unless recorded || resolvedAt c c.env id == [old] do
    if sameNs then return at_ (new.updatePrefix id.getPrefix)
    .error s!"`{text}` is not a global name for `{old}`, so it can only keep its \
      qualifier, and `{new}` is in another namespace"
  -- The batch is ONE simultaneous substitution: afterwards the names are those it does not rename away
  -- plus every target, so a target that is another pair's source (a swap, a cycle, a chain) is free.
  let targets := new :: moved.map (·.2)
  -- a `private` survivor, or a `private` name already taken, is in the environment by its mangling
  let present (env : Environment) (n : Name) := env.contains n || env.contains (mkPrivateName env n)
  let declared := present c.env new
  -- A rename's targets are added to resolve against, each only if absent: adding a constant the file
  -- already declares panics in Lean's `AsyncConsts.add`.  A collapse's survivor must already be in
  -- scope; a `--uses-only` target (`declares` false) that exists is resolved against as it stands,
  -- since only a binding site of `new` can clash with it.
  let env ← if survivor then
      if declared then pure c.env
      else .error s!"the survivor `{new}` is not in scope here"
    else if declared && declares && !removed.contains new then .error s!"`{new}` is already declared"
    else targets.foldlM (init := c.env) fun env t => if present env t then pure env else
      match env.addDeclCore 0 0
          (.axiomDecl { name := t, levelParams := [], type := .sort .zero, isUnsafe := false }) none (doCheck := false) with
      | .ok env => pure env
      | .error _ => .error s!"cannot add `{t}` to the scope there to resolve against"
  let comps := new.components
  let suffixes := (List.range comps.length).reverse.map fun i => (comps.drop i).foldl Name.append .anonymous
  -- Each candidate is resolved in the scope as the batch leaves it: namespaces moved, `removed` gone
  -- unless the batch renames something onto it.
  let after := movedScope nsMoves c
  -- A local whose name is a prefix of the candidate shadows every global (`resolveLocalName` runs first).
  let shadowed (n : Name) := (List.range n.getNumParts).any fun i =>
    (lctx.findFromUserName? ((n.components.take (i + 1)).foldl Name.append .anonymous)).isSome
  let resolves (n : Name) := !shadowed n &&
    (resolvedAt after env n).filter (fun r => !removed.contains r || targets.contains r) == [new]
  let candidates := id :: (if sameNs then [new.updatePrefix id.getPrefix] else []) ++ suffixes
  match candidates.find? resolves with
  | some n => return at_ n
  | none => .error s!"no spelling of `{new}` resolves to it alone in this scope"

/-- The semantic and syntactic passes both see a site that is both a reference and an identifier,
    so the union has to be taken by position or the same span is reported — and counted — twice. -/
private def dedupeEdits (edits : Array Edit) : Array Edit := Id.run do
  let mut seen : Array Nat := #[]
  let mut kept := #[]
  for edit in edits do
    unless seen.contains edit.start.byteIdx do
      seen := seen.push edit.start.byteIdx
      kept := kept.push edit
  return kept

/-- Where the build tree keeps `moduleName`'s reference data. -/
private def ileanPath (moduleName : String) : System.FilePath :=
  System.FilePath.mk Db.buildDir / System.FilePath.mk (moduleName.replace "." "/" ++ ".ilean")

/-- Elaborate `path` once, keeping what the reference passes read.  Lean's parser is extensible, so
    the file cannot even be parsed without the environment its imports build; that elaboration is the
    cost every rename pays, and `ScannedFile` is what makes one payment serve a whole batch. -/
private def scanFile (path moduleName : String) : IO (Except UInt32 ScannedFile) := do
  claimElaboration path
  initSearchPath (← findSysroot) (← targetSearchPath)
  let source ← IO.FS.readFile path
  let (inputCtx, env, frontend) ← match ← Elaborate.frontendOf path source (parseName moduleName) with
    | .ok result => pure result
    | .error e =>
        for msg in e.messages.toList do IO.eprintln (← msg.toString)
        return .error 1
  let trees := frontend.commandState.infoState.trees.toArray
  let (liveReferences, _) ← (Server.findModuleRefs inputCtx.fileMap trees).toLspModuleRefs
  let unrecorded := (unrecordedIdents inputCtx.fileMap liveReferences trees frontend.commands).map
    fun (stx, c) => (stx, c, resolvedAt c c.env stx.getId)
  return .ok { source, fileMap := inputCtx.fileMap, commands := frontend.commands,
               references := liveReferences, trees, env, unrecorded,
               patterns := patternRanges (termInfos trees), shadowed := expansionShadowed trees,
               isToken := fun c s => (Lean.Parser.getTokenTable c.env).find? s |>.isSome }

/-- A moved declaration's NAMESPACE moves with it when the batch also moves a member of it into the
    new one: then the headers and `open`s naming it move too, and every old name is gone. -/
private def namespaceMoves (moved : List (Name × Name)) : List (Name × Name) :=
  moved.filter fun (o, w) => moved.any fun (m, m') => m != o && o.isPrefixOf m && m' == m.replacePrefix o w

/-- Set by `--no-index`: the run has no index rows, so each file is scanned by elaborating it (the
    children are told through `LEAN_REFACTOR_FORCE_ELAB`, which `scanFileFor` reads). -/
initialize elaborateSites : IO.Ref Bool ← IO.mkRef false

private def namePair (r : Rename) : Name × Name := (parseName r.declName, parseName r.replacement)

/-- The freshness guard.  A source file EDITED BUT NOT REBUILT has an unchanged `.ilean` whose
    recorded positions have moved, so the index would point at stale text.  A file may use the
    index only when its build artefacts were made FROM THE SOURCE AS IT IS NOW: Lake's
    `<Module>.trace` records the hash of the source it compiled (a top-level input keyed by the
    source path) and the `.ilean` it produced (`outputs.i`); the source is re-hashed with Lake's own
    function and the `.ilean` on disk must be that output.  Not file times: Lake's artifact cache
    restores an `.ilean` with the time it was first produced, so a module rebuilt correctly after a
    checkout read as older than its source.  The trace names the checkout that BUILT it, which a
    copied `.lake` does not share, so the key is matched by its trailing path components.  Any
    missing or unreadable piece fails the guard, and a failed guard only means elaborating the file.
    `dir` is the package root `path` (relative to it) belongs to: `Index.freshen` checks every package
    of the repository from wherever it runs. -/
private def builtIn (dir : System.FilePath) (moduleName path : String) : IO Bool := do
  let base := dir / Db.buildDir / System.FilePath.mk (moduleName.replace "." "/")
  try
    let .ok trace := Json.parse (← IO.FS.readFile (base.addExtension "trace")) | return false
    let .ok (inputs : Array Json) := trace.getObjValAs? (Array Json) "inputs" | return false
    let source := (System.FilePath.mk path).components
    let recorded? := inputs.findSome? fun entry => do
      let key ← (entry.getArrVal? 0 >>= (·.getStr?)).toOption
      let parts := (System.FilePath.mk key).components
      if parts.drop (parts.length - source.length) == source then (entry.getArrVal? 1 >>= (·.getStr?)).toOption
      else none
    let some recorded := recorded? | return false
    let .ok ilean := trace.getObjVal? "outputs" >>= (·.getObjValAs? String "i") | return false
    let onDisk := (← IO.FS.readFile (base.addExtension "ilean.hash")).trimAscii.toString
    return (← Lake.computeTextFileHash (dir / path)).hex == recorded && (System.FilePath.mk ilean).fileStem == some onDisk
  catch _ => return false

private def builtFromSource (path : String) : IO Bool := do
  let .ok moduleName := ← moduleNameOf? path | return false
  builtIn "." moduleName path

/-- The same `ScannedFile`, read from the index rows instead of elaborated: the `.ilean` for the
    references, `SiteIndex.load` for the rest.  `LEAN_REFACTOR_FORCE_ELAB` selects the elaborating
    `scanFile`, which is the oracle the tests compare this against and no fallback: a site the rows
    cannot decide is an error naming it. -/
private def scanFileFor (path moduleName : String) (renames : Array (Name × Name)) :
    IO (Except UInt32 ScannedFile) := do
  if (← IO.getEnv "LEAN_REFACTOR_FORCE_ELAB").isSome || (← elaborateSites.get) then return ← scanFile path moduleName
  let source ← IO.FS.readFile path
  unless ← System.FilePath.pathExists (ileanPath moduleName) do
    let why := if (← Elaborate.targetModule? path).isNone then s!"no `lean_lib` or `lean_exe` of the package builds {path}, so no build can check an edit to it; add it to a target"
      else s!"{moduleName} did not build, so the index has no rows for it; fix its errors, build it (`lake build {moduleName}`), run `lean-refactor index`"
    IO.eprintln s!"{path}: no {ileanPath moduleName}: {why}"
    return .error 1
  -- An edited file's rows are for the text it was built from, so the text as it is now is elaborated, as
  -- the freshness step promised (a declaration moved into it by hand, which a `--uses-only` then follows).
  unless ← builtIn "." moduleName path do return ← scanFile path moduleName
  -- A child per file answers from the rows its parent read (`prefetchScans`), not a client of its own.
  let query ← match ← Elaborate.preparedPath? path "rows.json" with
    | some file =>
      unless ← file.pathExists do
        IO.eprintln s!"{path}: no {file}: the parent that forked this child read no index rows for it"
        return .error 1
      Db.replay file
    | none => pure (Db.query (← Db.locate).db)
  let ilean := (← Ilean.load (ileanPath moduleName)).references
  match ← SiteIndex.load query path moduleName source ilean renames
      (allCommands := !(namespaceMoves (renames.toList)).isEmpty) with
  -- The rows are a cache of what elaboration answers, so a file they cannot rebuild is elaborated.
  | .error e => IO.eprintln s!"{e}; elaborating {path} instead"; scanFile path moduleName
  | .ok s => return .ok { source, fileMap := s.fileMap, commands := s.commands, references := ilean,
                          trees := s.trees, env := s.env, unrecorded := s.unrecorded, patterns := s.patterns,
                          shadowed := s.shadowed, isToken := s.isToken }

/-- Read, in this process's one client, the index rows `scanFileFor` reads for each of `paths`, and
    write each file's to `<path>.rows.json` in the prepared directory: a child per file then starts no
    `duckdb` client (one each measured 49 of 49 on a 56-file collapse).  It runs `SiteIndex.load`
    itself, because each select depends on the rows before it.  A file `scanFileFor` stops on before
    reading (no module, no `.ilean`) gets no rows: its child reports that, as it always did. -/
private def prefetchScans (paths : Array String) (renames : Array (Name × Name)) : IO Unit := do
  if (← IO.getEnv "LEAN_REFACTOR_FORCE_ELAB").isSome || (← elaborateSites.get) then return
  let db := (← Db.locate).db
  for path in paths do
    let .ok moduleName ← moduleNameOf? path | continue
    unless ← System.FilePath.pathExists (ileanPath moduleName) do continue
    unless ← builtIn "." moduleName path do continue
    let some file ← Elaborate.preparedPath? path "rows.json"
      | throw <| IO.userError s!"{path}: prefetchScans runs outside the `withSetups` that hands its rows to the child"
    let seen ← IO.mkRef #[]
    -- the scan is the child's to report: an `.error` here is the one its replay reproduces
    discard <| SiteIndex.load (Db.recording db seen) path moduleName (← IO.FS.readFile path)
      (← Ilean.load (ileanPath moduleName)).references renames (allCommands := !(namespaceMoves renames.toList).isEmpty)
    if let some dir := file.parent then IO.FS.createDirAll dir
    IO.FS.writeFile file (Db.answersJson (← seen.get)).compress

/-- The quoted-name nodes `` `a.b `` of `stx` whose literal is exactly `n`. -/
private partial def nameLiterals (stx : Syntax) (n : Name) : Array Syntax :=
  (if stx.isOfKind ``Lean.Parser.Term.quotedName && stx[0].isNameLit? == some n then #[stx] else #[]) ++
    stx.getArgs.flatMap (nameLiterals · n)

/-- Whether `p` sits in a template body — a quotation, notation, macro or elab — which is elaborated
    where it is used, not in its own command's scope. -/
private def inTemplate (scan : ScannedFile) (p : String.Pos.Raw) : Bool :=
  match scan.commands.findSome? (syntaxAt p) with
  | some (_, ps) => ps.any fun s => [``Lean.Parser.Term.quot, ``Lean.Parser.Command.quot,
      ``Lean.Parser.Command.notation, ``Lean.Parser.Command.mixfix, ``Lean.Parser.Command.macro,
      ``Lean.Parser.Command.macro_rules, ``Lean.Parser.Command.elab,
      ``Lean.Parser.Command.elab_rules].any s.isOfKind
  | none => false

/-- Every site in `scan` that names the CONSTANT `r.declName` — never an identifier that merely ends
    the same way, which is how `A.bar` once rewrote every use of `B.bar`:
    * the info trees' references to that constant (with `withDefinition`, its binding site too);
    * with `withDefinition`, the locals bound AT that binding site: a field's laws name the field as a
      local, not as the constant;
    * any identifier in a reference slot (`referenceIdents`: not a named argument's or a field's
      key) the info trees recorded nothing for (`unfold`'s arguments, among others) that resolves,
      in its own command's scope, to that constant and nothing else.
    Each site is then respelled by `spellingFor`.  `withDefinition` picks which edit is wanted:
    `rename --uses-only` moves the uses, a real rename moves the binding site as well.
    Each site answers alone: the edits of the sites that have a spelling, and `(line, reason)` for
    each that has none, so one unspellable site costs only itself. -/
private def renameEdits (scan : ScannedFile) (r : Rename) (withDefinition : Bool) (survivor := false)
    (moved : List (Name × Name) := []) (nsMoves : List (Name × Name) := []) (removed : List Name := []) :
    Array Edit × Array (Nat × String) := Id.run do
  let old := parseName r.declName
  let new := parseName r.replacement
  let defs := sitesNamed scan.references r.declName (·.definition?.toArray)
  let defStarts := defs.map fun d => (scan.fileMap.lspPosToUtf8Pos d.range.start).byteIdx
  let mut sites := sitesNamed scan.references r.declName (·.usages)
  let recordedStarts := sites.map fun u => (scan.fileMap.lspPosToUtf8Pos u.range.start).byteIdx
  -- the locals a structure's laws bind under the field's name: no use of the constant, whatever
  -- a usage row at the same position says
  let mut locals : Array Nat := #[]
  if withDefinition then
    sites := sites ++ defs
    -- Inside the declaring command a structure's laws see the field as the local the structure
    -- elaborator binds under the field's own name; the info trees record no binding site for it.
    let field := old.updatePrefix .anonymous
    for d in defs do
      let p := scan.fileMap.lspPosToUtf8Pos d.range.start
      let some cmd := scan.commands.find? fun c => c.getRange?.any fun r => r.start ≤ p && p < r.stop
        | continue
      let some cr := cmd.getRange? | continue
      for (_, ti) in termInfos scan.trees do
        let .fvar id := ti.expr | continue
        let some r := ti.stx.getRange? | continue
        if cr.start ≤ r.start && r.stop ≤ cr.stop && (ti.lctx.find? id).any (·.userName == field) then
          locals := locals.push r.start.byteIdx
          sites := sites.push { range := ⟨scan.fileMap.utf8PosToLspPos r.start,
            scan.fileMap.utf8PosToLspPos r.stop⟩, parent? := none }
  for (stx, c, resolved) in scan.unrecorded do
    let some range := stx.getRange? | continue
    -- An unhygienic template's identifier resolves where the template is USED, so a local of an
    -- expansion that shadows it makes it no reference to the constant.
    if resolved == [old] &&
        !(inTemplate scan range.start && !c.options.getBool `hygiene true &&
          scan.shadowed.contains stx.getId) then
      sites := sites.push { range := ⟨scan.fileMap.utf8PosToLspPos range.start,
        scan.fileMap.utf8PosToLspPos range.stop⟩, parent? := none }
  let mut edits := #[]
  let mut failures := #[]
  let infos := termInfos scan.trees
  for site in sites do
    let start := scan.fileMap.lspPosToUtf8Pos site.range.start
    let stop := scan.fileMap.lspPosToUtf8Pos site.range.end
    let line := site.range.start.line + 1
    -- the locals in scope at the site: those of the term the elaborator read there, less the variable
    -- the site itself binds (a pattern variable named like the constant is no use of it to shadow)
    let lctx := match infos.find? fun (_, ti) => ti.stx.getPos?.any (· == start) with
      | some (_, ti) => match ti.expr with | .fvar id => ti.lctx.erase id | _ => ti.lctx
      | none => {}
    -- A name listed by `open N (…)`, `open N hiding …`, `open N renaming …` or `export N (…)` is
    -- written relative to `N`, not to the scope, so it keeps the qualifier it had relative to `N`.
    let opener := match scan.commands.findSome? (syntaxAt start) with
      | some (_, ps) => (ps.find? fun p => [``Lean.Parser.Command.openOnly, ``Lean.Parser.Command.openHiding,
          ``Lean.Parser.Command.openRenaming, ``Lean.Parser.Command.export].contains p.getKind).map (·.getKind)
      | none => none
    -- The `b` of `open N renaming a → b` is the name it introduces; the info trees record it as a use of `a`.
    if (scan.commands.findSome? (syntaxAt start)).any fun (s, ps) =>
        ps.head?.any fun p => p.isOfKind ``Lean.Parser.Command.openRenamingItem && p[0].getPos? != s.getPos? then continue
    -- The `f` of `x.f` is a site inside the identifier `x.f`; of `(e).f` and `e |>.f`, the field of a projection.
    let field := match scan.commands.findSome? (syntaxAt start) with
      | some (s, ps) => (s.isIdent && s.getPos?.any (· < start)) ||
          ps.head?.any fun p => [``Lean.Parser.Term.proj, ``Lean.Parser.Term.pipeProj].any p.isOfKind
      | none => false
    let text := String.Pos.Raw.extract scan.source start stop
    -- A template body is elaborated where it is USED, in scopes (and, unhygienic, under locals) this
    -- site cannot see, so the only spelling its own scope vouches for there is the full name.
    let template := inTemplate scan start
    let spelled := if template && !text.startsWith "." && !field && opener.isNone then
        .ok (if (siteIdent? scan.env text).any (·.1) then s!"@{new}" else toString new)
      else spellingFor scan.trees start old new text survivor opener
        (oldStays := !withDefinition && !survivor) moved nsMoves removed
        (binding := defStarts.contains start.byteIdx) (field := field)
        (recorded := recordedStarts.contains start.byteIdx && !locals.contains start.byteIdx)
        (declares := withDefinition) (lctx := lctx) (isToken := scan.isToken)
    match spelled with
    | .ok replacement => unless replacement == text do edits := edits.push { start, stop, line, replacement }
    | .error why => unless failures.contains (line, why) do failures := failures.push (line, why)
  -- A name literal `` `a.b `` is a `Name` value no scope resolves, so it names the constant only where it
  -- spells the whole name (`` ``a `` is a reference the info trees recorded, above).
  for lit in scan.commands.flatMap (nameLiterals · old) do
    let some r := lit.getRange? | continue
    edits := edits.push { start := r.start, stop := r.stop, line := (scan.fileMap.toPosition r.start).line, replacement := "`" ++ toString new }
  -- The `c` of a `.c` the info trees recorded is a second, unrecorded identifier inside that site.
  return (dedupeEdits <| edits.filter fun e => !edits.any fun o =>
    o.start ≤ e.start && e.stop ≤ o.stop && !(o.start == e.start && o.stop == e.stop), failures)

/-- A dropped `open N (…)`/`open N hiding …`/`open N renaming a → b`/`export N (…)` entry (`spellingFor`'s
    `""`) takes one separating space (a `renaming` item, its `, `) with it; once the batch drops every entry
    of a list, the list and its ` hiding`/` (…)`/` renaming …` go too, leaving `open N`, and an `export` goes
    whole, since an empty list does not parse.  A `renaming` item is dropped by its source name `a`; the
    alias `b` is no site (`renameEdits`). -/
private def dropOpenEntries (scan : ScannedFile) (edits : Array Edit) : Array Edit :=
  let dropped (i : Syntax) := edits.any fun d => d.replacement.isEmpty && i.getPos? == some d.start
  dedupeEdits <| edits.map fun e => Id.run do
    let some (_, ps) := if e.replacement.isEmpty then scan.commands.findSome? (syntaxAt e.start) else none
      | return e
    let some list := ps.find? fun p => [``Lean.Parser.Command.openHiding, ``Lean.Parser.Command.openOnly,
        ``Lean.Parser.Command.openRenaming, ``Lean.Parser.Command.export].contains p.getKind
      | return e
    let ren := list.isOfKind ``Lean.Parser.Command.openRenaming
    let units := if ren then list[2].getSepArgs else (identsIn list).extract 1
    let key (u : Syntax) := if ren then u[0] else u
    if units.all (fun u => dropped (key u)) then
      if list.isOfKind ``Lean.Parser.Command.export then
        if let (some s, some t) := (list.getPos?, list.getTailPos?) then
          let nl := String.Pos.Raw.extract scan.source t ⟨t.byteIdx + 1⟩ == "\n"
          return { e with start := s, stop := if nl then ⟨t.byteIdx + 1⟩ else t }
      else if let (some s, some t) := (list[0].getTailPos?, list.getTailPos?) then return { e with start := s, stop := t }
    if ren then
      -- the kept items must stay `, `-separated: a dropped item takes the separator after it while a kept
      -- item follows, else (the last items) everything from the last kept item's end
      let some i := units.findIdx? fun u => u[0].getPos? == some e.start | return e
      if (units.extract (i + 1) units.size).any (fun u => !dropped (key u)) then
        if let (some s, some t) := (units[i]!.getPos?, units[i + 1]!.getPos?) then return { e with start := s, stop := t }
      else if let some k := (units.extract 0 i).findRev? (fun u => !dropped (key u)) then
        if let (some s, some t) := (k.getTailPos?, units.back?.bind (·.getTailPos?)) then return { e with start := s, stop := t }
    let s := spacesBefore scan.source e.start
    if s != e.start then return { e with start := s }
    let mut t := e.stop
    while String.Pos.Raw.extract scan.source t ⟨t.byteIdx + 1⟩ == " " do t := ⟨t.byteIdx + 1⟩
    return { e with stop := t }

/-- The conflict check every batch of renames must pass: two renames claiming the SAME span with
    different replacements is refused and the caller told to run them separately.  Identical
    claims are just the duplicate they look like, and collapse. -/
private def batchRenameEdits (scan : ScannedFile) (renames : Array Rename) (withDefinition : Bool)
    (survivor := false) : Except String (Array Edit × Array (Nat × String)) := do
  let moved := renames.toList.map fun r => (parseName r.declName, parseName r.replacement)
  let nsMoves := if withDefinition then namespaceMoves moved else []
  let removed := if withDefinition then moved.map (·.1) else []
  let mut kept : Array (String × Edit) := (← namespaceEdits scan nsMoves).map ("a namespace slot", ·)
  let mut failures := #[]
  for r in renames do
    let (edits, failed) := renameEdits scan r withDefinition survivor moved nsMoves removed
    failures := failures ++ failed
    for edit in edits do
      match kept.find? fun (_, other) => other.start == edit.start && other.stop == edit.stop with
      | some (first, other) =>
          if other.replacement != edit.replacement then
            throw s!"`{first}` and `{r.declName}` both rename the site on line \
              {edit.line}, to `{other.replacement}` and `{edit.replacement}`; run those two \
              renames separately"
      | none => kept := kept.push (r.declName, edit)
  return (dropOpenEntries scan (kept.map (·.2)), failures)

private def reportFailures (path : String) (failures : Array (Nat × String)) : IO Unit := do
  for (line, why) in failures do IO.eprintln s!"{path}:{line}: {why}"

/-- The lines `reportEdits` prints, as data: the index path collects them into the output shape a
    forked child would have produced, so both paths print the identical report. -/
private def reportLines (path source : String) (edits : Array Edit) : Array String :=
  edits.map fun edit =>
    s!"{path}:{edit.line}: {repr (String.Pos.Raw.extract source edit.start edit.stop)} -> {repr edit.replacement}"

private def reportEdits (path source : String) (edits : Array Edit) : IO Unit := do
  for line in reportLines path source edits do IO.println line

/-- Rewrite every reference in `path` named by `renames`.  The declarations' own binding sites are
    left alone; use `rename-decl` to move both.  `inPattern?` keeps only the uses in a pattern (`true`)
    or only those in a term (`false`): a use is in a pattern when a pattern of a `match` the
    elaborator ran (`patternRanges`) holds it. -/
private def renameReferences (path moduleName : String) (renames : Array Rename) (apply : Bool)
    (inPattern? : Option Bool := none) : IO UInt32 := do
  match ← scanFileFor path moduleName (renames.map namePair) with
  | .error code => return code
  | .ok scan =>
    let some (edits, failures) ←
      okOr s!"{path}: " (batchRenameEdits scan renames (withDefinition := false)) | return 1
    -- The old name stays, so each site is an edit of its own: the sites with a spelling are written,
    -- and the file still exits 1 for the ones without.
    reportFailures path failures
    let failed : UInt32 := if failures.isEmpty then 0 else 1
    let pats := scan.patterns
    let (inP, inT) := edits.partition fun e => pats.any fun r => r.start ≤ e.start && e.stop ≤ r.stop
    if inPattern?.isSome then
      IO.println s!"{path}: {inT.size} use(s) in term position, {inP.size} in pattern position"
    let edits := match inPattern? with | some true => inP | some false => inT | none => edits
    if edits.isEmpty then
      if failures.isEmpty then IO.println s!"{path}: no reference to {renameList renames}"
      return failed
    reportEdits path scan.source edits
    unless apply do IO.println "preview only; pass --apply to write"; return failed
    let updated := applyEdits scan.source (independentEdits edits).1
    IO.FS.writeFile path updated
    let restore (why : String) : IO UInt32 := do
      IO.FS.writeFile path scan.source
      IO.eprintln s!"{path}: renaming {renameList renames} {why}; restored"
      return 1
    let some env ← importsEnv? path updated | restore "does not load its imports"
    -- The check elaborates against the imports' builds.  A target they do not declare (its declaration
    -- moved in a source not built since) fails it whatever the edit, so the build of the changed modules,
    -- which builds that source first (`forkPerFile`'s `buildChanged`), is this file's check instead.
    let absent := renames.filterMap fun r =>
      let n := parseName r.replacement
      if env.contains n || env.contains (mkPrivateName env n) then none else some n
    if absent.isEmpty then
      let errors ← elaborationErrors env path updated
      for (_, e) in errors do IO.eprintln s!"{path}: {e}"
      unless errors.isEmpty do return ← restore "does not elaborate"
    else
      IO.println s!"{path}: the imports' builds do not declare {", ".intercalate (absent.toList.map (s!"`{·}`"))}; \
        the build of the changed modules checks this file"
    IO.println s!"applied {edits.size} rename(s) to {path}"
    return failed

/-- Everything `lake` writes for the module compiled from `path`.  A build under a rolled-back edit
    leaves artefacts that match no source, and the `module` system makes that fatal rather than
    merely stale: a file built as a `module` produces `X.olean` PLUS `X.olean.server` and
    `X.olean.private`, and nothing deletes the parts when the source goes back to a plain module and
    `X.olean` is rewritten in the one-file format.  Lean's loader then reads the parts as if they
    described the new `X.olean`, walks the header as though it were objects, and the import NEVER
    RETURNS — measured on this repository as a batch that ran for hours before it was killed.

    So a restore deletes the WHOLE set, never a subset: an `.olean` in `module` format whose parts
    are gone fails to load just as surely, with `missing data file for module X`. -/
private def buildArtefacts (path : String) : IO (Array String) := do
  match ← moduleNameOf? path with
  | .error _ => pure #[]
  | .ok moduleName =>
    let base := Db.buildDir ++ "/" ++ moduleName.replace "." "/"
    pure (#[".olean", ".olean.hash", ".olean.server", ".olean.private", ".ilean", ".trace"].map (base ++ ·))

/-- Delete the artefacts of every path the failed build actually compiled AS A MODULE, and only
    those: the split parts are the evidence, and a module the build never reached still has the
    one-file `.olean` its restored source produced.  The distinction is worth making because the
    `.ilean` goes with the rest, and the index cannot place a declaration without it — deleting the
    whole batch's artefacts costs a whole-repository rebuild before the next attempt can run. -/
private def dropBuildArtefacts (paths : Array String) : IO Unit := do
  for path in paths do
    let artefacts := ← buildArtefacts path
    let split ← artefacts.filterM fun artefact => do
      pure ((artefact.endsWith ".olean.server" || artefact.endsWith ".olean.private") &&
        (← System.FilePath.pathExists (System.FilePath.mk artefact)))
    if split.isEmpty then continue
    for artefact in artefacts do
      if ← System.FilePath.pathExists artefact then IO.FS.removeFile artefact

/-- Refuse to work in a build tree that already holds the debris above: an `X.olean.server` whose
    source is not a `module`.  Importing such a module never returns, so every operation that
    elaborates would hang with no diagnostic — the check costs one directory walk and names the
    files to delete.  A rolled-back batch cleans up after itself, but a run killed mid-build does
    not, so the guard has to stand in front of the operations rather than only behind them. -/
private def staleSplitParts : IO Bool := do
  let buildDir : System.FilePath := Db.buildDir
  unless ← buildDir.isDir do return false
  let prefixLength := buildDir.toString.length + 1
  let mut stale := #[]
  for part in ← filesEndingIn buildDir ".olean.server" do
    let source := (part.dropEnd ".olean.server".length |>.drop prefixLength).toString ++ ".lean"
    let built ← if ← System.FilePath.pathExists source then
        pure (sourceIsModule (← IO.FS.readFile source)) else pure false
    unless built do stale := stale.push source
  unless stale.isEmpty do
    IO.eprintln <| s!"{stale.size} module(s) have `.olean.server`/`.olean.private` parts but a source \
      that is not a `module`:\n" ++
      String.intercalate "\n" (stale.toList.map ("  " ++ ·)) ++
      "\nImporting one never returns — Lean reads the stale parts as if they described the current \
      `.olean`.\nDelete each module's WHOLE artefact set (`.olean`, `.olean.hash`, `.olean.server`, \
      `.olean.private`, `.ilean`, `.trace`) and rebuild; deleting only the parts leaves \
      `missing data file for module X`."
  return !stale.isEmpty

/-- Relay the children's output on the parent's own streams and give back the worst exit code. -/
private def reportOutputs (outputs : Array IO.Process.Output) : IO UInt32 := do
  let mut status : UInt32 := 0
  for output in outputs do
    unless output.stdout.isEmpty do IO.print output.stdout
    unless output.stderr.isEmpty do IO.eprint output.stderr
    if output.exitCode != 0 then status := output.exitCode
  return status

/-- The children's environment, told when this run scans by elaborating (`--no-index`). -/
private def childEnvFor : IO (Array (String × Option String)) := do
  let env ← childEnv
  return if ← elaborateSites.get then env.push ("LEAN_REFACTOR_FORCE_ELAB", some "1") else env

/-- Run one subcommand in a child process.

    The child is THIS binary (`IO.appPath`), not `lake exe lean-refactor`: lake re-resolves the
    package on every invocation, which measured 110 ms of the 305 ms a small file costs, and the
    parent is by construction the up-to-date build that a `lake exe` would have selected. -/
private def spawnSelf (args : Array String) : IO IO.Process.Output := do
  IO.Process.output { cmd := (← IO.appPath).toString, args, env := ← childEnvFor }

/-- `spawnSelf` with the child's stderr passed straight through, so a staging child's progress lines
    show while it runs instead of after it exits; its stdout is still collected. -/
private def spawnSelfStreaming (args : Array String) : IO IO.Process.Output := do
  let child ← IO.Process.spawn
    { cmd := (← IO.appPath).toString, args, stdout := .piped, stderr := .inherit, stdin := .null, env := ← childEnvFor }
  let stdout ← child.stdout.readToEnd
  return { exitCode := ← child.wait, stdout, stderr := "" }

/-- Build, once and serially, the modules of the files whose source differs from `before`, and on a
    failed build put every one of them back and build the same modules again, which rewrites the
    artefacts the failed build left of the rejected edit (`restoreAfterBuild`).  A file is a module
    lake builds when its setup names a package; one no target builds has none, and no `.olean`.
    Runs inside the `withSetups` that prepared the children's setups. -/
private def buildChanged (before : Array (String × String)) : IO UInt32 := do
  let changed ← before.filterM fun (p, s) => return (← IO.FS.readFile p) != s
  let mods ← changed.filterMapM fun (p, _) => do
    let .ok m := ← moduleNameOf? p | return none
    return if (← Elaborate.setupOf p m.toName).package?.isSome then some m else none
  if mods.isEmpty then return 0
  let args := #["lake", "build"] ++ mods
  let build ← capped args
  if build.exitCode == 0 then
    IO.println s!"built the {mods.size} module(s) the edit changed: `{" ".intercalate args.toList}`"
    return 0
  IO.eprint build.stdout; IO.eprint build.stderr
  for (p, s) in changed do IO.FS.writeFile p s
  let again ← capped args
  IO.eprintln s!"`{" ".intercalate args.toList}` failed after the edit; restored {changed.size} file(s)\
    {if again.exitCode == 0 then "" else s!", and the restored sources do not build either (exit {again.exitCode}):\n{again.stdout}{again.stderr}"}"
  return 1

/-- Run one `lean-refactor` subcommand per matching file, each in a CHILD process.

    Elaborating a file retains its whole `Environment`, so looping over a glob IN-PROCESS
    accumulates one environment per file.  Measured: a `rename --glob 'Freyd/*.lean'` over 200+
    modules reached 18.3 GB resident and was OOM-killed.  A child per file hands the memory back at
    every step, and one file's failure no longer takes the run down.
    With `apply` each child writes its own file and builds nothing; the modules they changed are
    built here, once, after the last child (`buildChanged`), so the next command reads `.olean`s
    of the sources as written.  `scanFor?` names the renames each child scans its file for, whose index
    rows are read here first (`prefetchScans`). -/
private def forkPerFile (pattern : String) (childArgs : String → Array String) (apply : Bool)
    (mentioning : Array String := #[]) (selection? : Option (Array String) := none)
    (scanFor? : Option (Array (Name × Name)) := none) : IO UInt32 := do
  if ← staleSplitParts then return 1
  let selected ← match selection? with
    | some files => pure files
    | none => selectedFiles pattern mentioning
  if selected.isEmpty then return 1
  withSetups selected do
    if let some renames := scanFor? then prefetchScans selected renames
    let before ← if apply then selected.mapM fun (p : String) => return (p, ← IO.FS.readFile p) else pure #[]
    let status ← reportOutputs (← mapFilesParallel (← scanJobs) selected fun path => spawnSelf (childArgs path))
    return max status (← buildChanged before)

/-- Refresh the target repository's index and return its database path.  `none` only when the
    repository has no build directory, so there is no index to refresh (the callers elaborate per file);
    every failure of the index itself (the refresh throws, a stale split part, a Quack server out of
    reach) propagates and the command exits non-zero.  `strict` is for the read-only reports, which
    answer from the rows alone: a module edited since its build then fails, where an edit command
    is told the names and proceeds (`Index.freshen`). -/
private def refreshedIndex? (strict := false) : IO (Option String) := do
  let buildDir := Db.buildDir
  unless ← System.FilePath.isDir buildDir do
    IO.eprintln s!"refactor index unavailable: {buildDir} does not exist; \
      falling back to per-file elaboration"
    return none
  -- BEFORE the refresh, which imports every stale module: an orphaned split part makes that import
  -- spin in `compacted_region::read` and never return.  `stagedGlob` runs the same guard for its
  -- verify build, but a driver consults the index FIRST, so the guard there is reached only after
  -- the hang it was written to prevent — measured at 37 minutes of a `modularize --glob` that had
  -- printed nothing.
  if ← staleSplitParts then throw <| IO.userError "the index was not refreshed: stale split parts (listed above)"
  let repo ← Db.locate
  -- Every package, not only this one: the query reads them all.  On stderr, so a query's own
  -- output stays parseable.  A failure propagates: a fallback would answer from per-file elaboration
  -- and hide the cause (a Quack server out of reach of the sandbox surfaced as a later unrelated error).
  _ ← Index.freshen repo #[] strict builtIn IO.eprintln
  pure (some repo.db)

/-- The files a rename of `declNames` can edit, read off the index instead of elaborating every file
    whose text holds the short name — measured on a two-name rename, 46 of 76 such files (61% of the
    bytes) were elaborated only to report "no reference".  A module the index covers is staged when
    its rows say `renameEdits` or `namespaceEdits` has something to do there:
    * it records a use of a name (`use_site`), declares it, or depends on it without naming it;
    * an identifier the info trees left unrecorded resolves to a name (`src_ref`: `unfold`'s
      arguments, template bodies — the third clause of `renameEdits`, resolved at extraction);
    * a namespace the batch moves (a renamed name that prefixes another) is in force (`open_ns`).
    Text says nothing about a covered module: a local `n` and a field `x.n` hold the short name of
    `S.n` as text, and the elaboration that recorded them already said what they are.
    A file the index cannot speak for — never built, its source newer than its `.ilean`, or no
    syntax rows — keeps the text filter, which over-selects but never misses. -/
private def indexedFiles (dbPath pattern : String) (declNames : Array String) : IO (Array String) := do
  let matched ← selectedFiles pattern
  if matched.isEmpty then return matched
  let lastNames : Array String := declNames.map fun d => match parseName d with | .str _ s => s | _ => d
  let mentions (source : String) := lastNames.any fun last => source.contains last
  let sources ← Query.moduleSources dbPath
  let mut named : Std.HashSet String := {}
  for d in declNames do
    for (m, _) in ← Query.useModules dbPath d do named := named.insert m
    for (m, _) in ← Query.declaringModules dbPath d do named := named.insert m
    for m in ← Query.silentDependents dbPath d do named := named.insert m
    for m in ← Query.namingModules dbPath d do named := named.insert m
    -- `batchRenameEdits`' `nsMoves`, over-approximated: the replacement is not needed to know WHICH files.
    if declNames.any fun e => e != d && (parseName d).isPrefixOf (parseName e) then
      for m in ← Query.scopeModules dbPath d do named := named.insert m
  let mut byIndex := #[]
  let mut byText := #[]
  let mut unrowed : Array (String × String) := #[]
  -- a name literal `` `a.b `` is no reference: a module is named where one of its literals spells a renamed name
  let literal ← Query.literalRanges dbPath
  let spellsOld (m source : String) := (literal.getD m #[]).any fun (b0, b1) =>
    (Syntax.decodeNameLit (String.Pos.Raw.extract source ⟨b0⟩ ⟨b1⟩)).any fun n => declNames.any (parseName · == n)
  for path in matched do
    let covered ← match ← moduleNameOf? path with
      | .ok m => pure (if sources.contains m && (← builtFromSource path) then some m else none)
      | .error _ => pure none
    match covered with
    | none => if mentions (← IO.FS.readFile path) then byText := byText.push path
    | some m =>
      if named.contains m || (literal.contains m && spellsOld m (← IO.FS.readFile path)) then byIndex := byIndex.push path
      else unrowed := unrowed.push (path, m)
  -- A covered module without syntax rows has no `src_ref`/`open_ns` either: the index cannot speak for it.
  unless unrowed.isEmpty do
    let list := String.intercalate ", " (unrowed.toList.map fun (_, m) => s!"'{Db.escaped m}'")
    let withRows ← Db.queryRows dbPath s!"select m.name as m from module m where m.name in ({list})
and exists (select 1 from syntax_node n where n.module = m.id)" (·.getObjValAs? String "m" |>.toOption)
    for (path, m) in unrowed do
      unless withRows.contains m do
        if mentions (← IO.FS.readFile path) then byText := byText.push path
  let keep : Std.HashSet String := (byIndex ++ byText).foldl (·.insert ·) {}
  let selected := matched.filter keep.contains
  IO.println s!"staging {selected.size} of {matched.size} file(s) matching `{pattern}`: {byIndex.size} \
    the index records a use, declaration, dependency, unrecorded identifier or moved namespace in, \
    {byText.size} by text (not covered by the index: unbuilt, edited since, or no syntax rows)"
  if selected.isEmpty then
    IO.eprintln s!"no file matching `{pattern}` refers to {String.intercalate ", " declNames.toList}"
  return selected

/-- The files every command that rewrites the uses of `declNames` stages (rename, collapse, notate,
    infix, unwrap, insert-arg): from the index when there is one, so a file that only spells a short
    name it cannot resolve is never a candidate; by text under `--no-index` or when the index is
    unavailable (`refreshedIndex?` has said why), and each stage then reports such a file as not visible. -/
private def useSelection (dbPath? : Option String) (pattern : String) (declNames : Array String) :
    IO (Array String) :=
  match dbPath? with
  | some dbPath => indexedFiles dbPath pattern declNames
  | none => selectedFiles pattern (declNames.map shortName)


/-! ## What a name names

A command takes the thing being edited, not its kind: the tool indexes every declaration and every
module, so asking the caller which of the two a name is only asks them to repeat what the index
already says.  That is why `rename` is one command over four kinds, and why `move` takes an anchor
without being told whether it is a declaration or a section.

The decision is printed in the preview's first line, so a misjudged kind is visible before `--apply`
writes anything. -/

/-- What a `rename`'s first argument names. -/
private inductive NameKind where
  | file (path : String)
  | module (name : String)
  | decl (name : String)
  | token (text : String)

private def kindWord : NameKind → String
  | .file _ => "file" | .module _ => "module" | .decl _ => "declaration" | .token _ => "token"

/-- Which of the four `name` is.  A path is decided by its extension alone; the other three are asked
    of the index, which is the only thing that KNOWS.  A name it has never heard of is a notation
    token — the one kind with no index row, a token being source text rather than a declaration, so
    an unbuilt module and a misspelt declaration land there too.  Harmless: a token rename that
    matches no atom reports exactly that.

    A name that is both a module and a declaration is refused rather than guessed — `Freyd.Cat` is a
    legitimate spelling of either.  The caller disambiguates by writing the module as its path,
    `Freyd/Cat.lean`, which needs no new flag because a path is already unambiguous. -/
private def kindOfName (dbPath? : Option String) (name : String) : IO (Except String NameKind) := do
  if name.endsWith ".lean" then return .ok (.file name)
  -- Without an index every name is taken as a declaration: that is the kind the per-file
  -- elaboration path can still handle on its own, and the only one worth guessing.
  let some dbPath := dbPath? | return .ok (.decl name)
  let isModule ← Query.isModule dbPath name
  let declared ← Query.declaringModules dbPath name
  match isModule, declared.isEmpty with
  | true, false =>
      return .error s!"`{name}` is both a module and a declaration; write the module as its path \
        ({name.replace "." "/"}.lean) to mean the module"
  | true, true => return .ok (.module name)
  | false, false => return .ok (.decl name)
  | false, true => return .ok (.token name)

/-- The repository-relative source paths that DECLARE `declName`, from the index — what a command
    needs when the caller named a declaration and no file.  Empty means the index cannot place it,
    which is a file never built; more than one means the name is declared twice. -/
private def declaringFiles (dbPath declName : String) : IO (Array String) := do
  return (← Query.declaringModules dbPath declName).map fun (_, source) => source

/-- The ONE file a declaration-editing command works on: `--in` when the caller narrowed, otherwise
    the file the index says declares `declName`.  Several files are refused rather than picked from —
    these commands edit one declaration in one place. -/
private def fileOfDecl (selector? : Option String) (declName : String) : IO (Except String String) := do
  let candidates ← match selector? with
    | some selector => selectedFiles selector
    | none => match ← refreshedIndex? with
      | some dbPath => declaringFiles dbPath declName
      | none => pure #[]
  match candidates with
  | #[path] => return .ok path
  | #[] => return .error <| match selector? with
      | some selector => s!"`--in {selector}` matched no Lean file"
      | none => s!"the index does not place `{declName}`; name its file with --in"
  | many => return .error <|
      s!"`{declName}` is in {many.size} files; pick one with --in:\n" ++
        String.intercalate "\n" (many.toList.map ("  " ++ ·))

/-- `fileOfDecl`, reported and turned into an exit code once — every declaration-editing command
    needs exactly this. -/
private def fileOf (selector? : Option String) (declName : String) : IO (Except UInt32 String) := do
  match ← fileOfDecl selector? declName with
  | .ok path => return .ok path
  | .error message => IO.eprintln message; return .error 2

/-- One warning line after a rename preview: modules that depend on `declName` without naming it
    anywhere the info trees recorded — reached only through notation or macro expansion.  No edit is
    needed there, the notation is declared once, but they must still compile: they are exactly the
    modules a rename can break without touching.  The list is `lean-refactor uses`'s job; this is
    one line. -/
private def warnSilentDependents (dbPath declName : String) : IO Unit := do
  let dependents ← Query.silentDependents dbPath declName
  unless dependents.isEmpty do
    IO.eprintln (s!"{dependents.size} module(s) depend on {declName} without naming it (notation or " ++
      s!"macro expansion); no edit is needed there, but\n" ++
      s!"  they must still compile — `lean-refactor uses {declName}` lists them")

/-- `lean-refactor uses`: what the two halves of the index each see for `declName`, as source paths
    — the modules with recorded use sites, the modules that depend without naming it, and the
    modules that name it without depending on it.  A read-only report; the caller edits files, so
    every module name is joined to its `module.source` path first. -/
private def usesReport (declName : String) : IO UInt32 := do
  let some dbPath ← refreshedIndex? (strict := true) | return 1
  let sites ← Query.useModules dbPath declName
  let dependents ← Query.dependentModules dbPath declName
  let silent ← Query.silentDependents dbPath declName
  let sources ← Query.moduleSources dbPath
  let pathOf (module : String) : String := sources.getD module module
  let used := (sites.map fun (module, count) => (pathOf module, count)).qsort (·.1 < ·.1)
  let namedWithout := sites.filter fun (module, _) => !dependents.contains module
  let namedPaths := (namedWithout.map (fun (module, _) => pathOf module)).qsort (· < ·)
  let silentPaths := (silent.map pathOf).qsort (· < ·)
  IO.println s!"{declName}: {sites.foldl (fun total (_, count) => total + count) 0} site(s) in {sites.size} module(s), {dependents.size} module(s) depend on it"
  unless used.isEmpty do
    IO.println "  used in:"
    for (path, count) in used do IO.println s!"    {path}: {count}"
  unless silentPaths.isEmpty do
    IO.println s!"  depend without naming it ({silentPaths.size}):"
    for path in silentPaths do IO.println s!"    {path}"
  unless namedPaths.isEmpty do
    IO.println s!"  name it without depending on it ({namedPaths.size}):"
    for path in namedPaths do IO.println s!"    {path}"
  return 0

/-- `lean-refactor stmt`: what every declaration whose name contains `fragment` says, as the source
    spells it.  A read-only report answered entirely from the index — the point of storing the
    signature is that no file has to be opened to read one back. -/
private def stmtReport (fragment : String) : IO UInt32 := do
  let some dbPath ← refreshedIndex? (strict := true) | return 1
  let matched ← Query.declStatements dbPath fragment
  if matched.isEmpty then
    IO.println s!"no indexed declaration's name contains `{fragment}`"
  for (name, source, line, stmt) in matched do
    IO.println s!"{source}:{line}  {name}"
    -- A signature is written over as many lines as its author chose, and they are kept.
    for text in stmt.splitOn "\n" do IO.println s!"  {text}"
  return 0

/-- `lean-refactor graph`: the dependency graph as one page that opens from the filesystem.  The
    graph is named after the repository it was built in, which is the directory the tool is run in —
    the index it reads is that repository's. -/
private def graphPage (outPath : String) : IO UInt32 := do
  let some dbPath ← refreshedIndex? (strict := true) | return 1
  let repo := (← IO.currentDir).fileName.getD "this repository"
  let (nodes, edges, hubs) ← Graph.write dbPath outPath repo
  IO.println s!"{outPath}: {nodes} declarations, {edges} edges, {hubs} hub(s) left out"
  return 0

/-! ## Moving declarations into a new module

`move-decl` splits a module: each named declaration's whole command (doc comment, attributes, an
`open … in` wrapper) leaves its file for a NEW module.  That module reopens exactly the scopes the
declaration sat in — the namespaces and sections, with the `open`s, `variable`s, `universe`s,
`set_option`s and `local` notations in force there — and imports the source with `import all`, so
private helpers and unexposed bodies stay reachable.  Fully qualified names do not change. -/

/-- Every `import` node of a parsed header, whatever its modifiers. -/
private partial def importNodes (stx : Syntax) : Array Syntax :=
  if stx.isOfKind ``Parser.Module.import then #[stx] else stx.getArgs.foldl (· ++ importNodes ·) #[]

private partial def hasAtom (val : String) (stx : Syntax) : Bool :=
  (stx.isAtom && stx.getAtomVal == val) || stx.getArgs.any (hasAtom val)

private partial def firstIdent? (stx : Syntax) : Option Name :=
  if stx.isIdent then some stx.getId else stx.getArgs.findSome? firstIdent?

/-- A command that only changes the scope later commands elaborate in, so a declaration moved out
    of that scope needs it replayed.  A `local` notation or attribute counts; a global one would be
    declared twice. -/
private def isScopeCommand (cmd : Syntax) : Bool :=
  [``Lean.Parser.Command.open, ``Lean.Parser.Command.variable, ``Lean.Parser.Command.universe,
    ``Lean.Parser.Command.set_option, ``Lean.Parser.Command.include, ``Lean.Parser.Command.omit].any
    cmd.isOfKind ||
  ((declIdName? cmd).isNone &&
    ((firstSyntaxOfKind? ``Lean.Parser.Term.attrKind cmd).map (hasAtom "local")).getD false)

/-- One enclosing scope: the command that opened it, the `end` that closes it, and the scope
    commands issued inside it so far. -/
private structure Frame where
  opener : String
  closer : String
  scope : Array String := #[]

/-- One declaration to move: its cut in the source, its text, and the scopes to reopen around it. -/
private structure Cut where
  name : Name
  range : String.Pos.Raw × String.Pos.Raw
  text : String
  opening : String
  closing : String
  deriving Inhabited

/-- The cuts of `wanted`.  A declaration with no name of its own — an anonymous `instance` — has the
    name Lean generated for it, which the elaborated environment records with its source position:
    the command whose range holds that position is the one that declared it. -/
private def cutsFor (source : String) (fileMap : FileMap) (env : Environment) (commands : Array Syntax)
    (wanted : Array Name) : Except String (Array Cut) := Id.run do
  let text (cmd : Syntax) : String := match cmd.getRange? with
    | some r => String.Pos.Raw.extract source r.start r.stop
    | none => ""
  let line (s : String) : String := if s.isEmpty then "" else s ++ "\n"
  let mut state := (Name.anonymous, ([] : List Name))
  let mut frames : Array Frame := #[{ opener := "", closer := "" }]
  let mut cuts : Array Cut := #[]
  for cmd in commands do
    let generated := wanted.find? fun n => (declIdName? cmd).isNone && cmd.isOfKind ``Lean.Parser.Command.declaration &&
      match cmd.getRange?, declRangeExt.find? env n with
      | some r, some dr => r.start ≤ fileMap.ofPosition dr.range.pos && fileMap.ofPosition dr.range.pos < r.stop
      | _, _ => false
    if let some full := (declIdName? cmd).map (state.1 ++ ·) <|> generated then
      if wanted.contains full then
        let some range := cmd.getRange? | return .error s!"`{full}` has no source range"
        cuts := cuts.push { name := full, range := wholeLines source range, text := (text cmd).trimAscii.toString
                            opening := frames.foldl (fun acc f => acc ++ line f.opener ++ f.scope.foldl (· ++ line ·) "") ""
                            closing := frames.foldr (fun f acc => acc ++ line f.closer) "" }
    if cmd.isOfKind ``Lean.Parser.Command.namespace || cmd.isOfKind ``Lean.Parser.Command.section then
      frames := frames.push { opener := text cmd, closer := "end" ++ ((firstIdent? cmd).map (s!" {·}")).getD "" }
    else if cmd.isOfKind ``Lean.Parser.Command.end then
      if frames.size > 1 then frames := frames.pop
    else if isScopeCommand cmd then
      frames := frames.modify (frames.size - 1) fun f => { f with scope := f.scope.push (text cmd) }
    state := scopeStep state cmd
  let missing := wanted.filter fun n => !cuts.any (·.name == n)
  unless missing.isEmpty do return .error s!"no declaration named {missing.toList} in this file"
  return .ok cuts

/-- The new module's text: the source's header, `public import` and `import all` of the source when nothing in the
    source needs the destination (else the source imports the destination and this would be a cycle;
    public,
    because a public statement may not name a privately imported constant; Lean refuses the two
    combined as `public import all`), then the cuts in source order,
    consecutive cuts that share their scopes reopened once. -/
private def destinationText (header sourceModule : String) (isModule importSource : Bool) (siblings : Array String)
    (cuts : Array Cut) : String := Id.run do
  let imp := if isModule then "public import" else "import"
  let src := if !importSource then "" else if isModule then s!"public import {sourceModule}\nimport all {sourceModule}\n" else s!"import {sourceModule}\n"
  let mut out := header.trimAsciiEnd.toString ++ "\n" ++ src ++
    siblings.foldl (fun acc m => acc ++ s!"{imp} {m}\n") ""
  let mut i := 0
  while i < cuts.size do
    let c := cuts[i]!
    let mut j := i + 1
    while j < cuts.size && cuts[j]!.opening == c.opening do j := j + 1
    -- The outer `section` scopes the root frame's `universe`/`open`s to this block, so the next
    -- block may replay them without redeclaring.
    out := out ++ "\nsection\n" ++ c.opening ++ "\n" ++
      String.intercalate "\n\n" ((cuts.extract i j).toList.map (·.text)) ++ "\n\n" ++ c.closing ++ "end\n"
    i := j
  return out

/-- `lean-refactor move-decl (dest decl)...`: move each declaration into its NEW destination module.
    All declarations must come from one source file.  Applying writes every file, builds the
    destinations and then the repository under `cap`, and restores everything if either fails. -/
private def moveDecls (pairs : Array (String × String)) (apply : Bool) : IO UInt32 := do
  if pairs.isEmpty then IO.eprintln "expected at least one <dest-module> <decl> pair"; return 2
  -- A destination is a module name; a `.lean` path is mapped to one the way `rename` maps a file, so no
  -- import is ever written that is not a module name.
  let mut named : Array (String × String) := #[]
  for (m, d) in pairs do
    let m' ← if m.endsWith ".lean" then
        match ← moduleNameOf? m with
        | .ok n => pure n
        | .error e => IO.eprintln s!"destination `{m}`: {e}"; return 2
      else pure m
    if m'.any fun c => c == '/' || c.isWhitespace then
      IO.eprintln s!"destination `{m}` is not a module name (no `/`, spaces); write it as `Dir.Module` or `Dir/Module.lean`"; return 2
    named := named.push (m', d)
  let pairs := named
  let mut sources : Array String := #[]
  for (_, d) in pairs do
    match ← fileOf none d with
    | .ok p => unless sources.contains p do sources := sources.push p
    | .error code => return code
  let #[sourcePath] := sources
    | IO.eprintln s!"the declarations come from {sources.size} files {sources}; one run splits one source"
      return 2
  let some sourceModule ← okOr "" (← moduleNameOf? sourcePath) | return 2
  initSearchPath (← findSysroot) (← targetSearchPath)
  let (source, fileMap, commands, env) ← elaborateFile sourcePath
  let some cuts ← okOr s!"{sourcePath}: " (cutsFor source fileMap env commands (pairs.map (parseName ·.2))) | return 1
  -- A constant belongs to the cut whose command declared it: by its own declaration range, else by its
  -- nearest ancestor that is a cut or has a range (`rec`, `match_1`, `eq_1`). A name prefix alone is not
  -- ownership: `S.f`, declared beside a moved structure `S`, stays.
  let rangeOf (a : Name) := declRangeExt.find? env a <|> declRangeExt.find? env (mkPrivateName env a)
  let cutAt (r : DeclarationRanges) : Option Cut :=
    let p := fileMap.ofPosition r.range.pos
    cuts.find? fun c => c.range.1 ≤ p && p < c.range.2
  let ownerOf (n : Name) : Option String :=
    let cs := ((privateToUserName? n).getD n).components
    let ancestors := (List.range cs.length).reverse.map fun k => (cs.take (k + 1)).foldl (· ++ ·) Name.anonymous
    let decided : Option (Option Cut) := match declRangeExt.find? env n with
      | some r => some (cutAt r)
      | none => ancestors.findSome? fun a =>
          match cuts.find? (fun (c : Cut) => c.name == a), rangeOf a with
          | some c, _ => some (some c)
          | none, some r => some (cutAt r)
          | none, none => none
    decided.join.bind fun (c : Cut) => (pairs.find? fun (p : String × String) => parseName p.2 == c.name).map (·.1)
  -- Each destination imports every other destination one of its constants uses.
  let mut siblings : Std.HashMap String (Array String) := {}
  for (n, ci) in env.constants.map₂.toList do
    let some d := ownerOf n | continue
    for u in ci.getUsedConstantsAsSet do
      let some d' := ownerOf u | continue
      unless d' == d || (siblings.getD d #[]).contains d' do siblings := siblings.insert d ((siblings.getD d #[]).push d')
  -- A split source that still uses a moved constant must import the destination, so the destination
  -- cannot import the source back; it then keeps only the source's own imports.
  let localConsts := env.constants.map₂.toList
  let usesMoved := localConsts.any fun (n, ci) => (ownerOf n).isNone && ci.getUsedConstantsAsSet.any fun u => (ownerOf u).isSome
  if usesMoved then
    for (n, ci) in localConsts do
      if (ownerOf n).isNone then continue
      let some u := ci.getUsedConstantsAsSet.toList.find? fun u => (ownerOf u).isNone && env.constants.map₂.contains u | continue
      IO.eprintln (s!"`{n}` uses `{u}`, which stays in {sourcePath}, while {sourcePath} uses the moved declarations: " ++
        s!"the new module would import the source and the source the new module; move `{u}` too")
      return 1
  let inputCtx := Parser.mkInputContext source sourcePath
  let (header, _, _) ← Parser.parseHeader inputCtx
  let headerText := match header.raw.getPos?, header.raw.getTailPos? with
    | some s, some e => String.Pos.Raw.extract source s e
    | _, _ => ""
  let dests := pairs.foldl (fun acc (m, _) => if acc.contains m then acc else acc.push m) #[]
  let mut written : Array (String × String) := #[]
  for dest in dests do
    let some path ← okOr "" (modulePath dest) | return 2
    if ← System.FilePath.pathExists path then
      IO.eprintln s!"{dest}: {path} already exists; move-decl creates its destination"; return 2
    let mine := cuts.filter fun c => pairs.any fun (m, d) => m == dest && parseName d == c.name
    for c in mine do
      IO.println s!"{sourcePath}:{(fileMap.toPosition c.range.1).line}: move `{c.name}` → {path}"
    for s in siblings.getD dest #[] do IO.println s!"{path}: import {s}"
    written := written.push (path, destinationText headerText sourceModule (sourceIsModule source) (!usesMoved) (siblings.getD dest #[]) mine)
  -- A module that imported the source keeps seeing every declaration it saw: it imports each
  -- destination too, right after its import of the source.  Narrowing these is a later pass.
  let mut importers : Array (String × String × Array Edit) := #[]
  let dbPath := (← Db.locate).db
  -- The path from the index, not from the module name: an importer may sit in another package.
  let indexed ← Query.moduleSources dbPath
  for (m, imported) in (← Query.importEdges dbPath).toList do
    unless imported.contains sourceModule do continue
    let some path := indexed[m]? | IO.eprintln s!"{m}: the index records its imports but no source; run `lean-refactor index`"; return 2
    let text ← IO.FS.readFile path
    let inputCtx := Parser.mkInputContext text path
    let (hdr, _, _) ← Parser.parseHeader inputCtx
    let some node := (importNodes hdr).find? fun n => n.getArgs.any fun a => a.isIdent && a.getId.toString == sourceModule
      | IO.eprintln s!"{path}: the index says it imports {sourceModule}, its header does not"; return 1
    let some r := node.getRange? | IO.eprintln s!"{path}: `import {sourceModule}` has no source range"; return 1
    let next := inputCtx.fileMap.ofPosition ⟨(inputCtx.fileMap.toPosition r.start).line + 1, 0⟩
    -- Same visibility as the import it sits beside: a `public` re-export the importer never had
    -- would widen what its own importers see, and with it what rebuilds them.
    let imp := if hasAtom "public" node then "public import" else "import"
    IO.println s!"{path}: {imp} {dests.toList}"
    let added := dests.foldl (fun acc d => acc ++ s!"{imp} {d}\n") ""
    importers := importers.push (path, text, #[({ start := next, stop := next, line := 0, replacement := added } : Edit)])
  -- The source gets the same import form as its own imports use, after the last of them.
  let mut sourceImport : Array Edit := #[]
  if usesMoved then
    let nodes := importNodes header
    let imp := if sourceIsModule source && nodes.any (hasAtom "public") then "public import" else "import"
    let lines := dests.foldl (fun acc d => acc ++ s!"{imp} {d}\n") ""
    IO.println s!"{sourcePath}: {imp} {dests.toList}"
    -- No import yet: the header is empty or only `module`, so the imports go at its end.
    sourceImport := match nodes.back?.bind (·.getRange?.map (·.stop)) with
      | some after =>
        let next := inputCtx.fileMap.ofPosition ⟨(inputCtx.fileMap.toPosition after).line + 1, 0⟩
        #[{ start := next, stop := next, line := 0, replacement := lines }]
      | none =>
        let tail := header.raw.getTailPos?.getD 0
        #[{ start := tail, stop := tail, line := 0, replacement := if tail.byteIdx == 0 then lines ++ "\n" else "\n" ++ lines }]
  unless apply do
    IO.println s!"{cuts.size} declaration(s) into {written.size} new file(s), {importers.size} importer(s); preview only, pass --apply to write"
    return 0
  IO.FS.writeFile sourcePath (applyEdits source (cuts.map (fun c => ({ start := c.range.1, stop := c.range.2, line := 0 } : Edit)) ++ sourceImport))
  for (path, text) in written do
    if let some dir := (path : System.FilePath).parent then IO.FS.createDirAll dir
    IO.FS.writeFile path text
  for (path, text, edits) in importers do IO.FS.writeFile path (applyEdits text edits)
  IO.println s!"moved {cuts.size} declaration(s); building {dests.toList} and then the capped repository..."
  (← IO.getStdout).flush
  let destBuild ← capped (#["lake", "build"] ++ dests)
  let build ← if destBuild.exitCode == 0 then repositoryBuild else pure destBuild
  if build.exitCode == 0 then IO.println "destination and whole-repository builds passed after the move"; return 0
  IO.FS.writeFile sourcePath source
  for (path, text, _) in importers do IO.FS.writeFile path text
  for (path, _) in written do IO.FS.removeFile path
  dropBuildArtefacts (written.map (·.1))
  unless build.stdout.isEmpty do IO.eprintln build.stdout
  unless build.stderr.isEmpty do IO.eprintln build.stderr
  discard repositoryBuild
  IO.eprintln "build failed after moving the declarations; source restored and new files deleted"
  return 1

/-! ## Removing imports

`remove-import` deletes named imports from named modules.  Each import is found by Lean's own
header parser — the `import` node whose module name is the one named — never by matching text, so
`public import`, `meta import`, `import all` and a trailing comment are all the same node.  The
deletion is the node's whole line, and only when the parser's trivia say nothing else is on it. -/

/-- The edits deleting `targets` from the header of `source`, one whole line each. -/
private def removeImportEdits (path source : String) (targets : Array Name) :
    IO (Except String (Array Edit)) := do
  let inputCtx := Parser.mkInputContext source path
  let (header, _, messages) ← Parser.parseHeader inputCtx
  if messages.hasErrors then
    let rendered ← messages.toList.mapM (·.toString)
    return .error s!"{path}: the header does not parse\n{String.intercalate "" rendered}"
  let fileMap := inputCtx.fileMap
  let nodes := importNodes header
  let mut edits : Array Edit := #[]
  for target in targets do
    let some node := nodes.find? fun n => n.getArgs.any fun a => a.isIdent && a.getId == target
      | return .error s!"{path}: no `import {target}` in its header"
    let some r := node.getRange? | return .error s!"{path}: `import {target}` has no source range"
    let pos := fileMap.toPosition r.start
    let next := fileMap.ofPosition ⟨pos.line + 1, 0⟩
    -- The trailing trivia of the node's last token must reach the next line, so nothing but
    -- whitespace or a comment about this import shares its line; column 0 says nothing precedes it.
    let reaches := match node.getTailInfo with
      | .original _ _ trailing _ => trailing.stopPos.byteIdx ≥ next.byteIdx
      | _ => false
    unless pos.column == 0 && reaches do
      return .error s!"{path}:{pos.line}: `import {target}` shares its line with other syntax"
    edits := edits.push { start := r.start, stop := next, line := pos.line, replacement := "" }
  return .ok edits

/-- `lean-refactor remove-import (module import)...`: delete each named import, then verify with the
    capped repository build and restore every file if it fails. -/
private def removeImports (pairs : List String) (apply : Bool) : IO UInt32 := do
  let rec group : List String → Except String (Array (String × Array Name))
    | [] => .ok #[]
    | [m] => .error s!"`{m}` has no import to remove; arguments are (module import) pairs"
    | m :: i :: rest => do
        let acc ← group rest
        match acc.findIdx? (·.1 == m) with
        | some k => pure (acc.modify k fun (m, is) => (m, #[parseName i] ++ is))
        | none => pure (#[(m, #[parseName i])] ++ acc)
  let some groups ← okOr "" (group pairs) | return 2
  if groups.isEmpty then IO.eprintln "expected at least one <module> <import> pair"; return 2
  let mut staged : Array (String × String × Array Edit) := #[]
  for (moduleName, targets) in groups do
    let some path ← okOr "" (modulePath moduleName) | return 2
    unless ← System.FilePath.pathExists path do IO.eprintln s!"{moduleName}: {path} does not exist"; return 2
    let source ← IO.FS.readFile path
    let some edits ← okOr "" (← removeImportEdits path source targets) | return 1
    for e in edits do
      IO.println s!"{path}:{e.line}: remove {repr (String.Pos.Raw.extract source e.start e.stop)}"
    staged := staged.push (path, source, edits)
  let count := staged.foldl (· + ·.2.2.size) 0
  unless apply do IO.println s!"{count} import(s) in {staged.size} file(s); preview only, pass --apply to write"; return 0
  for (path, source, edits) in staged do IO.FS.writeFile path (applyEdits source edits)
  IO.println s!"removed {count} import(s) from {staged.size} file(s); verifying the capped repository build..."
  (← IO.getStdout).flush
  let build ← repositoryBuild
  if build.exitCode == 0 then IO.println "whole-repository build passed after removing the imports"; return 0
  for (path, source, _) in staged do IO.FS.writeFile path source
  unless build.stdout.isEmpty do IO.eprintln build.stdout
  unless build.stderr.isEmpty do IO.eprintln build.stderr
  discard repositoryBuild
  IO.eprintln "whole-repository build failed after removing the imports; every file restored"
  return 1

/-! ## Adopting the module system

`module` is opt-in per file, and adopting it takes three edits at once: the `module` keyword, every
`import` turned into a `public import`, and `public` on each declaration something outside the file
names.  The index answers the third — every `dep` edge whose using module is not the declaring one —
and the first two are line-oriented.

Every import becomes public, which is exactly what an import means today: without the module system
it is transitively visible to everything downstream, so making them all public preserves the
current meaning. Narrowing them is a separate pass, and once a repository is on the module system
`lake shake` is the tool for it.

The edits cannot disturb each other, because none of them is a line number. Each is a byte range
into the source as read; `independentEdits` refuses any pair that overlaps; and `applyEdits` sorts
DESCENDING on `start` and folds, so every edit still to be applied points exactly where it did when
it was computed.

Nothing here is imported.  Where each declaration begins — and where its attribute bracket and its
modifiers end — the index answers from the `syntax_node` table, which the same build that produced
the `.olean` also produced, so the whole operation is a scan of the source plus one query.  The
only text scan left is the imports, which are line-oriented, and a file whose source is newer than
its `.ilean` is elaborated instead of trusting a stale tree. -/

/-- The edits that put one file on the module system, as byte ranges into `source`, with the report
    line.  With `checkImports`, refuse an import that is not yet a module — right for one file,
    wrong for a batch, where the whole set becomes a module together and only the final build can
    judge.  `sites` are the 0-based LSP positions of the declarations the index says something
    outside the file names; `decls` are the same file's declarations as its command tree reads
    them, and every site is resolved against them by name. -/
private def modularizeEdits (path source : String) (nodes : Array SyntaxRows.Node)
    (sites : Array (String × Nat × Nat × Bool)) (decls : Array SyntaxQuery.Decl)
    (checkImports : Bool) : IO (Except String (Array Edit × String)) := do
  let lines := source.splitOn "\n"
  if sourceIsModule source then
    return .error s!"{path}: already on the module system"
  let mut edits : Array Edit := #[]
  let mut offset : String.Pos.Raw := ⟨0⟩
  let mut imports := 0
  for line in lines do
    -- Line-oriented and exact, as `rename-module`'s import edits are: only a module name follows the
    -- keyword, so no docstring or declaration can match.
    if line.trimAsciiStart.toString.startsWith "import " then
      -- A module name has no space, so the token is the whole name even when a trailing comment
      -- follows it — `import AOP.A4_2  -- entire_id_le` names `AOP.A4_2`, and the old read kept
      -- the comment, building a path that did not exist and letting the gate pass silently.
      let imported := String.takeWhile
        ((line.trimAscii.toString.drop "import ".length).trimAsciiStart.toString) (fun c => c != ' ')
      -- `cannot import non-`module` X from `module`` — the conversion is not per-file: a file can
      -- only become a module once everything it imports already is one, so the repository has to be
      -- walked bottom-up through the import graph.  An import whose source is not in this repository
      -- is Lean's own, which is already on the module system.  A batch skips the check: the whole
      -- set becomes a module together, so it would only refuse files that the set itself fixes.
      if checkImports then
        let importedPath := System.FilePath.mk (imported.replace "." "/" ++ ".lean")
        if ← System.FilePath.pathExists importedPath then
          unless sourceIsModule (← IO.FS.readFile importedPath) do
            return .error s!"{path}: `{imported}` ({importedPath}) is not a `module` yet, and a module \
              cannot import one that is not; convert it first"
      -- The keyword and the first import's `public` are ONE edit, not two. Two zero-width edits at
      -- the same offset do not overlap, so `independentEdits` accepts both, and `applyEdits` sorts
      -- on `start` alone — leaving their order to the sort, which wrote `public module` half the
      -- time and broke every file that had it.
      let header := if imports == 0 then "module\n\npublic " else "public "
      edits := edits.push { start := offset, stop := offset, line := 0, replacement := header }
      imports := imports + 1
    offset := ⟨offset.byteIdx + line.utf8ByteSize + 1⟩
  -- A root module imports nothing, so there is no import line to hang the keyword on; it goes at the
  -- very start, above the banner comment, which is the only position that needs no parsing.
  if imports == 0 then
    edits := edits.push { start := ⟨0⟩, stop := ⟨0⟩, line := 0, replacement := "module\n\n" }
  let fileMap := FileMap.ofString source
  -- Sites are resolved to declarations FIRST, and a declaration reached twice is marked once.  The
  -- index reports a site per NAME, and several names land on one declaration: every field, ctor and
  -- recursor of a structure is its own row and `memberOf` sends them all to the structure.  Writing
  -- one edit per site made `AOP/A5_1` report 11 marks for the 6 declarations it has, and — worse —
  -- two sites disagreeing about exposure would emit two DIFFERENT edits at one offset, which
  -- `independentEdits` refuses, failing the file for a disagreement that concerns two different
  -- declarations.  Exposure is a union: a member's taint says nothing about its parent's body, so it
  -- must not veto, and an exposure that turns out wrong fails the build loudly.
  let mut resolved : Std.HashMap Nat (SyntaxQuery.Decl × Bool) := {}
  for (declName, line, column, exposable) in sites do
    -- The tree is what the source actually writes, and the index's name is checked against it: a
    -- name the tree does not know means the index describes a source edited since its build, and
    -- `public ` written at a position that has moved lands in front of the WRONG declaration —
    -- valid syntax, so no build would catch it.  The index's (line, column) is only the tiebreak
    -- for a name written twice in one file.
    -- `matchDecl` is name-primary; `memberOf` extends it to the fields, constructors, and
    -- recursors the index names — sites whose parent declaration is the thing that must be
    -- marked, since a public structure or inductive publishes its members.
    let decl := match SyntaxQuery.matchDecl decls declName line column fileMap with
      | some decl => some decl
      | none => SyntaxQuery.memberOf decls declName
    match decl with
    | none =>
        -- Neither a declaration of this file nor a member of one: either the index describes a
        -- source that has since been edited, or the name the file no longer contains.  The old
        -- pass tolerated the second when the word at the recorded position still belonged to the
        -- name — a field of a structure the index has not caught up with — and a position that
        -- says nothing about the name is exactly the stale index worth a rebuild.
        let byte := (fileMap.lspPosToUtf8Pos ⟨line, column⟩).byteIdx
        if (declName.splitOn ".").contains (SyntaxQuery.wordAt nodes source byte) then pure ()
        else return .error s!"{path}:{line + 1}: the index puts `{declName}` where the source has \
          no matching declaration; rebuild before marking it"
    | some decl =>
        -- The source fixes the visibility itself, and what it wrote wins.
        unless decl.visibility != "" do
          -- `public` says the NAME is visible downstream, `@[expose]` that the BODY is, and the two
          -- travel together here: the public set is closed under what a public body mentions, so
          -- exposing exactly it leaves no exposed body naming an unexposed constant.  A `theorem`
          -- is never exposed — proof irrelevance means no downstream elaboration needs its value —
          -- and Lean refuses the attribute on anything but a `def`, which `abbrev` and `instance`
          -- are.  A body that names a `private` constant cannot be published at all, so it stays
          -- unexposed.
          let exposed := exposable && #["def", "abbrev", "instance"].contains decl.keyword
          resolved := resolved.insert decl.kw
            (decl, exposed || (resolved.get? decl.kw |>.any (·.2)))
  for (_, decl, exposed) in resolved.toArray do
    -- Two attribute brackets in a row do not parse, so an existing one is joined rather than
    -- preceded.  `@[simp, expose] public theorem` is the shape Lean accepts.
    match (if exposed then decl.attributes.map (·.2 - 1) else none) with
    | some bracket =>
        edits := edits.push
          { start := ⟨bracket⟩, stop := ⟨bracket⟩, line := 0, replacement := ", expose" }
        edits := edits.push
          { start := ⟨decl.slot⟩, stop := ⟨decl.slot⟩, line := 0, replacement := "public " }
    | none =>
        -- ONE edit, not two at one offset: two zero-width edits there have no order, which is the
        -- mistake that once wrote `public module`.
        let header := if exposed then "@[expose] public " else "public "
        edits := edits.push
          { start := ⟨decl.slot⟩, stop := ⟨decl.slot⟩, line := 0, replacement := header }
  return .ok (edits,
    s!"{path}: `module`, {imports} public import(s), {resolved.size} public declaration(s)")

/-- `lean-refactor modularize`: put one file on the module system, verifying that it still
    elaborates. Visibility is the only thing here the index decides, and it decides it from the
    dependency edges — a declaration is public exactly when something outside this file names it. -/
private def modularize (path : String) (apply : Bool) : IO UInt32 := do
  let some dbPath ← refreshedIndex? | return 1
  let source ← IO.FS.readFile path
  let moduleName ← moduleNameOfPath path
  -- The tree the index holds is as new as the `.olean` it was built with, and the staleness guard
  -- is `builtFromSource`: a source edited since the last build is elaborated
  -- in this process instead of being marked at positions that have moved.
  let nodes ← if ← builtFromSource path then SyntaxQuery.nodesOfModule dbPath moduleName
    else SyntaxQuery.nodesOfFile path moduleName
  let decls := SyntaxQuery.declarationsOf nodes source
  let sites ← Query.publicDeclSites dbPath moduleName (SyntaxQuery.instanceLinesOf decls source)
  let some (edits, summary) ←
    okOr "" (← modularizeEdits path source nodes sites decls true) | return 1
  IO.println summary
  let (selected, deferred) := independentEdits edits
  if deferred != 0 then
    IO.eprintln s!"{path}: refusing {deferred} overlapping edit(s)"
    return 1
  unless apply do IO.println "preview only; pass --apply to write"; return 0
  let updated := applyEdits source selected
  IO.FS.writeFile path updated
  initSearchPath (← findSysroot) (← targetSearchPath)
  unless ← fileElaboratesCleanly path updated do
    IO.FS.writeFile path source
    IO.eprintln s!"{path}: the modularised source does not elaborate; restored"
    return 1
  IO.println s!"applied {selected.size} edit(s) to {path}"
  return 0

/-- Stage one file for the batch driver: the edits go to `stagePath`, never to `path`, and the
    report comes back in the shape `stagedGlob` collects.  Exit 3 means the file is already a
    module, which is not a failure for a batch.  There is no per-file verify: mid-batch a converted
    file's imports are not yet rebuilt, so the one repository build at the end is the gate.
    Staging itself elaborates nothing — the tree the edits read came from the index or a
    `syntax-rows` child — so there is no `Environment` to hand back. -/
private def modularizeStage (path stagePath : String) (nodes : Array SyntaxRows.Node)
    (sites : Array (String × Nat × Nat × Bool)) (decls : Array SyntaxQuery.Decl) :
    IO IO.Process.Output := do
  let source ← IO.FS.readFile path
  match ← modularizeEdits path source nodes sites decls false with
  | .error message =>
      if message.endsWith "already on the module system" then
        return { stdout := message ++ "\n", stderr := "", exitCode := 3 }
      return { stdout := "", stderr := message ++ "\n", exitCode := 1 }
  | .ok (edits, summary) =>
      let (selected, deferred) := independentEdits edits
      if deferred != 0 then
        return { stdout := "", stderr := s!"{path}: refusing {deferred} overlapping edit(s)\n",
                 exitCode := 1 }
      IO.FS.writeFile stagePath (applyEdits source selected)
      return { stdout := summary ++ "\n", stderr := "", exitCode := 0 }

/-- `lean-refactor dup`: pieces of source the repository writes more than once.

    The key is the SYNTAX TREE, which is the one thing an elaborated term cannot report.  A `by`
    block reaches the `.olean` as the term its tactics produced, so two copies of one tactic script
    run against slightly different goals leave different terms behind and no term-keyed pass groups
    them — while the source is a copy-paste.  Identifiers are blanked in the key, so the same proof
    written for `≤` and for `≥` is one group; every other token is kept, so `3` is not `5`.

    Subtrees, not declarations: the report is about the repeated FRAGMENT, which is what a reader
    can factor out, and a repeated whole declaration is just the case where the fragment is the
    whole thing.

    A group is a candidate, not a task.  Nothing here checks that the occurrences can see one
    another, and a shape that repeats because Lean's syntax gives it no other spelling is not a
    duplicate — which is what `--min-nodes` is for. -/
private def dupReport (minNodes : Nat) : IO UInt32 := do
  let some dbPath ← refreshedIndex? (strict := true) | return 1
  let groups ← Query.cloneGroups dbPath minNodes
  IO.println s!"{groups.size} repeated fragment(s) of ≥ {minNodes} node(s)"
  -- One read per file however many occurrences it holds: a big clone group crosses few files and a
  -- long report revisits them.
  let mut sources : Std.HashMap String (String × FileMap) := {}
  for group in groups do
    let files := group.sites.foldl (fun (s : Std.HashSet String) site => s.insert site.source) ∅
    IO.println s!"  {group.sites.size}× in {files.size} file(s), {group.nodes} nodes:"
    for site in group.sites do
      unless sources.contains site.source do
        let text ← IO.FS.readFile site.source
        sources := sources.insert site.source (text, FileMap.ofString text)
      let (text, fileMap) := sources[site.source]!
      let line := (fileMap.toPosition ⟨site.b0⟩).line
      -- The first line of the occurrence, so a group can be judged without opening anything.
      let head := (String.Pos.Raw.extract text ⟨site.b0⟩ ⟨min site.b1 text.rawEndPos.byteIdx⟩)
        |>.splitOn "\n" |>.headD ""
      IO.println s!"    {site.source}:{line}  {head.trimAscii}"
  return 0

/-- Every module reachable from `start` through imports.  A duplicate can only be collapsed onto a
    member the others can already SEE, and seeing is an import fact — a dependency edge says what a
    module used, which is a subset. -/
private partial def importClosure (direct : Std.HashMap String (Array String)) (start : String) :
    Std.HashSet String := Id.run do
  let mut seen : Std.HashSet String := ∅
  let mut todo := #[start]
  while h : todo.size > 0 do
    let m := todo[todo.size - 1]
    todo := todo.pop
    unless seen.contains m do
      seen := seen.insert m
      todo := todo ++ direct.getD m #[]
  return seen

/-- The member of a duplicate group every other member can already import, and so the one the others
    can collapse onto.  `none` when no member is visible to all — the group then needs its survivor
    MOVED to a module they share, which is the edit `move` exists for. -/
private def collapseTarget? (direct : Std.HashMap String (Array String))
    (group : Array Query.DupMember) : Option Query.DupMember :=
  group.find? fun candidate =>
    group.all fun other =>
      other.module == candidate.module || (importClosure direct other.module).contains candidate.module

/-- `dup --same-statement` and `dup --same-proof`: declarations the index says are duplicates by one
    of the two semantic keys, as opposed to `dup`'s repeated source text.

    Each group names the member the rest can collapse onto, or says that none is visible to all —
    which is the triage a reader would otherwise do by hand, and the reason a group is a candidate
    rather than a task. -/
private def semanticDupReport (column what : String) (minSize : Nat) : IO UInt32 := do
  let some dbPath ← refreshedIndex? (strict := true) | return 1
  let groups ← Query.dupGroups dbPath column minSize
  let direct ← Query.importEdges dbPath
  IO.println s!"{groups.size} group(s) of declarations with the same {what}"
  for group in groups do
    let target? := collapseTarget? direct group
    let size := group.foldl (fun m d => max m d.size) 0
    let sized := if size == 0 then "" else s!", {size} nodes"
    IO.println s!"  {group.size}×{sized}:"
    for member in group do
      let mark := if (target?.map (·.name == member.name)).getD false then " ← collapse onto this" else ""
      IO.println s!"    {member.source}:{member.line}  {member.name}{mark}"
    if target?.isNone then
      IO.println "    no member is visible to all the others; the survivor has to `move` first"
  return 0

/-- The glob driver: one child elaborates each file.  The index cannot stand in for that, not even
    in preview: which spelling of the new name a use site takes is a question for name resolution
    in that site's own scope (its namespace, its `open`s), and only the elaborated file has it. -/
private def renameGlob (dbPath? : Option String) (pattern : String) (renames : Array Rename)
    (apply : Bool) (inPattern? : Option Bool := none) : IO UInt32 := do
  let selected ← useSelection dbPath? pattern (renames.map (·.declName))
  if selected.isEmpty then return 1
  let status ← forkPerFile pattern (selection? := some selected) (apply := apply)
      (scanFor? := some (renames.map namePair)) fun path =>
    #["rename-file", path] ++ renameArgs renames ++ (if apply then #["--apply"] else #[]) ++
      (match inPattern? with | some true => #["--patterns-only"] | some false => #["--terms-only"] | none => #[])
  if let some dbPath := dbPath? then
    for r in renames do warnSilentDependents dbPath r.declName
  return status

/-! ## Renaming a declaration

`rename` moves the USES of a declaration and checks each file on its own.  That check is exactly
what a real rename cannot pass: the moment the binding site moves, every file still on the old name
stops elaborating, and every file already on the new name stops elaborating until the binding site
moves.  No ordering of per-file edits makes both halves valid at once.

So `rename-decl` splits the work.  Each file is analysed in a CHILD process (one `Environment` per
process — see `forkPerFile`) that writes its result to a STAGING file and leaves the original
alone.  Only when every file has staged successfully are the originals replaced, and the check is
then a single capped whole-repository build.  A failure restores every file, so the operation is
transactional at repository scale — the same contract as `rename-module`. -/

private def stagePathFor (path : String) : String := path ++ ".rename-stage"

/-- `--keep`: a staged edit whose verifying build fails stays written instead of being restored.  A
    large mechanical edit can be right while the build fails on proofs that need a human, and then
    the edit is the work; a global because every staged command takes it the same way. -/
builtin_initialize keepFailedEdit : IO.Ref Bool ← IO.mkRef false

private def dropStagedFiles (staged : Array String) : IO Unit := do
  for path in staged do
    let stage := stagePathFor path
    if ← System.FilePath.pathExists stage then IO.FS.removeFile stage

/-- Analyse one file for a whole BATCH of renames and write the renamed text to `stagePath`, never to
    `path`.  Exit 3 means the file names none of the declarations, which is not an error. -/
private def renameDeclStage (path stagePath : String) (renames : Array Rename) : IO UInt32 := do
  let some moduleName ← okOr "" (← moduleNameOf? path) | return 2
  match ← scanFileFor path moduleName (renames.map namePair) with
  | .error code => return code
  | .ok scan =>
    let some (edits, failures) ←
      okOr s!"{path}: " (batchRenameEdits scan renames (withDefinition := true)) | return 1
    -- The old name goes, so a site left on it cannot build: every failing site is named, and the
    -- file is not staged.
    reportFailures path failures
    unless failures.isEmpty do return 1
    if edits.isEmpty then IO.println s!"{path}: no reference to {renameList renames}"; return 3
    reportEdits path scan.source edits
    let updated := applyEdits scan.source (independentEdits edits).1
    IO.FS.writeFile stagePath updated
    return 0

/-- A failed child's nonblank stderr lines, ALL of them, verbatim: a file with several unspellable
    sites names every one, so none is found by the next run.  A child writes only its failures
    there, each from the elaborator's message log (`msg.toString`, position included) or a refusal
    of its own, so no text is matched to find "the error"; a child that wrote none is said to have. -/
private def allErrors (output : IO.Process.Output) : String :=
  let lines := (output.stderr.splitOn "\n").filter (·.any (!·.isWhitespace))
  if lines.isEmpty then s!"exit {output.exitCode} and nothing on stderr" else "; ".intercalate lines

/-- Fork a staging child per file, swap every staged file in at once, and check with ONE capped
    repository build; any failure restores every file.  This is the shape a cross-file edit needs —
    no per-file check can pass while the change is half applied.  A child exits 3 to say its file is
    not affected, which is not a failure.  `scanFor?` as in `forkPerFile`. -/
private def stagedGlob (pattern description : String)
    (stage : String → String → IO IO.Process.Output)
    (apply : Bool) (mentioning : Array String := #[]) (selection? : Option (Array String) := none)
    (buildGate : Bool := true) (scanFor? : Option (Array (Name × Name)) := none) : IO UInt32 := do
  if ← staleSplitParts then return 1
  let selected ← match selection? with
    | some files => pure files
    | none => selectedFiles pattern mentioning
  if selected.isEmpty then return 1
  let jobs ← scanJobs
  let started ← IO.monoMsNow
  let outputs ← withSetups selected do
    if let some renames := scanFor? then prefetchScans selected renames
    mapFilesParallel jobs selected fun path => stage path (stagePathFor path)
  IO.println s!"staged {selected.size} file(s) on {jobs} worker(s) in {(← IO.monoMsNow) - started} ms"
  let mut staged : Array String := #[]
  let mut failed := false
  let mut failures : Array (String × String) := #[]
  let stdout ← IO.getStdout
  for (path, output) in selected.zip outputs do
    -- Flush before stderr: the two streams are separate buffers, and a redirected log otherwise
    -- splits one file's lines with the next file's error.
    unless output.stdout.isEmpty do IO.print output.stdout; stdout.flush
    unless output.stderr.isEmpty do IO.eprint output.stderr
    if output.exitCode == 0 then staged := staged.push path
    else if output.exitCode != 3 then
      IO.eprintln s!"{path}: staging child exited {output.exitCode}"
      failed := true
      failures := failures.push (path, allErrors output)
  let stagedFiles := staged
  if failed then
    dropStagedFiles stagedFiles
    -- Repeat each failure at the end: the children's errors are screens above the verdict.
    IO.eprintln s!"staging failed ({description}) in {failures.size} file(s); nothing was written:"
    for (path, errs) in failures do IO.eprintln s!"  {path}: {errs}"
    return 1
  if stagedFiles.isEmpty then
    IO.eprintln s!"no file matching `{pattern}` is affected: {description}"
    return 1
  unless apply do
    dropStagedFiles stagedFiles
    IO.println "preview only; pass --apply to write"
    return 0
  let mut backups : Array (String × String) := #[]
  for path in stagedFiles do
    backups := backups.push (path, ← IO.FS.readFile path)
    IO.FS.writeFile path (← IO.FS.readFile (stagePathFor path))
  dropStagedFiles stagedFiles
  let restore := backups
  -- `unwrap` runs where the repository did not build before the edit, so a build's exit code
  -- cannot judge it; each stage child compared its file's errors before and after instead.
  unless buildGate do
    IO.println s!"{description}: {stagedFiles.size} file(s) written, each kept by its own before/after \
      error comparison; no repository build (it failed before the edit)"
    return 0
  let buildStarted ← IO.monoMsNow
  let build ← repositoryBuild
  IO.println s!"repository build in {(← IO.monoMsNow) - buildStarted} ms"
  unless build.stdout.isEmpty do IO.eprint build.stdout
  unless build.stderr.isEmpty do IO.eprint build.stderr
  if build.exitCode != 0 && (← keepFailedEdit.get) then
    IO.eprintln s!"whole-repository build failed ({description}); the edit is KEPT in \
      {stagedFiles.size} file(s), the failing modules are in the build output above.  `.lake` now \
      mixes two builds until the repository builds again; `git checkout -- <files>` undoes the edit:"
    for path in stagedFiles do IO.eprintln s!"  {path}"
    return build.exitCode
  if build.exitCode != 0 then
    for (path, source) in restore do IO.FS.writeFile path source
    dropBuildArtefacts stagedFiles
    -- Restoring the sources is not restoring the repository: the artefacts just dropped are what
    -- the index reads, and a module missing from the index is one this pass reports as never built
    -- and leaves alone.  Skipping the rebuild once cost a whole attempt, whose only failures were
    -- three modules importing two the batch had silently passed over.
    let recover ← repositoryBuild
    if recover.exitCode != 0 then
      IO.eprint recover.stdout
      IO.eprint recover.stderr
      IO.eprintln s!"whole-repository build failed ({description}); sources restored, but the \
        rebuild that puts the index back FAILED — run the repository build before trying again"
      return recover.exitCode
    IO.eprintln s!"whole-repository build failed ({description}); restored"
    return build.exitCode
  IO.println s!"{description}: {stagedFiles.size} file(s); build passed"
  -- The index keys each module by its artefacts' hashes, which this build just rewrote: re-extract
  -- them here, where the work is already being waited on, rather than in whatever command runs next.
  -- A refresh that fails says so itself; the edit it follows stands, since the build passed.
  let refreshStarted ← IO.monoMsNow
  if (← refreshedIndex?).isSome then
    IO.println s!"index refreshed for the rebuilt modules in {(← IO.monoMsNow) - refreshStarted} ms"
  return 0

/-- The silent-dependents warning comes first: after `--apply` the index no longer knows the names. -/
private def renameDeclGlob (dbPath? : Option String) (pattern : String) (renames : Array Rename)
    (apply : Bool) : IO UInt32 := do
  if let some dbPath := dbPath? then
    for r in renames do warnSilentDependents dbPath r.declName
  stagedGlob pattern s!"renamed {renameList renames}"
    (fun path stage => spawnSelf (#["rename-decl-stage", path, stage] ++ renameArgs renames)) apply
    (selection? := some (← useSelection dbPath? pattern (renames.map (·.declName))))
    (scanFor? := some (renames.map namePair))

/-! ## Collapsing a duplicate declaration

`collapse d r` moves every use of `d` in the repository onto the survivor `r` and deletes `d`.  The
uses are `renameEdits`' sites — the constant as the info trees and name resolution see it, so an
identifier inside attribute syntax (`@[app_unexpander d]`, `attribute [simp] d`) counts like any
other — each written in the shortest spelling that resolves to `r` in its own scope.  Deleting `d`
breaks every file still naming it, so the edit is staged per file and checked by one build. -/

/-- Whether an unfold request `unfold d` / `simp [d]` is read through `d`'s reducibility, which only
    an `abbrev` or `@[reducible] def` has: there the survivor already stands in every term, and the
    request unfolded nothing the survivor does not show.  Any other declaration (a `def`, a theorem
    used as a rewrite rule) is a step the proof takes, so the request names the survivor instead. -/
private def unfoldsAway (env : Environment) (old : Name) : Bool :=
  (env.find? old).any (·.isDefinition) && getReducibilityStatusCore env old == .reducible

/-- The spans to delete from a list of `elems` of which `flagged` ask to unfold the collapsed name:
    after the collapse every term is already in the survivor's form, so there is nothing left to
    unfold, and respelling the request would unfold the survivor instead (`min` unfolds to the class
    method).  A leading run goes with the separator after it, any other element with the one before;
    when nothing is left, `whole` (the brackets, or the tactic) goes. -/
private def requestSpans (source : String) (elems : Array Syntax) (flagged : Syntax → Bool)
    (whole : Option Syntax.Range) : Array (String.Pos.Raw × String.Pos.Raw) := Id.run do
  unless elems.any flagged do return #[]
  let kept := elems.filter (!flagged ·)
  let lead := elems.takeWhile flagged
  let some k := kept[0]? | return (whole.map fun r => (spacesBefore source r.start, r.stop)).toArray
  let mut out := #[]
  if let (some a, some b) := (lead[0]?.bind (·.getRange?), k.getRange?) then out := out.push (a.start, b.start)
  for i in [lead.size:elems.size] do
    if let (some e, some p) := (elems[i]?, elems[i - 1]?) then
      if flagged e then
        if let (some r, some q) := (e.getRange?, p.getRange?) then out := out.push (q.stop, r.stop)
  return out

/-- Whether tactic `t` is the `only` form (`simp only [..]`, `dsimp only`, `simp_all only`), whose
    empty list leaves a tactic that rewrites nothing. -/
private def isOnly (t : Syntax) : Bool :=
  t.getArgs.any fun a => (a.isAtom && a.getAtomVal == "only") ||
    a.getArgs.any fun b => b.isAtom && b.getAtomVal == "only"

/-- The deletion spans of every unfold request in `stx` that `isOld` (an identifier test) names.
    Unfold requests are read from the syntax tree by the argument's node kind: a `simpLemma` of
    `simp`, `simp only`, `simp_all`, `dsimp`, …, a `rwRule` of `rw`/`rewrite`, the identifiers of
    `unfold` and `delta`.  A list left empty goes whole: the tactic itself for an `only` form, which
    with no lemma makes no progress, else the brackets. -/
private partial def unfoldRequests (source : String) (isOld : Syntax → Bool) (stx : Syntax)
    (parents : List Syntax := []) : Array (String.Pos.Raw × String.Pos.Raw) :=
  let args := stx.getArgs
  let here :=
    if [``Lean.Parser.Tactic.unfold, ``Lean.Parser.Tactic.delta].any stx.isOfKind then
      requestSpans source stx[1].getArgs isOld stx.getRange?
    else if args.any (·.isOfKind ``Lean.Parser.Tactic.simpLemma) then
      requestSpans source (args.filter (!·.isAtom)) (fun e => e.isOfKind ``Lean.Parser.Tactic.simpLemma && isOld e[2])
        ((if parents[1]?.any isOnly then parents[1]? else parents.head?).bind (·.getRange?))
    else if args.any (·.isOfKind ``Lean.Parser.Tactic.rwRule) then
      requestSpans source (args.filter (!·.isAtom)) (fun e => e.isOfKind ``Lean.Parser.Tactic.rwRule && isOld e[1])
        (parents[1]?.bind (·.getRange?))
    else #[]
  here ++ args.flatMap (unfoldRequests source isOld · (stx :: parents))

/-- The equation-lemma suffix of `id` (`old.eq_def` ↦ `eq_def`) when its prefix resolves to `old` in the scope `c`. -/
private def eqnSuffix? (c : Elab.CommandContextInfo) (old : Name) : Name → Option String
  | .str p s => if Meta.isEqnLikeSuffix s && resolvedAt c c.env p == [old] then some s else none
  | _ => none

/-- Whether identifier `id`, read in the scope `c`, is the constant `old` or one of its equation
    lemmas (`old.eq_def`, `old.eq_1`, …), which no longer exist once `old` is deleted. -/
private def namesOld (c : Elab.CommandContextInfo) (old : Name) (id : Name) : Bool :=
  resolvedAt c c.env id == [old] || (eqnSuffix? c old id).isSome

/-- The edit that respells the `old` of an equation lemma `old.eq_def` in a request that is kept:
    the identifier's prefix as `spellingFor` writes the survivor there, so the lemma is the
    survivor's.  `renameEdits` sees only the constant's own sites, not its equation lemmas. -/
private def eqnEdit (scan : ScannedFile) (old new : Name) (id : Syntax) : Except String (Option Edit) := do
  let some r := id.getRange? | return none
  let some c := commandCtxAt? scan.trees r.start | return none
  let some suffix := eqnSuffix? c old id.getId | return none
  let stop : String.Pos.Raw := ⟨r.stop.byteIdx - suffix.utf8ByteSize - 1⟩
  let text := String.Pos.Raw.extract scan.source r.start stop
  let replacement ← spellingFor scan.trees r.start old new text (survivor := true) (isToken := scan.isToken)
  return some { start := r.start, stop, line := (scan.fileMap.toPosition r.start).line, replacement }

/-- Stage one file of a collapse.  Exit 3 means the file names `declName` nowhere. -/
private def collapseStage (path stagePath declName replacement : String) (away : Bool) (dropCallArg? : Option Nat) :
    IO UInt32 := do
  let some moduleName ← okOr "" (← moduleNameOf? path) | return 2
  let scan ← match ← scanFileFor path moduleName #[(parseName declName, parseName replacement)] with
    | .ok scan => pure scan | .error code => return code
  let some (uses, failures) ← okOr s!"{path}: "
      (batchRenameEdits scan #[{ declName, replacement }] (withDefinition := false) (survivor := true)) | return 1
  -- `declName` is deleted, so a site left on it cannot build: every failing site is named.
  reportFailures path failures
  unless failures.isEmpty do return 1
  let declares := !(sitesNamed scan.references declName (·.definition?.toArray)).isEmpty
  let mut edits := #[]
  let mut span? := none
  if declares then
    let some ((s, e), _) ← okOr s!"{path}: " (declarationSite scan.source scan.commands declName) | return 1
    span? := some (s, e)
    edits := edits.push { start := s, stop := e, line := (scan.fileMap.toPosition s).line }
  -- What `declName` is (`declUnfoldsAway`, read once by the parent) decides whether the
  -- request goes or names the survivor: the `uses` edits respell it, `eqnEdit` its equation lemmas.
  let old := parseName declName
  let isOld (id : Syntax) := id.isIdent && id.getRange?.any fun r => (commandCtxAt? scan.trees r.start).any
    fun c => away && namesOld c old id.getId
  let drops := scan.commands.flatMap (unfoldRequests scan.source isOld)
  for id in scan.commands.flatMap identsIn do
    let inside := (drops ++ span?.toArray).any fun (s, e) => id.getRange?.any fun r => s ≤ r.start && r.stop ≤ e
    unless inside do
      let some edit? ← okOr s!"{path}: " (eqnEdit scan old (parseName replacement) id) | return 1
      if let some edit := edit? then edits := edits.push edit
  for (s, e) in drops do edits := edits.push { start := s, stop := e, line := (scan.fileMap.toPosition s).line }
  for edit in uses do
    -- The deleted declaration's own recursive uses go with it.
    if span?.any fun (s, e) => s ≤ edit.start && edit.stop ≤ e then continue
    -- A use inside a deleted unfold request goes with it.
    if drops.any fun (s, e) => s ≤ edit.start && edit.stop ≤ e then continue
    edits := edits.push edit
    if let some argIndex := dropCallArg? then
      let site : ReferenceSite := { range := ⟨scan.fileMap.utf8PosToLspPos edit.start,
        scan.fileMap.utf8PosToLspPos edit.stop⟩, parent? := none }
      let some dropped ← okOr s!"{path}: "
          (editForSite scan.fileMap site scan.commands (argIndex - 1) scan.source) | return 1
      edits := edits.push dropped
  if edits.isEmpty then return 3
  let (selected, deferred) := independentEdits edits
  if deferred != 0 then IO.eprintln s!"{path}: refusing {deferred} overlapping collapse edit(s)"; return 1
  reportEdits path scan.source (selected.filter fun e => span?.all fun (s, _) => e.start != s)
  if let some (s, _) := span? then
    IO.println s!"{path}:{(scan.fileMap.toPosition s).line}: delete `{declName}`"
  IO.FS.writeFile stagePath (applyEdits scan.source selected)
  return 0

/-- Whether `declName`'s unfold requests go (`unfoldsAway`), read from the environment its declaring
    module leaves: the index's scope environment holds names only, not kinds or reducibility.  A name
    no module declares has no request that resolves to it, so the answer is moot there. -/
private def declUnfoldsAway (dbPath declName : String) : IO Bool := do
  let some (m, _) := (← Query.declaringModules dbPath declName)[0]? | return false
  initSearchPath (← findSysroot) (← targetSearchPath)
  return unfoldsAway (← importModules #[{ module := parseName m }] {}) (parseName declName)

private def collapseGlob (pattern declName replacement : String) (dropCallArg? : Option Nat)
    (apply : Bool) : IO UInt32 := do
  -- `d` is deleted: a module edited since its build is read through an elaboration that lacks the
  -- edit, so the collapse stops (the index has said which module and the `lake build` that fixes it).
  let some dbPath ← refreshedIndex? (strict := true)
    | IO.eprintln "collapse stopped: it needs the index of a fully built repository; build it with `lake build` and rerun"
      return 1
  let away := if ← declUnfoldsAway dbPath declName then "away" else "names"
  let status ← stagedGlob pattern s!"collapsed `{declName}` into `{replacement}`"
    (fun path stage => spawnSelf (#["collapse-stage", path, stage, declName, replacement, away] ++
      (dropCallArg?.map (#[toString ·])).getD #[])) apply
    (selection? := some (← useSelection (some dbPath) pattern #[declName]))
    (scanFor? := some #[(parseName declName, parseName replacement)])
  warnSilentDependents dbPath declName
  return status

/-- The command tree of a file the index cannot answer for, from a `syntax-rows` child — the same
    one-file-per-process shape every elaboration takes here, since an `Environment` per file is
    what reached 18.3 GB once.  The child's stdout is exactly the record stream the index driver
    imports. -/
private def nodesOfChild (path : String) : IO (Array SyntaxRows.Node) := do
  let child ← withSetups #[path] (spawnSelf #["syntax-rows", path])
  if child.exitCode != 0 then
    throw <| IO.userError s!"{path}: the `syntax-rows` child failed: {child.stderr}"
  match Db.childGroups child.stdout with
  | .ok groups => pure (SyntaxQuery.nodesOfRows groups[0]!)
  | .error e => throw <| IO.userError s!"{path}: {e}"

/-- `lean-refactor modularize --glob`: put every file matching the pattern on the module system
    together, staging per file and swapping all in at once — the shape `rename-decl` uses for
    exactly this situation.  The batch keeps no `Environment`: the index answers where each
    declaration is, and a file whose tree the index holds is trusted only as far as its `.olean`
    reaches — a source edited since is elaborated by a `syntax-rows` child, one file per process. -/
private def modularizeGlob (pattern : String) (apply : Bool) : IO UInt32 := do
  let some dbPath ← refreshedIndex? | return 1
  let indexed ← Query.moduleSources dbPath
  let mut sites : Std.HashMap String (Array (String × Nat × Nat × Bool)) := {}
  let mut declsOf : Std.HashMap String (Array SyntaxQuery.Decl) := {}
  let mut nodesOf : Std.HashMap String (Array SyntaxRows.Node) := {}
  let mut unbuilt := #[]
  let mut blockers : Array (String × String × String × Bool) := #[]
  for path in ← selectedFiles pattern do
    let moduleName ← moduleNameOfPath path
    -- A module the index has never seen was never built, so nothing is known about what names it
    -- from outside and converting it would mark nothing `public`.  It is left alone instead: a
    -- module may not import a plain module, but a plain module may import a module, so a file
    -- outside the build blocks nothing — and nothing imports it either, or it would be built.
    if indexed.contains moduleName then
      let source ← IO.FS.readFile path
      let nodes ← if ← builtFromSource path then SyntaxQuery.nodesOfModule dbPath moduleName
        else nodesOfChild path
      let decls := SyntaxQuery.declarationsOf nodes source
      declsOf := declsOf.insert path decls
      nodesOf := nodesOf.insert path nodes
      let lines := SyntaxQuery.instanceLinesOf decls source
      sites := sites.insert path (← Query.publicDeclSites dbPath moduleName lines)
      for (instanceName, blocked, needed) in ← Query.privateBlockers dbPath moduleName lines do
        blockers := blockers.push (path, instanceName, blocked, needed)
    else
      unbuilt := unbuilt.push path
  unless unbuilt.isEmpty do
    IO.println <| s!"leaving {unbuilt.size} file(s) alone: never built, so the index knows nothing \
      about what names them:\n" ++ String.intercalate "\n" (unbuilt.toList.map ("  " ++ ·))
  -- Reported rather than attempted: no marking this pass can write makes a public instance's body
  -- able to name a private constant, so the source has to drop the `private` first.
  unless blockers.isEmpty do
    let line (path instanceName blocked : String) (needed : Bool) : String :=
      s!"  {path}: `private {blocked}` is named by the body of `instance {instanceName}`" ++
        (if needed then ", which something outside the file depends on" else "")
    IO.eprintln <| s!"{blockers.size} `private` declaration(s) block the conversion — an instance is \
      public whether or not anything outside names it, and a public instance publishes its body:\n" ++
      String.intercalate "\n"
        (blockers.toList.map fun (path, instanceName, blocked, needed) =>
          line path instanceName blocked needed)
    return 1
  -- Exit 3 is `stagedGlob`'s "this file is not affected", which is exactly an unbuilt one's case.
  stagedGlob pattern "put on the module system" (fun path stage =>
    match sites[path]?, declsOf[path]?, nodesOf[path]? with
    | some fileSites, some decls, some nodes => modularizeStage path stage nodes fileSites decls
    | _, _, _ => pure { stdout := "", stderr := "", exitCode := 3 }) apply

/-! ## Token renaming (syntax-atom-anchored, for notation)

`rename-token` rewrites a notation token (like `⊆c` → `⊆ₛ`) by walking the elaborated command
syntax tree and replacing every `Syntax.atom` node whose value matches `<old-token>`.  Because it
operates on the parse tree, it never touches a token inside a docstring, comment or string literal —
those are not atom nodes.  The file is elaborated first so that the repo's own custom notation
parses correctly. -/

private partial def renameTokenAtoms (stx : Syntax) (oldToken newToken : String)
    (fileMap : FileMap) : Array Edit := Id.run do
  let mut edits := #[]
  for child in stx.getArgs do
    edits := edits ++ renameTokenAtoms child oldToken newToken fileMap
  match stx with
  | .atom _ val =>
    if val.trimAscii.toString == oldToken then
      if let some range := stx.getRange? then
        let ln := (fileMap.toPosition range.start).line + 1
        edits := edits.push { start := range.start, stop := range.stop, line := ln, replacement := newToken }
  | _ => pure ()
  return edits

private def renameTokenFile (path oldToken newToken : String) (apply : Bool) : IO UInt32 := do
  initSearchPath (← findSysroot) (← targetSearchPath)
  let (source, fileMap, commands, _) ← elaborateFile path
  let mut edits := #[]
  for cmd in commands do
    edits := edits ++ renameTokenAtoms cmd oldToken newToken fileMap
  if edits.isEmpty then
    IO.println s!"{path}: no atom `{oldToken}` in parse tree"
    return 0
  let (selected, deferred) := independentEdits edits
  if deferred > 0 then
    IO.println s!"deferred {deferred} overlapping token edit(s)"
  for edit in selected do
    let old := String.Pos.Raw.extract source edit.start edit.stop
    IO.println s!"{path}:{edit.line}: {repr old} -> {repr newToken}"
  unless apply do IO.println "preview only; pass --apply to write"; return 0
  let updated := applyEdits source selected
  IO.FS.writeFile path updated
  unless ← fileElaboratesCleanly path updated do
    IO.FS.writeFile path source
    IO.eprintln s!"{path}: token rename does not elaborate; restored"
    return 1
  IO.println s!"applied {selected.size} token rename(s) to {path}"
  return 0

private def renameTokenGlob (pattern oldToken newToken : String) (apply : Bool) : IO UInt32 :=
  forkPerFile pattern (apply := apply)
    (fun path => #["rename-token-file", path, oldToken, newToken] ++ (if apply then #["--apply"] else #[]))
    (mentioning := #[oldToken])

/-! ## Applied form to infix

A binary declaration that has notation — `OrderedCat.le` and its `≤` — should be READ through the
notation, or the source says one thing and the paper it transcribes says another.  Rewriting
`f a b` to `a ⊗ b` by hand is where paren errors come from, so the argument spans are taken from
the parse tree: whatever text the source gave each argument, including its parentheses, is what is
emitted around the token.  The edit is source-level only — `f a b` and `a ⊗ b` are the same term. -/

private def identNames (declName : String) (id : String) : Bool :=
  declName == id || declName.endsWith ("." ++ id)

/-- The span to read an operand from.  A function application or a bare name never needs brackets
    around it, at any operator precedence, so the author's parentheses come off — that is what turns
    `OrderedCat.le (𝟙 a) R` into `𝟙 a ≤ R` rather than `(𝟙 a) ≤ R`.  Anything else keeps exactly the
    text the author wrote: whether THAT needs bracketing is a precedence question, and guessing it
    wrong changes the term. -/
private partial def unwrapOperand (stx : Syntax) : Syntax :=
  -- The `(` of a paren is a `hygienicLParen` NODE, not an atom, so a child count cannot find its term.
  if stx.isOfKind ``Lean.Parser.Term.paren then unwrapOperand stx[1]
  else if stx.isOfKind nullKind then
    match stx.getArgs.filter fun child => !child.isAtom && child.getRange?.isSome with
    | #[inner] => unwrapOperand inner
    | _ => stx
  else stx

private def operandRange (stx : Syntax) : Option Lean.Syntax.Range :=
  let inner := unwrapOperand stx
  if inner.isOfKind ``Lean.Parser.Term.app || inner.isIdent then inner.getRange? else stx.getRange?

private partial def infixSites (stx : Syntax) (declName token source : String) : Array Edit :=
  Id.run do
  let mut edits := #[]
  for child in stx.getArgs do
    edits := edits ++ infixSites child declName token source
  if stx.isOfKind ``Lean.Parser.Term.app then
    let fn := stx[0]
    let args := stx[1].getArgs
    if fn.isIdent && identNames declName fn.getId.toString && args.size == 2 then
      if let (some whole, some left, some right) :=
          (stx.getRange?, operandRange args[0]!, operandRange args[1]!) then
        let text (r : Lean.Syntax.Range) := String.Pos.Raw.extract source r.start r.stop
        let written := s!"{text left} {token} {text right}"
        edits := edits.push
          { start := whole.start, stop := whole.stop, line := 0, replacement := written }
  return edits

/-- Stage `path` with every application of `declName` written infix with `token`. -/
private def infixStage (path declName token stagePath : String) : IO UInt32 := do
  initSearchPath (← findSysroot) (← targetSearchPath)
  let (source, fileMap, commands, _) ← elaborateFile path
  let mut edits := #[]
  for cmd in commands do
    edits := edits ++ infixSites cmd declName token source
  if edits.isEmpty then IO.println s!"{path}: no application of `{declName}`"; return 3
  let positioned := edits.map fun edit =>
    { edit with line := (fileMap.toPosition edit.start).line + 1 }
  let (selected, deferred) := independentEdits positioned
  if deferred > 0 then IO.println s!"{path}: deferred {deferred} nested application(s)"
  for edit in selected do
    IO.println s!"{path}:{edit.line}: {repr (String.Pos.Raw.extract source edit.start edit.stop)} -> {repr edit.replacement}"
  IO.FS.writeFile stagePath (applyEdits source selected)
  return 0

private def infixGlob (pattern declName token : String) (apply : Bool) : IO UInt32 := do
  stagedGlob pattern s!"wrote `{declName}` infix as `{token}`"
    (fun path stage => spawnSelf #["infix-stage", path, declName, token, stage]) apply
    (selection? := some (← useSelection (← refreshedIndex?) pattern #[declName]))

/-! ## Applied form to a written form

`notate d --form 'P[$0]'` writes every application of `d` in a syntax form whose holes `$0`, `$1`, …
are `d`'s explicit arguments.  The uses come from the info trees (`findModuleRefs`), so the dotted,
the `open`ed and the `@`-explicit spellings are all the same constant; the syntax tree then gives
the application around each use.  Whether an argument needs brackets in its hole, and whether the
result needs brackets where the application stood, is asked of Lean's term parser, never guessed. -/

private inductive FormPiece where
  | text (s : String)
  | hole (k : Nat)

/-- The form's own reader: `$k` is hole `k`, `$$` a literal `$`.  The form is this tool's notation,
    not Lean's, so no Lean parser knows it. -/
private partial def parseForm (form : String) : Except String (Array FormPiece) :=
  go form.toList "" #[]
where
  flush (lit : String) (out : Array FormPiece) : Array FormPiece :=
    if lit.isEmpty then out else out.push (.text lit)
  go : List Char → String → Array FormPiece → Except String (Array FormPiece)
    | [], lit, out => .ok (flush lit out)
    | '$' :: '$' :: cs, lit, out => go cs (lit.push '$') out
    | '$' :: cs, lit, out =>
      let digits := cs.takeWhile Char.isDigit
      match (String.ofList digits).toNat? with
      | some k => go (cs.drop digits.length) "" ((flush lit out).push (.hole k))
      | none => .error "`$` in a form must be followed by an argument number, or be written `$$`"
    | c :: cs, lit, out => go cs (lit.push c) out

/-- The form with `args` in its holes, and the byte span each hole occurrence took. -/
private def renderForm (pieces : Array FormPiece) (args : Array String) :
    String × Array (Nat × Nat × Nat) := Id.run do
  let mut out := ""
  let mut spans := #[]
  for piece in pieces do
    match piece with
    | .text s => out := out ++ s
    | .hole k =>
      let arg := args[k]?.getD ""
      spans := spans.push (k, out.utf8ByteSize, out.utf8ByteSize + arg.utf8ByteSize)
      out := out ++ arg
  return (out, spans)

/-- The nodes of `stx` spanning exactly bytes `b0`–`b1`. -/
private partial def nodesSpanning (stx : Syntax) (b0 b1 : Nat) : Array Syntax :=
  -- A `null` node only groups (an application's argument list), so it is not one term.
  (if !stx.isOfKind nullKind && stx.getRange?.any (fun r => r.start.byteIdx == b0 && r.stop.byteIdx == b1)
    then #[stx] else #[]) ++ stx.getArgs.flatMap (nodesSpanning · b0 b1)

private def hasNodeSpanning (stx : Syntax) (b0 b1 : Nat) : Bool := !(nodesSpanning stx b0 b1).isEmpty

/-- What `nodesSpanning` finds, for every range at once: each non-`null` node of `stx` filed under its
    exact byte range.  One walk of the commands, where `nodesSpanning` per term node walks them all once
    per node, which made a site search quadratic in the file. -/
private partial def indexNodes (m : Std.HashMap (Nat × Nat) (Array Syntax)) (stx : Syntax) :
    Std.HashMap (Nat × Nat) (Array Syntax) :=
  let m := match stx.isOfKind nullKind, stx.getRange? with
    | false, some r => m.alter (r.start.byteIdx, r.stop.byteIdx) fun xs => some ((xs.getD #[]).push stx)
    | _, _ => m
  stx.getArgs.foldl indexNodes m

/-- `stx`'s range when `stx` IS the source's node there (in `index`, from `indexNodes` over the
    commands): an expansion can carry the range of the notation it came from. -/
private def ownRange? (index : Std.HashMap (Nat × Nat) (Array Syntax)) (stx : Syntax) : Option Syntax.Range :=
  stx.getRange? (canonicalOnly := true) |>.filter fun r => (index.getD (r.start.byteIdx, r.stop.byteIdx) #[]).contains stx

/-- `text` parses as ONE argument: `f text g` is `f` applied to exactly `text` and `g`.  The trailing
    `g` is what catches a `fun`/`match`, which would swallow anything after it. -/
private def isAtomic (env : Environment) (text : String) : Bool :=
  match Parser.runParserCategory env `term s!"f {text} g" with
  | .ok stx => stx.isOfKind ``Lean.Parser.Term.app && stx[1].getArgs.size == 2 &&
      hasNodeSpanning stx[1][0] 2 (2 + text.utf8ByteSize)
  | .error _ => false

/-- Fill the holes, bracketing exactly the arguments the parse does not read as one node in their
    hole.  `none` when the form does not parse even with every argument bracketed: the form's
    notation is not in scope in this file. -/
private def fillForm (env : Environment) (pieces : Array FormPiece) (args : Array String) :
    Option String := Id.run do
  let mut wrap := Array.replicate args.size false
  for _ in [0:args.size + 1] do
    let texts := (args.zip wrap).map fun (t, w) => if w then s!"({t})" else t
    let (out, spans) := renderForm pieces texts
    let .ok stx := Parser.runParserCategory env `term out | break
    let loose := spans.filter fun (k, b0, b1) => !wrap[k]! && !hasNodeSpanning stx b0 b1
    if loose.isEmpty then return some out
    for (k, _, _) in loose do wrap := wrap.set! k true
  let bracketed := args.map (s!"({·})")
  let (out, _) := renderForm pieces bracketed
  match Parser.runParserCategory env `term out with
  | .ok _ => some out
  | .error _ => none

/-- Positions, among all of `d`'s parameters, of its explicit ones, and how many parameters there are. -/
private def explicitParams (type : Expr) : Array Nat × Nat :=
  go type 0 #[]
where
  go : Expr → Nat → Array Nat → Array Nat × Nat
    | .forallE _ _ body bi, i, acc => go body (i + 1) (if bi == .default then acc.push i else acc)
    | .mdata _ body, i, acc => go body i acc
    | _, i, acc => (acc, i)

private def sameRange (a b : Syntax) : Bool :=
  match a.getRange?, b.getRange? with
  | some r, some s => r.start == s.start && r.stop == s.stop
  | _, _ => false

/-- `source` over `range`, with the edits already made strictly inside it spliced in. -/
private def textWithEdits (source : String) (start stop : String.Pos.Raw) (done : Array Edit) : String :=
  let inner := done.filter fun e => start ≤ e.start && e.stop ≤ stop
  let outer := inner.filter fun e => !inner.any fun o =>
    o.start ≤ e.start && e.stop ≤ o.stop && !(o.start == e.start && o.stop == e.stop)
  let shifted := outer.map fun e =>
    { e with start := ⟨e.start.byteIdx - start.byteIdx⟩, stop := ⟨e.stop.byteIdx - start.byteIdx⟩ }
  applyEdits (String.Pos.Raw.extract source start stop) shifted

/-- Whether `edit`'s unbracketed replacement is read as one node by the nearest enclosing syntax that
    parses as a term on its own — `powerObj A ⟶ B` takes `P A` bare, `𝟙 (powerObj B)` does not.  When
    no ancestor parses (a scoped notation not in force at the end of the file, a command), only an
    atomic replacement counts as fitting. -/
private def fitsIn (env : Environment) (source : String) (done : Array Edit) (edit : Edit) :
    List Syntax → Bool
  | [] => isAtomic env edit.replacement
  | ctx :: rest => match ctx.getRange? with
    | none => fitsIn env source done edit rest
    | some r =>
      -- A node no wider than the edit (the argument list of a sole argument) is no context.
      if r.start == edit.start && r.stop == edit.stop then fitsIn env source done edit rest else
      let edits := done.push edit
      let text := textWithEdits source r.start r.stop edits
      let b0 := (textWithEdits source r.start edit.start edits).utf8ByteSize
      -- The top of the chain is a command, which the `term` category cannot read.
      match (Parser.runParserCategory env `term text).toOption <|>
          (Parser.runParserCategory env `command text).toOption with
      | some stx => hasNodeSpanning stx b0 (b0 + edit.replacement.utf8ByteSize)
      | none => fitsIn env source done edit rest

/-- Stage `path` with every application of `declName` written as `form`. -/
private def notateStage (path declName form stagePath : String) : IO UInt32 := do
  let pieces ← match parseForm form with
    | .ok pieces => pure pieces
    | .error message => IO.eprintln s!"form `{form}`: {message}"; return 2
  claimElaboration path
  let moduleName ← moduleNameOfPath path
  let source ← IO.FS.readFile path
  initSearchPath (← findSysroot) (← targetSearchPath)
  let (inputCtx, _, frontend) ← match ← Elaborate.frontendOf path source (parseName moduleName) with
    | .ok result => pure result
    | .error e =>
        for msg in e.messages.toList do IO.eprintln (← msg.toString)
        return 1
  if frontend.commandState.messages.hasErrors then
    for msg in frontend.commandState.messages.toList do IO.eprintln (← msg.toString)
    IO.eprintln s!"{path}: does not elaborate before the edit"
    return 1
  let env := frontend.commandState.env
  let fileMap := inputCtx.fileMap
  let some info := env.find? (parseName declName)
    -- A file that elaborates without the constant in its environment holds no application of it.
    | IO.println s!"{path}: not visible: `{declName}` is not imported here; skipped"; return 3
  let (explicit, arity) := explicitParams info.type
  let holes := pieces.filterMap fun | .hole k => some k | .text _ => none
  if let some k := holes.find? (· ≥ explicit.size) then
    IO.eprintln s!"form `{form}` has hole ${k}, but `{declName}` has {explicit.size} explicit argument(s)"
    return 2
  if let some k := (List.range explicit.size).find? (!holes.contains ·) then
    IO.eprintln s!"form `{form}` drops explicit argument ${k} of `{declName}`"
    return 2
  let refs := Server.findModuleRefs fileMap frontend.commandState.infoState.trees.toArray (localVars := false)
  let (references, _) ← refs.toLspModuleRefs
  let starts := (sitesNamed references declName (·.usages)).map (fileMap.lspPosToUtf8Pos ·.range.start)
  let starts := starts.foldl (fun acc p => if acc.contains p then acc else acc.push p) #[]
  let siteAt (p : String.Pos.Raw) := s!"{path}:{(fileMap.toPosition p).line}"
  -- Each use: the head (`d` or `@d`), the application it heads, and brackets holding only that.
  let mut sites : Array (Syntax × Bool × Option Syntax × Option Syntax × List Syntax) := #[]
  for p in starts do
    let some (leaf, parents) := frontend.commands.findSome? (syntaxAt p)
      | IO.println s!"{siteAt p}: use has no source syntax; left as is"; continue
    unless leaf.isIdent && leaf.getPos? == some p do
      IO.println s!"{siteAt p}: `{declName}` is written through notation or dot notation; left as is"; continue
    let (head, rest, explicitMode) := match parents with
      | q :: rest => if q.isOfKind ``Lean.Parser.Term.explicit then (q, rest, true) else (leaf, parents, false)
      | [] => (leaf, [], false)
    let (app?, above) := match rest with
      | q :: above => if q.isOfKind ``Lean.Parser.Term.app && sameRange q[0] head then (some q, above) else (none, rest)
      | [] => (none, [])
    let paren? := match above with
      | q :: _ => if q.isOfKind ``Lean.Parser.Term.paren &&
            (match app?, q[1].getRange? with | some a, some _ => sameRange q[1] a | _, _ => false)
          then some q else none
      | [] => none
    sites := sites.push (head, explicitMode, app?, paren?, above)
  -- Innermost first, so an argument that is itself a use is already rewritten when it is read.
  let span (s : Syntax × Bool × Option Syntax × Option Syntax × List Syntax) :=
    match (s.2.2.1.getD s.1).getRange? with | some r => r.stop.byteIdx - r.start.byteIdx | none => 0
  let ordered := sites.qsort fun a b => span a < span b
  let mut done : Array Edit := #[]
  let mut unparsed := false
  for (head, explicitMode, app?, paren?, above) in ordered do
    let some headRange := head.getRange? | continue
    let env := ((commandCtxAt? frontend.commandState.infoState.trees.toArray headRange.start).map (·.env)).getD env
    let args := (app?.bind appArgs).getD #[]
    if app?.any fun app => app[1].getArgs.size != args.size then
      IO.println s!"{siteAt headRange.start}: named argument; left as is"; continue
    let (taken, extra) :=
      if explicitMode then
        (explicit.filterMap (args[·]?), args.extract arity args.size)
      else (args.extract 0 explicit.size, args.extract explicit.size args.size)
    if taken.size < explicit.size then
      IO.println s!"{siteAt headRange.start}: `{declName}` applied to fewer than {explicit.size} explicit argument(s); left as is"
      continue
    let textOf (stx : Syntax) : String := match stx.getRange? with
      | some r => textWithEdits source r.start r.stop done
      | none => ""
    -- An argument whose own brackets an inner rewrite already replaced is read whole.
    let argTexts := taken.map fun arg =>
      if arg.getRange?.any (fun r => done.any fun e => e.start == r.start && e.stop == r.stop) then textOf arg
      else textOf (unwrapOperand arg)
    let filled ← match fillForm env pieces argTexts with
      | some out => pure out
      | none =>
        unless unparsed do
          IO.println s!"{path}: form `{form}` does not parse here; arguments bracketed unless atomic, \
            the application's own brackets kept"
        unparsed := true
        let bracket (t : String) := if isAtomic env t then t else s!"({t})"
        pure (renderForm pieces (argTexts.map bracket)).1
    let whole := if extra.isEmpty then filled else
      let headText := if isAtomic env filled then filled else s!"({filled})"
      String.intercalate " " (headText :: (extra.map textOf).toList)
    let some appRange := (app?.getD head).getRange? | continue
    let ancestors := if paren?.isSome then above.drop 1 else above
    let bare (r : Lean.Syntax.Range) : Edit := { start := r.start, stop := r.stop, line := 0, replacement := whole }
    -- Without brackets where the brackets (or the application) stood, if the context still reads
    -- it as one node; otherwise bracketed, keeping the author's brackets when there were some.
    let edit := match paren?.bind (·.getRange?) with
      | some pr => if fitsIn env source done (bare pr) ancestors then bare pr else bare appRange
      | none => if fitsIn env source done (bare appRange) ancestors then bare appRange
          else { bare appRange with replacement := s!"({whole})" }
    done := done.push { edit with line := (fileMap.toPosition edit.start).line }
  let outermost := done.filter fun e => !done.any fun o =>
    o.start ≤ e.start && e.stop ≤ o.stop && !(o.start == e.start && o.stop == e.stop)
  if outermost.isEmpty then IO.println s!"{path}: no application of `{declName}`"; return 3
  for edit in outermost.qsort (·.start.byteIdx < ·.start.byteIdx) do
    IO.println s!"{path}:{edit.line}: {repr (String.Pos.Raw.extract source edit.start edit.stop)} -> {repr edit.replacement}"
  IO.FS.writeFile stagePath (applyEdits source outermost)
  return 0

/-! ## A total function's callers

`unwrap d` follows `d : … → Except ε α` (or `Option α`) becoming `d : … → α`.  Each use of `d`, from
the info trees as for `notate`, is rewritten by the syntax around its call: `let x ← d a` and `x ← d a`
to `:=`, `(← d a)` to `(d a)`, `let some r := d a | alt` and `let .ok r := d a | alt` to
`let r := d a`, an equation `d a = .ok r` (`Except.ok`, `some`, `pure`, either side) to `d a = r`, and
`match d a with` keeps its `.ok p`/`some p` alternatives as `p` and drops `.error _`/`none`.  Anywhere
else the elaborator still expects `Except`/`Option` of the call, it becomes `pure (d a)`.  An unapplied
`d` no value is expected of (`simp [d]`) is reported as a mention; any other shape is listed and left
alone.  The callers fail BEFORE the edit, so "elaborates" cannot be
the gate: a rewrite is kept only if no error sits where it wrote, or where there was none before. -/

/-- What `unwrap` strips from the other side of an equation or from a `let … | alt` pattern. -/
private def unwrapCtors : List Name := [``Except.ok, ``Option.some, ``Pure.pure, ``Except.pure]

/-- The argument of `stx` when it is one of `unwrapCtors` applied to exactly one argument, through
    brackets: `.ok r`, `Except.ok r`, `some r`, `pure r`.  A name resolves in `c`'s scope; a leading-dot
    name is read against the two types `d` may have returned. -/
private partial def unwrappedArg? (c : Elab.CommandContextInfo) (env : Environment) (stx : Syntax) :
    Option Syntax := do
  if stx.isOfKind ``Lean.Parser.Term.paren then return ← unwrappedArg? c env stx[1]
  let args ← appArgs stx
  guard (args.size == 1 && stx[1].getArgs.size == 1)
  let fn := stx[0]
  let names := if fn.isOfKind ``Lean.Parser.Term.dotIdent then [``Except, ``Option].map (· ++ fn[1].getId)
    else if fn.isIdent then resolvedAt c env fn.getId else []
  guard (names.any unwrapCtors.contains)
  args[0]?

/-- The constructor names `fn` can denote in `c`'s scope; a leading-dot name is read against the two
    types `d` may have returned. -/
private def ctorNamesAt (c : Elab.CommandContextInfo) (env : Environment) (fn : Syntax) : List Name :=
  if fn.isOfKind ``Lean.Parser.Term.dotIdent then [``Except, ``Option].map (· ++ fn[1].getId)
  else if fn.isIdent then resolvedAt c env fn.getId else []

/-- Whether pattern `stx` matches only the failure of the old result: `none` or `.error x`. -/
private partial def failurePattern (c : Elab.CommandContextInfo) (env : Environment) (stx : Syntax) : Bool :=
  if stx.isOfKind ``Lean.Parser.Term.paren then failurePattern c env stx[1]
  else (ctorNamesAt c env stx).contains ``Option.none ||
    ((appArgs stx).any (·.size == 1) && (ctorNamesAt c env stx[0]).contains ``Except.error)

/-- `match d a with | .ok p => e | .error _ => f` (`some`/`none` alike) once `d a` is the plain value:
    each success alternative keeps its body with the constructor taken off its pattern, each failure
    alternative goes, a `_` alternative stays as written.  Refused for several discriminants or any
    other pattern, where which alternatives survive is not decided by the constructor alone. -/
private def unwrapMatch (c? : Option Elab.CommandContextInfo) (env : Environment) (source : String)
    (m : Syntax) : Except String (Array Edit) := do
  let some c := c? | throw "a `match` read outside any command's scope"
  unless m[3].getSepArgs.size == 1 do throw "a `match` on several discriminants"
  let alts := m[5][0].getArgs
  let mut edits := #[]
  let mut keep := #[]
  for alt in alts do
    let some pat := (alt[1].getSepArgs.flatMap (·.getSepArgs))[0]?.filter fun _ =>
        alt[1].getSepArgs.size == 1 | throw "a `match` alternative with several patterns"
    if let some arg := unwrappedArg? c env pat then
      let some r := pat.getRange? | throw "a pattern with no source range"
      let some a := arg.getRange? | throw "a pattern with no source range"
      let e : Edit := { start := r.start, stop := r.stop, line := 0,
                        replacement := String.Pos.Raw.extract source a.start a.stop }
      edits := edits.push e
      keep := keep.push true
    else if failurePattern c env pat then keep := keep.push false
    else if pat.isOfKind ``Lean.Parser.Term.hole then keep := keep.push true
    else throw s!"a `match` alternative whose pattern is neither success, failure nor `_`"
  let some first := keep.findIdx? id | throw "a `match` none of whose alternatives is a success"
  let range (i : Nat) := (alts[i]!.getRange?).getD ⟨0, 0⟩
  -- A failure alternative before the first kept one goes up to the next; after it, from the previous.
  for i in [0:alts.size] do
    unless keep[i]! do
      edits := edits.push <| if i < first then { start := (range i).start, stop := (range (i + 1)).start, line := 0 }
        else { start := (range (i - 1)).stop, stop := (range i).stop, line := 0 }
  return edits

/-- The edits that unwrap the use of `d` whose identifier is `leaf`, `none` for a mention with nothing
    to unwrap, or why its shape is not one `unwrap` knows.  The call is the identifier under `@`, `(e).d`
    or `e |>.d`, and the application it heads; brackets around the call are looked through.
    `expectedHeads s` is the head constant of each expected type the elaborator recorded at `s`. -/
private def unwrapSite (c? : Option Elab.CommandContextInfo) (env : Environment) (source : String)
    (expectedHeads : Syntax → Array (Option Name))
    (leaf : Syntax) (parents : List Syntax) : Except String (Option (Array Edit)) := do
  let text (s : Syntax) : String := match s.getRange? with
    | some r => String.Pos.Raw.extract source r.start r.stop | none => ""
  let replace (s : Syntax) (r : String) : Array Edit := match s.getRange? with
    | some g => #[{ start := g.start, stop := g.stop, line := 0, replacement := r }] | none => #[]
  let heads (q call : Syntax) : Bool :=
    (q.isOfKind ``Lean.Parser.Term.explicit && sameRange q[1] call) ||
    ((q.isOfKind ``Lean.Parser.Term.proj || q.isOfKind ``Lean.Parser.Term.pipeProj) && sameRange q[2] call) ||
    (q.isOfKind ``Lean.Parser.Term.app && sameRange q[0] call)
  let mut call := leaf
  let mut above := parents
  repeat
    match above with
    | q :: rest =>
      unless heads q call do break
      call := q
      above := rest
    | [] => break
  let mut inner := call
  repeat
    match above with
    | q :: rest =>
      unless q.isOfKind ``Lean.Parser.Term.paren && sameRange q[1] inner do break
      inner := q
      above := rest
    | [] => break
  let some q := above.head? | throw "the call has no enclosing syntax"
  let some ir := inner.getRange? | throw "the call has no source range"
  let some qr := q.getRange? | throw "the enclosing syntax has no source range"
  let unwrapped (s : Syntax) : Option Syntax := c?.bind (unwrappedArg? · env s)
  if q.isOfKind ``Lean.Parser.Term.nestedAction && sameRange q[1] inner then
    return some #[{ start := qr.start, stop := ir.start, line := 0 }]
  let decl? := above[1]?.filter fun d =>
    d.isOfKind ``Lean.Parser.Term.doIdDecl || d.isOfKind ``Lean.Parser.Term.doPatDecl
  if let some decl := decl?.filter fun _ => q.isOfKind ``Lean.Parser.Term.doExpr && sameRange q[0] inner then
    let some i := decl.getArgs.findIdx? (sameRange · q)
      | throw s!"a `do` binding whose value is the call (inside `{decl.getKind}`)"
    if decl.isOfKind ``Lean.Parser.Term.doPatDecl && !decl[3].getArgs.isEmpty then
      throw s!"`{text decl[0]} ← … | alt`: a refutable pattern bound by `←`"
    let some arrow := decl[i - 1]? | throw "the `←` of the `do` binding is missing"
    return some (replace arrow ":=")
  if q.isOfKind ``Lean.Parser.Term.doLetElse && sameRange q[4] inner then
    if let some arg := unwrapped q[2] then
      return some (replace q[2] (text arg) ++ #[{ start := ir.stop, stop := qr.stop, line := 0 }])
  if q.isOfKind `«term_=_» then
    let other? := if sameRange q[0] inner then some q[2] else if sameRange q[2] inner then some q[0] else none
    if let some arg := other?.bind unwrapped then return some (replace other?.get! (text arg))
  if q.isOfKind ``Lean.Parser.Term.matchDiscr && sameRange q[1] inner then
    let some m := above.find? fun s =>
        s.isOfKind ``Lean.Parser.Term.match || s.isOfKind ``Lean.Parser.Term.doMatch
      | throw "a `match` discriminant with no `match` around it"
    return some (← unwrapMatch c? env source m)
  -- Every other position: the call is still where a value of the old result type is expected, so
  -- it becomes `pure (d a)` -- decided by the elaborator's expected type there, not by the parent.
  let heads := expectedHeads call ++ (if sameRange inner call then #[] else expectedHeads inner)
  if heads.any fun h => h.any ([``Except, ``Option].contains ·) then
    let r := if call.isIdent then s!"pure {text call}" else s!"pure ({text call})"
    let e : Edit := { start := ir.start, stop := ir.stop, line := 0, replacement := r }
    return some #[if fitsIn env source #[] e above then e else { e with replacement := s!"({r})" }]
  -- An unapplied name no value is expected of (`simp [d]`, `rw [d]`, `unfold d`) is a mention.
  if sameRange call leaf && heads.isEmpty then return none
  throw s!"the call sits inside `{q.getKind}`"

/-- Position `p` of the original text in the text `edits` produce; inside an edit, that edit's start. -/
private def shiftedBy (edits : Array Edit) (p : Nat) : Nat := Id.run do
  let mut q : Int := p
  for e in edits do
    if e.stop.byteIdx ≤ p then q := q + e.replacement.utf8ByteSize - (e.stop.byteIdx - e.start.byteIdx : Nat)
    else if e.start.byteIdx ≤ p then q := q - (p - e.start.byteIdx : Nat)
  return q.toNat

/-- Position `q` of the edited text in the original; inside a replacement, the start of what it replaced. -/
private def unshiftedBy (edits : Array Edit) (q : Nat) : Nat := Id.run do
  let mut delta : Int := 0
  for e in edits.qsort (·.start.byteIdx < ·.start.byteIdx) do
    let start := e.start.byteIdx + delta
    if (q : Int) < start then return (q - delta).toNat
    if (q : Int) < start + e.replacement.utf8ByteSize then return e.start.byteIdx
    delta := delta + e.replacement.utf8ByteSize - (e.stop.byteIdx - e.start.byteIdx : Nat)
  return (q - delta).toNat

/-- The gate of a staging that runs where the file did not elaborate before the edit, so a build
    cannot judge it: the errors of `source` against those of the edited text, both elaborated against
    `importEnv`.  An error that is new, or that sits in rewritten text, drops every edit of the command
    holding it, until none is left.  Gives back the edits kept, the errors that remain, and, when an
    edit is kept, the elaboration of `source` with them.  `before?`, an elaboration of `source` as
    `elaborateReusing` makes it, spares elaborating it again; every edited text reuses its commands
    up to the first edit, so a gate costs the commands from there on, not the whole file. -/
private def errorGate (importEnv : Environment) (path source : String) (commands : Array Syntax.Range)
    (edits : Array Edit) (before? : Option Elab.IncrementalState := none) :
    IO (Array Edit × Array (Nat × Position × String) × Option Elab.IncrementalState) := do
  let errorsOf (src : String) (old? : Option Elab.IncrementalState) := do
    let fm := FileMap.ofString src
    let (log, st?) ← match old?.filter (·.inputCtx.inputString == src) with
      | some st => pure (st.commandState.messages, some st)
      | none => pure <| match ← elaborateReusing importEnv path src old? with
        | .error log => (log, none)
        | .ok st => (st.commandState.messages, some st)
    let errors ← (log.toList.filter (·.severity == .error)).toArray.mapM fun m =>
      return ((fm.ofPosition m.pos).byteIdx, m.pos, ← m.toString)
    return (errors, st?)
  let (before, base?) ← errorsOf source before?
  let mut kept := edits.qsort (·.start.byteIdx < ·.start.byteIdx)
  let mut remaining := #[]
  let mut last? := none
  repeat
    let was := before.map (shiftedBy kept ·.1)
    let written := kept.map fun e => let s := shiftedBy kept e.start.byteIdx; (s, s + e.replacement.utf8ByteSize)
    let (after, st?) ← errorsOf (applyEdits source kept) base?
    last? := st?
    let bad := after.filter fun (q, _) => !was.contains q || written.any fun (s, t) => s ≤ q && q ≤ t
    remaining := after
    if bad.isEmpty then break
    let blamed := bad.filterMap fun (q, _) => commands.find? fun r =>
      r.start.byteIdx ≤ unshiftedBy kept q && unshiftedBy kept q < r.stop.byteIdx
    let next := kept.filter fun e => !blamed.any fun r => r.start ≤ e.start && e.stop ≤ r.stop
    for (_, pos, m) in bad do
      IO.println s!"{path}:{pos.line}:{pos.column}: error after the rewrite: {(m.splitOn "\n").headD ""}"
    if next.size == kept.size then
      IO.println s!"{path}: an error the rewrite caused lies outside every rewritten command; file left as is"
      kept := #[]; break
    IO.println s!"{path}: {kept.size - next.size} rewrite(s) in the command(s) holding those errors dropped"
    kept := next
    if kept.isEmpty then break
  return (kept, remaining, if kept.isEmpty then none else last?)

/-- Print the kept edits and the errors left, and stage the edited source; 3 when nothing is kept. -/
private def writeStage (path source stagePath : String) (kept : Array Edit)
    (remaining : Array (Nat × Position × String)) : IO UInt32 := do
  for (_, pos, m) in remaining do
    IO.println s!"{path}:{pos.line}:{pos.column}: error remains, as before the rewrite: {(m.splitOn "\n").headD ""}"
  if kept.isEmpty then return 3
  for e in kept do
    IO.println s!"{path}:{e.line}: {repr (String.Pos.Raw.extract source e.start e.stop)} -> {repr e.replacement}"
  IO.FS.writeFile stagePath (applyEdits source kept)
  return 0

private def unwrapStage (path declName stagePath : String) : IO UInt32 := do
  claimElaboration path
  let moduleName ← moduleNameOfPath path
  let source ← IO.FS.readFile path
  initSearchPath (← findSysroot) (← targetSearchPath)
  let (inputCtx, importEnv, frontend) ← match ← Elaborate.frontendOf path source (parseName moduleName)
      (refresh := true) with
    | .ok result => pure result
    | .error e =>
        for msg in e.messages.toList do IO.eprintln (← msg.toString)
        return 1
  let fileMap := inputCtx.fileMap
  let trees := frontend.commandState.infoState.trees.toArray
  let (references, _) ← (Server.findModuleRefs fileMap trees (localVars := false)).toLspModuleRefs
  let starts := (sitesNamed references declName (·.usages)).map (fileMap.lspPosToUtf8Pos ·.range.start)
  let starts := starts.foldl (fun acc p => if acc.contains p then acc else acc.push p) #[]
  if starts.isEmpty then IO.println s!"{path}: no use of `{declName}`"; return 3
  let at_ (p : String.Pos.Raw) := let q := fileMap.toPosition p; s!"{path}:{q.line}:{q.column}"
  -- The expected type the elaborator recorded at each term around a use, failed terms included
  -- (the callers fail now), as the head constant of its reducible normal form.
  let mut expected : Std.HashMap (Nat × Nat) (Array (Option Name)) := {}
  for tree in trees do
    for (ci, info) in tree.foldInfo (init := #[]) (fun ci i acc => acc.push (ci, i)) do
      let (stx, lctx, ty?) : Syntax × LocalContext × Option Expr := match info with
        | .ofTermInfo ti => (ti.stx, ti.lctx, ti.expectedType?)
        | .ofPartialTermInfo pi => (pi.stx, pi.lctx, pi.expectedType?)
        | _ => (.missing, {}, none)
      let some ty := ty? | continue
      let some r := stx.getRange? (canonicalOnly := true) | continue
      unless starts.any fun p => r.start ≤ p && p < r.stop do continue
      let head ← ci.runMetaM lctx do pure (← Meta.whnfR (← instantiateMVars ty)).getAppFn.constName?
      expected := expected.alter (r.start.byteIdx, r.stop.byteIdx) fun hs => some ((hs.getD #[]).push head)
  let expectedHeads (s : Syntax) : Array (Option Name) :=
    (s.getRange?.bind fun r => expected[(r.start.byteIdx, r.stop.byteIdx)]?).getD #[]
  let mut sites : Array (Array Edit) := #[]
  let mut unknown := 0
  let mut mentions := #[]
  for p in starts.qsort (·.byteIdx < ·.byteIdx) do
    let site : Except String (Option (Array Edit)) := match frontend.commands.findSome? (syntaxAt p) with
      | none => .error "the use has no source syntax"
      | some (leaf, parents) =>
        if !leaf.isIdent then .error s!"`{declName}` is written through notation"
        else
          let c? := commandCtxAt? trees p
          unwrapSite c? ((c?.map (·.env)).getD frontend.commandState.env) source expectedHeads leaf parents
    match site with
    | .ok (some es) => sites := sites.push (es.map fun e => { e with line := (fileMap.toPosition e.start).line })
    | .ok none => mentions := mentions.push p
    | .error why => IO.println s!"{at_ p}: unrecognised, left as is: {why}"; unknown := unknown + 1
  unless mentions.isEmpty do
    IO.println s!"{path}: mention, no rewrite ({mentions.size}): {", ".intercalate (mentions.map at_).toList}"
  -- A rewrite inside another's dropped text (the `| alt` of a `let some`) goes with it.
  let edits := sites.flatten
  let edits := edits.filter fun e => !edits.any fun o =>
    o.start ≤ e.start && e.stop ≤ o.stop && !(o.start == e.start && o.stop == e.stop)
  let summary (kept dropped : Nat) :=
    IO.println s!"{path}: unwrap `{declName}`: {sites.size} recognised, {kept} rewritten, {dropped} dropped by the error check, {mentions.size} mention(s), {unknown} unrecognised"
  if edits.isEmpty then summary 0 0; return 3
  let (kept, remaining, _) ← errorGate importEnv path source (frontend.commands.filterMap (·.getRange?)) edits
  let rewrote := sites.filter (·.all fun e => kept.any fun k => k.start == e.start && k.stop == e.stop)
  summary rewrote.size (sites.size - rewrote.size)
  writeStage path source stagePath kept remaining

/-! ## Converting where one type meets another

`coerce (A B f)...` follows a field or binder whose type changed: wherever a term of type `A` meets
the expected type `B`, it writes `f` applied to that term.  The sites are the elaborator's, never an
error message's: the file is elaborated with a `Coe A B` instance going through a marker `def` that
applies `f`.  The marker is no coercion declaration, so the elaborator's unfolding of the inserted
coercion stops at it, and every coerced term stands in the enclosing term node's elaborated
expression as the marker applied to it — the child node elaborating to that argument is the site,
with its own source range.  The edited text is then judged by `errorGate`, without the instances. -/

/-- One conversion: where a term of type `src` meets the expected type `dst`, apply `conv`. -/
private structure Coercion where
  src : String
  dst : String
  conv : String
  deriving Inhabited

private def parseCoercions : List String → Option (Array Coercion)
  | [] => some #[]
  | a :: b :: f :: rest => (#[{ src := a, dst := b, conv := f : Coercion }] ++ ·) <$> parseCoercions rest
  | _ => none

/-- The `i`th conversion's marker: a name no source can spell without guillemets. -/
private def coerceMarker (i : Nat) : String := s!"lean-refactor-coerce-{i}"

/-- `env` with each conversion's marker and a `Coe` instance through it. -/
private def withCoercions (cs : Array Coercion) (env : Environment) (opts : Options) : IO Environment := do
  -- With no conversion an axiom marks the site: `retype` reads the sites and never writes a conversion.
  -- `extern`, as `sorryAx` is, so a definition through it still compiles instead of failing codegen.
  let text := String.join (cs.mapIdx fun i c => if c.conv.isEmpty then
      s!"@[extern \"lean_refactor_marker\"] axiom «{coerceMarker i}» : {c.src} → {c.dst}\n\
      instance : Coe ({c.src}) ({c.dst}) := ⟨«{coerceMarker i}»⟩\n"
    else s!"def «{coerceMarker i}» (x : {c.src}) : {c.dst} := \
    {c.conv} x\ninstance : Coe ({c.src}) ({c.dst}) := ⟨«{coerceMarker i}»⟩\n").toList
  let st ← Elab.IO.processCommands (Parser.mkInputContext text "<coerce>") {} (Elab.Command.mkState env {} opts)
  if let some m := st.commandState.messages.toList.find? (·.severity == .error) then
    throw <| IO.userError s!"the conversions do not elaborate: {← m.toString}"
  return st.commandState.env

/-- Every term node of an info tree: its context, and the index of the nearest enclosing term node. -/
private partial def termNodes (ci? : Option Elab.ContextInfo) (parent? : Option Nat) :
    Elab.InfoTree → Array (Elab.ContextInfo × Elab.TermInfo × Option Nat) →
      Array (Elab.ContextInfo × Elab.TermInfo × Option Nat)
  | .context ctx t, acc => termNodes (ctx.mergeIntoOuter? ci?) parent? t acc
  | .node info kids, acc =>
    let (parent?, acc) := match ci?, info with
      | some ci, .ofTermInfo ti => (some acc.size, acc.push (ci, ti, parent?))
      | _, _ => (parent?, acc)
    kids.foldl (fun acc k => termNodes ci? parent? k acc) acc
  | .hole _, acc => acc

/-- Each marker application in `e`: which conversion, and the term it converts. -/
private def markerArgs (markers : Array Name) (e : Expr) : Array (Nat × Expr) := runST fun σ => do
  let acc : ST.Ref σ (Array (Nat × Expr)) ← ST.mkRef #[]
  e.forEach (ω := σ) (m := ST σ) fun
    | .app (.const n _) a => if let some i := markers.findIdx? (· == n) then acc.modify (·.push (i, a)) else pure ()
    | _ => pure ()
  acc.get

/-- Each marker's type `A → B`, and `T.f` (written `e.f`) when the marker is a `def` applying `T.f` to
    `x : T …` alone; an axiom marker has none. -/
private def markerShapes (env : Environment) (markers : Array Name) :
    Except String (Array (Expr × Expr) × Array (Option String)) := do
  let mut types := #[]
  let mut dots := #[]
  for m in markers do
    let some ci := env.find? m | throw s!"marker {m} was not declared"
    let .forallE _ a b _ := ci.type | throw s!"marker {m} is no function: {ci.type}"
    types := types.push (a, b)
    dots := dots.push <| match ci.value?, a.getAppFn.constName? with
      | some (.lam _ _ (.app (.const (.str t f) _) (.bvar 0)) _), some h => if t == h then some f else none
      | _, _ => none
  return (types, dots)

/-- A site: conversion `k` wanted at range `r`, the term node there, its elaborated term, and its
    parent's (none at a root, whose expected type decided). -/
private structure Site where
  k : Nat
  r : Syntax.Range
  ti : Elab.TermInfo
  x : Expr
  parent? : Option Expr
  /-- The function whose type argument, already fixed by another operand, is the only thing making the
      site's expected type the target (`n > i`, `a = b`): see `sharedTypeHead?`. -/
  shared? : Option Name := none

/-- Whether `a`'s type is its own, not the type argument it was elaborated at: a variable or a `v.count`
    has one, a literal `@OfNat.ofNat α 1 _` (result type `α`) has not, and `n + 1` has `n`'s. -/
private partial def fixesType (marker : Name) (a : Expr) : MetaM Bool := do
  unless a.isApp do return true
  let args := a.getAppArgs
  Meta.forallBoundedTelescope (← Meta.inferType a.getAppFn) args.size fun xs r => do
    let opens (d : Expr) := d.hasAnyFVar fun v => xs.any (· == .fvar v)
    unless opens r do return true
    for k in [:min xs.size args.size] do
      let b := args[k]!
      if b.hasLooseBVars || b.getAppFn.isConstOf marker then continue
      if (← xs[k]!.fvarId!.getBinderInfo).isExplicit && opens (← Meta.inferType xs[k]!) then
        if ← fixesType marker b then return true
    return false

/-- The head of the application in `p` passing `marker x` to a parameter whose type is a type argument
    (`α` of `LT.lt`, `HAdd.hAdd`, `Eq`) that another explicit operand of type `target` already fixes.
    There the expected type is the unifier's pick between two operands, not a parameter of that type:
    `n > i` with `n : USize` asks nothing of the list index `i`.  A parameter whose type is closed
    (`mk : USize → Vec`), or a type argument no other operand fixes (`(n, s) : USize × String`), is real. -/
private def sharedTypeHead? (marker : Name) (p x target : Expr) : MetaM (Option Name) := do
  let isSite (a : Expr) := a.isAppOfArity marker 1 && a.appArg! == x
  let some app := p.find? fun e => e.isApp && e.getAppArgs.any isSite | return none
  let args := app.getAppArgs
  let some j := args.findIdx? isSite | return none
  Meta.forallBoundedTelescope (← Meta.inferType app.getAppFn) args.size fun xs _ => do
    let opens (d : Expr) := d.hasAnyFVar fun v => xs.any (· == .fvar v)
    let some xj := xs[j]? | return none
    let dj ← Meta.inferType xj
    unless opens dj do return none
    for k in [:min xs.size args.size] do
      let a := args[k]!
      if k == j || a.hasLooseBVars || a.getAppFn.isConstOf marker then continue
      unless (← xs[k]!.fvarId!.getBinderInfo).isExplicit && opens (← Meta.inferType xs[k]!) do continue
      if (← fixesType marker a) && (← Meta.withNewMCtxDepth (Meta.isDefEq (← Meta.inferType a) target)) then
        return some (app.getAppFn.constName?.getD `fun)
    return none

/-- Every site of the markers in an elaborated file, and how many sit in an expansion with no range. -/
private def conversionSites (path : String) (fileMap : FileMap) (frontend : Elab.Frontend.State)
    (cs : Array Coercion) (markers : Array Name) (types : Array (Expr × Expr)) : IO (Array Site × Nat) := do
  let at_ (stx : Syntax) := match stx.getPos? with
    | some p => let q := fileMap.toPosition p; s!"{path}:{q.line}:{q.column}"
    | none => s!"{path}: (no position)"
  let nodes := frontend.commandState.infoState.trees.foldl (fun acc t => termNodes none none t acc) #[]
  let exprs ← nodes.mapM fun (ci, ti, _) => ci.runMetaM ti.lctx (instantiateMVars ti.expr)
  let parents := nodes.foldl (fun s (_, _, p?) => match p? with | some j => s.insert j | none => s)
    (∅ : Std.HashSet Nat)
  let marks : Std.HashMap Nat (Array (Nat × Expr)) :=
    parents.fold (fun m j => m.insert j (markerArgs markers exprs[j]!)) {}
  let index := frontend.commands.foldl indexNodes {}
  -- Every site; a node with no original range sits in a macro expansion.
  let mut sites : Array Site := #[]
  let mut unplaced := 0
  for (ci, ti, parent?) in nodes, x in exprs do
    let found ← match parent? with
      -- A node elaborating to the same term as its parent (parentheses) leaves the site to the parent.
      | some j => pure <| if exprs[j]! == x then #[] else
          ((marks.getD j #[]).filter (·.2 == x)).map (·.1) |>.toList.eraseDups.toArray
      -- A root has no enclosing term to hold the marker (a definition's body): its expected type decides.
      | none => match ti.expectedType? with
        | none => pure #[]
        | some expected =>
          try (Array.range cs.size).filterM fun k => ci.runMetaM ti.lctx do
              let ty ← Meta.inferType x
              let ex ← instantiateMVars expected
              pure ((← Meta.isDefEq ty types[k]!.1) && (← Meta.isDefEq ex types[k]!.2) && !(← Meta.isDefEq ty ex))
          -- A term nobody can type (a section variable outside the context it was recorded in) is no
          -- site to pass over: the run stops on it, naming it.
          catch e => throw <| IO.userError s!"{at_ ti.stx}: `{ti.stx.prettyPrint}`: its type does not infer, so \
            whether it meets {", ".intercalate (cs.map (·.dst)).toList} cannot be judged: {e}"
    if found.isEmpty then continue
    -- Faithful only when the node's syntax IS the source's at that range: an expansion can carry the
    -- range of the notation it came from (`SEVEN` elaborating its expansion `seven`).
    let source? := ownRange? index ti.stx
    for k in found do
      let shared? ← match parent? with
        | some j => try ci.runMetaM ti.lctx (sharedTypeHead? markers[k]! exprs[j]! x types[k]!.2)
          catch e => throw <| IO.userError s!"{at_ ti.stx}: `{ti.stx.prettyPrint}`: the parameter it meets \
            {cs[k]!.dst} at does not infer: {e}"
        | none => pure none
      match source? with
      | some r => unless sites.any (fun s => s.k == k && s.r == r) do
          sites := sites.push { k, r, ti, x, parent? := parent?.map (exprs[·]!), shared? }
      | none =>
        IO.println s!"{at_ ti.stx}: a {cs[k]!.src} → {cs[k]!.dst} site in a macro or notation expansion, \
          with no source range of its own; not rewritten"
        unplaced := unplaced + 1
  return (sites, unplaced)

/-- The edits applying conversion `k` at each `(k, range)`, innermost first, so a site holding another
    is written around the inner rewrite; a site whose rewrite does not parse is reported and left. -/
private def conversionEdits (env : Environment) (path source : String) (fileMap : FileMap)
    (cs : Array Coercion) (dots : Array (Option String)) (sites : Array (Nat × Syntax.Range)) : IO (Array Edit) := do
  let mut written : Array Edit := #[]
  for (k, r) in sites.qsort fun (_, r) (_, s) => r.stop.byteIdx - r.start.byteIdx < s.stop.byteIdx - s.start.byteIdx do
    let text := textWithEdits source r.start r.stop written
    -- An identifier, or a projection ending in one (`(g n).count`), takes `.f` into that name, which the
    -- elaborator reads as one more field; anything else goes through `fillForm`, which brackets it unless
    -- the parse reads it as one node in its hole (`SEVEN.f` would be one name).
    let ident := (Parser.runParserCategory env `term text).toOption.any fun s =>
      s.isIdent || (s.isOfKind ``Lean.Parser.Term.proj && s.getArgs.back?.any (·.isIdent))
    let some replacement := (match dots[k]!, ident with
      | some f, true => some s!"{text}.{f}"
      | some f, false => fillForm env #[.hole 0, .text s!".{f}"] #[text]
      | none, _ => fillForm env #[.text s!"({cs[k]!.conv} ", .hole 0, .text ")"] #[text])
      | IO.println s!"{path}:{(fileMap.toPosition r.start).line}: `{text}` with {cs[k]!.conv} applied does not parse; not rewritten"
        continue
    written := written.push { start := r.start, stop := r.stop, line := (fileMap.toPosition r.start).line, replacement }
  return written.filter fun e => !written.any fun o =>
    o.start ≤ e.start && e.stop ≤ o.stop && !(o.start == e.start && o.stop == e.stop)

private def coerceStage (path stagePath : String) (cs : Array Coercion) : IO UInt32 := do
  claimElaboration path
  let moduleName ← moduleNameOfPath path
  let source ← IO.FS.readFile path
  initSearchPath (← findSysroot) (← targetSearchPath)
  let (inputCtx, importEnv, frontend) ← match ← Elaborate.frontendOf path source (parseName moduleName)
      (prepare := withCoercions cs) (refresh := true) with
    | .ok result => pure result
    | .error e =>
        for msg in e.messages.toList do IO.eprintln (← msg.toString)
        return 1
  let fileMap := inputCtx.fileMap
  let env := frontend.commandState.env
  let markers := (Array.range cs.size).map (Name.mkSimple ∘ coerceMarker)
  let (types, dots) ← IO.ofExcept <| (markerShapes env markers).mapError (s!"{path}: " ++ ·)
  let (all, unplaced) ← conversionSites path fileMap frontend cs markers types
  for s in all do if let some f := s.shared? then
    IO.println s!"{path}:{(fileMap.toPosition s.r.start).line}: `{String.Pos.Raw.extract source s.r.start s.r.stop}` \
      meets {cs[s.k]!.dst} only beside another {cs[s.k]!.dst} operand of {f}; which side converts is no \
      parameter's decision, not rewritten"
  let sites := all.filterMap fun s => if s.shared?.isSome then none else some (s.k, s.r)
  -- One range wanting two conversions is ambiguous: neither is written.
  let ambiguous := sites.filter fun (k, r) => sites.any fun (k', r') => r' == r && k' != k
  for (k, r) in ambiguous do
    IO.println s!"{path}:{(fileMap.toPosition r.start).line}: wants both {cs[k]!.conv} and another \
      conversion; not rewritten"
  let edits ← conversionEdits env path source fileMap cs dots (sites.filter (!ambiguous.contains ·))
  if edits.isEmpty then
    for m in frontend.commandState.messages.toList.filter (·.severity == .error) do
      IO.println s!"{path}:{m.pos.line}:{m.pos.column}: error, no conversion site: {((← m.toString).splitOn "\n").headD ""}"
    IO.println s!"{path}: no conversion site"
    return 3
  let (kept, remaining, _) ← errorGate importEnv path source (frontend.commands.filterMap (·.getRange?)) edits
  IO.println s!"{path}: coerce: {sites.size} site(s) in {edits.size} edit(s), {kept.size} kept, \
    {edits.size - kept.size} dropped by the error check, {unplaced} in macro expansions, {ambiguous.size} ambiguous"
  writeStage path source stagePath kept remaining

/-- Stage the selected files in import order: a file is elaborated once every selected module it
    imports has settled, because its elaboration reads their `.olean`s.  With `--apply` each wave is
    written and its modules built before the next; in a preview, a file with rewrites holds back its
    importers, which only an applied run can elaborate. -/
private def coerceGlob (stage pattern : String) (args : Array String) (apply : Bool) : IO UInt32 := do
  if ← staleSplitParts then return 1
  let files ← selectedFiles pattern
  if files.isEmpty then return 1
  let mods ← files.mapM fun p => moduleNameOfPath p
  let mut imports : Array (Array Nat) := #[]
  -- Each file's imports that lake builds (the toolchain's ship prebuilt and are no lake target).
  let mut built : Array (Array Name) := #[]
  for p in files do
    let (is, _, log) ← Elab.parseImports (← IO.FS.readFile p) p
    if log.hasErrors then
      for m in log.toList do IO.eprintln (← m.toString)
      return 1
    imports := imports.push (is.filterMap fun i => mods.findIdx? (· == i.module.toString))
    built := built.push (← lakeTargets is)
  let jobs ← scanJobs
  -- none: not staged yet; some true: its importers may be elaborated; some false: they may not.
  let mut settled : Array (Option Bool) := files.map fun _ => none
  let mut status : UInt32 := 0
  repeat
    let pending := (Array.range files.size).filter (settled[·]!.isNone)
    for i in pending do
      if let some j := imports[i]!.find? (settled[·]! == some false) then
        IO.println s!"{files[i]!}: not elaborated: it imports {mods[j]!}, which \
          {if apply then "does not build" else "has rewrites that only --apply writes"}"
        settled := settled.set! i (some false)
    let ready := pending.filter fun i => settled[i]!.isNone && imports[i]!.all (settled[·]! == some true)
    if ready.isEmpty then break
    -- A file is elaborated against its imports' `.olean`s, which say what the source says only when the
    -- module builds: an importer of a red module would be edited against a stale or missing one.
    -- A preview only checks that they are built (`--no-build`): it changes nothing, `.lake` included.
    let build := #["lake", "build"] ++ (if apply then #[] else #["--no-build"])
    let why := if apply then "does not build" else "is not up to date"
    let need := (ready.flatMap (built[·]!)).toList.eraseDups.toArray
    unless need.isEmpty do
      let b ← capped (build ++ need.map toString)
      if b.exitCode != 0 then
        IO.eprint b.stdout; IO.eprint b.stderr
        let red ← need.filterM fun m => return (← capped (build.push m.toString)).exitCode != 0
        for i in ready do
          for m in built[i]!.filter red.contains do IO.eprintln s!"{files[i]!}: imports {m}, which {why}"
        IO.eprintln s!"stopped: {", ".intercalate (red.map toString).toList} {why}; fix it \
          (`lake build {red.getD 0 need[0]!}`) before rerunning, no importer of it was edited"
        return 1
    let outputs ← mapFilesParallel jobs (ready.map (files[·]!)) fun p =>
      spawnSelfStreaming (#[stage, p, stagePathFor p] ++ args)
    for (i, o) in ready.zip outputs do
      IO.print o.stdout; IO.eprint o.stderr
      let path := files[i]!
      if o.exitCode == 0 || o.exitCode == 3 then
        if o.exitCode == 0 && apply then IO.FS.writeFile path (← IO.FS.readFile (stagePathFor path))
        dropStagedFiles #[path]
        settled := settled.set! i (some (o.exitCode == 3 || apply))
      else
        IO.eprintln s!"{path}: staging child exited {o.exitCode}; file left as it was"
        settled := settled.set! i (some false); status := 1
    unless apply do continue
    for i in ready do
      unless settled[i]! == some true do continue
      let b ← capped #["lake", "build", mods[i]!]
      if b.exitCode != 0 then
        IO.eprint b.stdout; IO.eprint b.stderr
        IO.eprintln s!"{files[i]!}: `lake build {mods[i]!}` failed after the rewrite; its importers wait"
        settled := settled.set! i (some false); status := 1
  unless apply do IO.println "preview only; pass --apply to write"
  return status

/-! ## Retyping a binder at its source

`retype A B` follows the same change as `coerce`, but fixes a meeting where it starts: a variable
whose binder writes the type `A` and meets an expected `B` gets `B` written in its binder, and a
definition whose body is a `B` against a written result type `A` gets `B` as its result type.  The
sites are `coerce`'s, read off a file elaborated with axiom markers both ways; the variable's binder is
its binder node in the info trees, found in the syntax tree.  Each round is judged by `errorGate` under
the same markers, so only an error of another kind drops a retype, and the file is elaborated again
until no retype is left: a retyped binder makes the callers passing an `A` into new sites. -/

/-- The kinds that write binder names, then (optionally) `:` and their type. -/
private def binderKinds : Array SyntaxNodeKind := #[``Lean.Parser.Term.explicitBinder,
  ``Lean.Parser.Term.implicitBinder, ``Lean.Parser.Term.strictImplicitBinder, ``Lean.Parser.Term.typeAscription,
  ``Lean.Parser.Term.basicFun, ``Lean.Parser.Term.letIdDecl, ``Lean.Parser.Term.forall,
  ``Lean.unbracketedExplicitBinders, ``Lean.bracketedExplicitBinders]

/-- The path from `stx` down to the innermost node spanning exactly bytes `b0`–`b1`, outermost first. -/
private partial def pathTo (stx : Syntax) (b0 b1 : Nat) : Array Syntax :=
  match stx.getRange? with
  | some r =>
    if b0 < r.start.byteIdx || r.stop.byteIdx < b1 then #[] else
    match stx.getArgs.findSome? fun c => let p := pathTo c b0 b1; if p.isEmpty then none else some p with
    | some p => #[stx] ++ p
    | none => if r.start.byteIdx == b0 && r.stop.byteIdx == b1 then #[stx] else #[]
  | none => #[]

/-- The names a binder writes: identifiers and `_`, not those of a binder nested in it, nor the
    hygiene marker of a bracket. -/
private partial def binderNames (xs : Array Syntax) : Array Syntax := xs.flatMap fun s =>
  if s.isOfKind hygieneInfoKind || binderKinds.contains s.getKind then #[]
  else if s.isIdent || s.isOfKind ``Lean.Parser.Term.hole then #[s] else binderNames s.getArgs

private def isColon (s : Syntax) : Bool := s.isAtom && s.getAtomVal == ":"

/-- The type after `:` in a node that begins with it, through wrappers of one child (`optType`, `typeSpec`). -/
private partial def typeAfterColon? (s : Syntax) : Option Syntax :=
  if s.getNumArgs ≥ 2 && isColon s[0] then some s[1] else if s.getNumArgs == 1 then typeAfterColon? s[0] else none

/-- The first atom of `s`: a bracket's own token, whatever node wraps it. -/
private partial def firstAtom? (s : Syntax) : Option String :=
  if s.isAtom then some s.getAtomVal else s.getArgs.findSome? firstAtom?

/-- The binder writing the name at `r` in `cmd`: its node, its written type and the names it binds;
    or why there is none to retype. -/
private def binderOf (cmd : Syntax) (r : Syntax.Range) : Except String (Syntax × Syntax × Array Syntax) := do
  let within (s : Syntax) := s.getRange?.any fun q => q.start ≤ r.start && r.stop ≤ q.stop
  for n in (pathTo cmd r.start.byteIdx r.stop.byteIdx).pop.reverse do
    if n.isOfKind ``Lean.Parser.Command.structure then throw "a structure field: a representation decision, reported only"
    if n.isOfKind ``Lean.Parser.Term.matchAlt && within n[1] then throw "bound by a pattern; left for coerce or by hand"
    unless binderKinds.contains n.getKind do continue
    let args := n.getArgs
    -- The names come before the first atom after an opening bracket; the type after `:`.
    let b := ((List.range args.size).drop 1).find? (args[·]!.isAtom) |>.getD args.size
    let t? := if args[b]?.any isColon then some b
      else ((List.range b).drop 1).find? fun i => (typeAfterColon? args[i]!).isSome
    let names := args.extract 0 (t?.getD b)
    unless names.any within do continue
    let ty? := t?.bind fun i => if args[i]!.isAtom then args[i+1]? else typeAfterColon? args[i]!
    let some ty := ty?.filter (·.getRange?.isSome) | throw "its binder writes no type"
    return (n, ty, binderNames names)
  throw "no written binder (auto-bound, or bound by a tactic); left for coerce or by hand"

/-- The first node of `kind` in `stx`. -/
private partial def firstOfKind (kind : SyntaxNodeKind) (stx : Syntax) : Option Syntax :=
  if stx.isOfKind kind then some stx else stx.getArgs.findSome? (firstOfKind kind)

/-- The position of an info tree's first node: where its command starts. -/
private partial def firstPos : Elab.InfoTree → Option String.Pos.Raw
  | .context _ t => firstPos t
  | .node i kids => i.stx.getPos? <|> kids.toArray.findSome? firstPos
  | .hole _ => none

/-- One retype: its edit, what it says, and each name it retypes — its start before the edit, and its
    offset into the replacement when the edit rewrites the name too. -/
private structure Retype where
  edit : Edit
  note : String := ""
  tracks : Array (Nat × Option Nat) := #[]

/-- One round's retypes, the sites no retype is for (as report lines), and the uses of a retyped
    variable where an `A` is needed.  `retyped`/`dropped` are names' starts in `text`. -/
private def retypePlan (path text src dst : String) (fileMap : FileMap) (env : Environment)
    (fe : Elab.Frontend.State) (sites : Array Site) (retyped dropped : Array Nat) :
    Array Retype × Array String × Array Site := Id.run do
  let cmds := fe.commands
  let inside (q r : Syntax.Range) := q.start ≤ r.start && r.stop ≤ q.stop
  let cmdOf (r : Syntax.Range) := cmds.findIdx? fun c => c.getRange?.any (inside · r)
  let at_ (r : Syntax.Range) := let q := fileMap.toPosition r.start; s!"{path}:{q.line}:{q.column}"
  let textOf (r : Syntax.Range) := String.Pos.Raw.extract text r.start r.stop
  -- Each variable's binder name and the command whose elaboration bound it.
  let mut binders : Array (FVarId × Syntax.Range × Option Nat) := #[]
  -- Each variable and a command that uses it other than at its binder.
  let mut occurs : Std.HashSet (FVarId × Option Nat) := {}
  for t in fe.commandState.infoState.trees.toArray do
    let c := (firstPos t).bind fun p => cmdOf ⟨p, p⟩
    for (_, ti, _) in termNodes none none t #[] do
      if let (true, .fvar id, some r) := (ti.isBinder, ti.expr, ti.stx.getRange?) then
        binders := binders.push (id, r, c)
      else if let .fvar id := ti.expr then occurs := occurs.insert (id, c)
  let mut reports : Array String := #[]
  let mut needs : Array Site := #[]
  let mut asked : Array (Syntax × Syntax × Array Syntax × Syntax × Bool) := #[]  -- binder, type, names, name, in `variable`
  let mut wanting : Array (Syntax.Range × Option Nat) := #[]
  let mut results : Array Syntax := #[]
  for s in sites do
    if let (0, some f) := (s.k, s.shared?) then
      reports := reports.push s!"{at_ s.r}: `{textOf s.r}` meets {dst} only beside another {dst} operand of {f}; \
        not retyped, left for coerce or by hand"
      continue
    let binder? : Option Syntax.Range := match s.x with
      | .fvar id => (binders.find? fun (b, _, _) => b == id).map fun (_, r, _) => r
      | _ => none
    if s.k == 1 then
      if binder?.any (retyped.contains ·.start.byteIdx) then needs := needs.push s; continue
      if let some p := s.parent? then
        let ctor? := p.find? fun e => e.getAppFn.constName?.any (fun c => (env.find? c).any (·.isCtor)) &&
          e.getAppArgs.any fun a => a.isApp && a.appArg! == s.x && a.appFn!.isConstOf (.mkSimple (coerceMarker 1))
        reports := reports.push <| match ctor? >>= (·.getAppFn.constName?) with
          | some c => s!"{at_ s.r}: a {dst} given to a field of type {src} of {c}: a representation decision, reported only"
          | none => s!"{at_ s.r}: `{textOf s.r}`, a {dst}, meets {src}: left for coerce"
        continue
      -- A root: the definition's body, against its written result type.
      let some ci := cmdOf s.r | continue
      let ty? := (pathTo cmds[ci]! s.r.start.byteIdx s.r.stop.byteIdx).reverse.findSome? fun n =>
        n.getArgs.findSome? fun a =>
          if a.isOfKind ``Lean.Parser.Command.declSig || a.isOfKind ``Lean.Parser.Command.optDeclSig then
            (firstOfKind ``Lean.Parser.Term.typeSpec a.getArgs.back!).map (·[1]) else none
      match ty?, ty? >>= (·.getRange?) with
      | some ty, some r =>
        if dropped.contains r.start.byteIdx then
          reports := reports.push s!"{at_ s.r}: the body is a {dst}; retyping the result type was dropped by the error check"
        else unless results.any (·.getRange? == some r) do results := results.push ty
      | _, _ => reports := reports.push s!"{at_ s.r}: the body is a {dst} and no result type is written; left for coerce"
      continue
    let some br := binder?
      | reports := reports.push <| if s.x.isFVar
          then s!"{at_ s.r}: `{textOf s.r}` has no written binder (auto-bound); left for coerce or by hand"
          else s!"{at_ s.r}: `{textOf s.r}` is no variable; left for coerce"
        continue
    if dropped.contains br.start.byteIdx then
      reports := reports.push s!"{at_ s.r}: `{textOf s.r}`: retyping its binder was dropped by the error check"; continue
    let some ci := cmdOf br | reports := reports.push s!"{at_ s.r}: `{textOf s.r}`: its binder lies in no command"; continue
    match binderOf cmds[ci]! br with
    | .error why => reports := reports.push s!"{at_ s.r}: `{textOf s.r}`: {why}"
    | .ok (n, ty, names) =>
      let some name := names.find? (·.getRange? == some br)
        | reports := reports.push s!"{at_ s.r}: `{textOf s.r}`: its binder `{textOf br}` is none of the names \
            `{textOf (n.getRange?.getD br)}` writes; not retyped"
          continue
      let isVar := cmds[ci]!.isOfKind ``Lean.Parser.Command.variable
      if isVar then wanting := wanting.push (br, cmdOf s.r)
      unless asked.any (fun (_, _, _, x, _) => x.getRange? == some br) do asked := asked.push (n, ty, names, name, isVar)
  -- A `variable` is retyped only when every declaration whose elaboration binds it wants it.
  let mut keep := #[]
  for a@(_, _, _, name, isVar) in asked do
    let some br := name.getRange? | continue
    if isVar then
      let own := cmdOf br
      -- A command binding `x` without using it (`variable (x)` re-bracketing it, a `local notation`) wants nothing.
      let users := (binders.filter fun (id, r, c) => r == br && c != own && occurs.contains (id, c)).map (·.2.2)
        |>.toList.eraseDups
      let wants := (wanting.filter (·.1 == br)).map (·.2) |>.toList.eraseDups
      unless users.all wants.contains do
        reports := reports.push s!"{at_ br}: variable `{name.getId}` is wanted as {dst} by {wants.length} of the \
          {users.length} declarations binding it; not retyped"
        continue
    keep := keep.push a
  let mut out : Array Retype := results.filterMap fun ty => ty.getRange?.map fun r =>
    { edit := { start := r.start, stop := r.stop, line := (fileMap.toPosition r.start).line, replacement := dst },
      note := " (result type)", tracks := #[(r.start.byteIdx, none)] }
  -- One edit per binder node: its type when every name it binds is retyped, else the group split.
  for (n, ty, names, _, isVar) in keep do
    let some nr := n.getRange? | continue
    if out.any (·.edit.start == nr.start) then continue
    let wanted := names.filter fun x => keep.any fun (n', _, _, name, _) => n'.getRange? == some nr && name.getRange? == x.getRange?
    let some tr := ty.getRange? | continue
    let line := (fileMap.toPosition nr.start).line
    let note := if isVar then " (the variable: every declaration binding it wants it)" else ""
    let starts := wanted.filterMap (·.getRange?.map (·.start.byteIdx))
    if wanted.size == names.size then
      let edit : Edit := { start := tr.start, stop := tr.stop, line := line, replacement := dst }
      out := out.push { edit := edit, note := note, tracks := starts.map fun p => (p, none) }
      continue
    let args := n.getArgs
    let some opener := (args[0]?.filter (fun _ => args.size ≥ 2 && args.back!.isAtom)).bind firstAtom?
      | reports := reports.push s!"{at_ nr}: `{textOf nr}` binds {names.size} names with no brackets to split them; not retyped"
        continue
    let tail := String.Pos.Raw.extract text tr.stop (args.back!.getPos?.getD tr.stop)
    -- Runs of consecutive names alike in being retyped, each its own bracket.
    let mut runs : Array (Bool × Array Syntax) := #[]
    for x in names do
      let w := wanted.any (·.getRange? == x.getRange?)
      runs := match runs.back? with
        | some (w', xs) => if w' == w then runs.pop.push (w, xs.push x) else runs.push (w, #[x])
        | none => #[(w, #[x])]
    let mut replacement := ""
    let mut tracks := #[]
    for (w, xs) in runs do
      if !replacement.isEmpty then replacement := replacement ++ " "
      replacement := replacement ++ opener
      for x in xs do
        if !replacement.endsWith opener then replacement := replacement ++ " "
        let some xr := x.getRange? | continue
        if w then tracks := tracks.push (xr.start.byteIdx, some replacement.utf8ByteSize)
        replacement := replacement ++ textOf xr
      replacement := replacement ++ s!" : {if w then dst else textOf tr}{tail}{args.back!.getAtomVal}"
    let edit : Edit := { start := nr.start, stop := nr.stop, line := line, replacement := replacement }
    out := out.push { edit := edit, note := s!" (split from {repr (textOf nr)})", tracks := tracks }
  return (out, reports, needs)

/-- `retype A B` on one file, staged: retype to a fixed point, then report what is left, and with
    `conv? = some g` write `(g x)` where a retyped `x` is used as an `A`. -/
private def retypeStage (path stagePath src dst : String) (conv? : Option String) : IO UInt32 := do
  claimElaboration path
  let moduleName ← moduleNameOfPath path
  let source ← IO.FS.readFile path
  initSearchPath (← findSysroot) (← targetSearchPath)
  let cs : Array Coercion := #[{ src, dst, conv := "" }, { src := dst, dst := src, conv := conv?.getD "" }]
  let marked ← IO.mkRef (none : Option Environment)
  let (ctx0, _, fe0) ← match ← Elaborate.frontendOf path source (parseName moduleName)
      (prepare := fun env opts => do let e ← withCoercions cs env opts; marked.set e; pure e) (refresh := true) with
    | .ok result => pure result
    | .error e =>
        for msg in e.messages.toList do IO.eprintln (← msg.toString)
        return 1
  let some menv ← marked.get | throw <| IO.userError s!"{path}: the markers were never declared"
  let markers := (Array.range cs.size).map (Name.mkSimple ∘ coerceMarker)
  let (types, dots) ← IO.ofExcept <| (markerShapes menv markers).mapError (s!"{path}: " ++ ·)
  let mut text := source
  let mut fileMap := ctx0.fileMap
  let mut fe := fe0
  let mut retyped : Array Nat := #[]
  let mut dropped : Array Nat := #[]
  let mut count := 0
  let mut rounds := 0
  let mut remaining : Array (Nat × Position × String) := #[]
  -- `text` elaborated as the gate elaborates it (no options), once known: the first round's `fe` has
  -- the module's options, every later one is the gate's own elaboration of the kept edits.
  let mut base? : Option Elab.IncrementalState := none
  repeat
    let (sites, _) ← conversionSites path fileMap fe cs markers types
    let (plan, reports, needs) := retypePlan path text src dst fileMap fe.commandState.env fe sites retyped dropped
    progress s!"{path}: round {rounds + 1}: {sites.size} site(s), {plan.size} retype(s) planned"
    if base?.isNone then
      base? ← match ← elaborateReusing menv path text with
        | .ok st => pure (some st)
        | .error log =>
          for m in log.toList do IO.eprintln (← m.toString)
          throw <| IO.userError s!"{path}: the header does not parse for the error check"
    let errors ← (fe.commandState.messages.toList.filter (·.severity == .error)).toArray.mapM fun m =>
      return ((fileMap.ofPosition m.pos).byteIdx, m.pos, ← m.toString)
    remaining := errors
    if plan.isEmpty then
      reports.forM IO.println
      for s in needs do
        IO.println s!"{path}:{(fileMap.toPosition s.r.start).line}: `{String.Pos.Raw.extract text s.r.start s.r.stop}`, \
          retyped to {dst}, is used where {src} is needed{if conv?.isSome then "" else "; left for coerce"}"
      if let some _ := conv? then
        let edits ← conversionEdits fe.commandState.env path text fileMap cs dots (needs.map (1, ·.r))
        let (kept, rest, _) ← errorGate menv path text (fe.commands.filterMap (·.getRange?)) edits base?
        for e in kept do
          IO.println s!"{path}:{e.line}: convert {repr (String.Pos.Raw.extract text e.start e.stop)} -> {repr e.replacement}"
        text := applyEdits text kept; remaining := rest; count := count + kept.size
      break
    rounds := rounds + 1
    let gate (edits : Array Edit) := do
      let (kept, _, st?) ← errorGate menv path text (fe.commands.filterMap (·.getRange?)) edits base?
      pure (kept, st?)
    let all ← gate (plan.map (·.edit))
    let mut kept := all.1
    let mut next? := all.2
    -- An error outside every retyped command (a caller) blames no one retype: judge each alone, then together.
    if kept.isEmpty && plan.size > 1 then
      IO.println s!"{path}: judging the {plan.size} retypes one at a time"
      let alone ← plan.filterM fun t => return !(← gate #[t.edit]).1.isEmpty
      unless alone.isEmpty do
        let together ← gate (alone.map (·.edit))
        kept := together.1; next? := together.2
    let isKept (e : Edit) := kept.any fun k => k.start == e.start && k.stop == e.stop
    retyped := retyped.map (shiftedBy kept ·)
    dropped := dropped.map (shiftedBy kept ·)
    for t in plan do
      if isKept t.edit then
        IO.println s!"{path}:{t.edit.line}: retype {repr (String.Pos.Raw.extract text t.edit.start t.edit.stop)} -> \
          {repr t.edit.replacement}{t.note}"
        retyped := retyped ++ t.tracks.map fun (p, off?) => match off? with
          | some o => shiftedBy kept t.edit.start.byteIdx + o
          | none => shiftedBy kept p
      else dropped := dropped ++ t.tracks.map (shiftedBy kept ·.1)
    if kept.isEmpty then continue
    count := count + kept.size
    text := applyEdits text kept
    -- The gate's last elaboration is of `text` under the markers: the next round's.
    let some st := next? | throw <| IO.userError s!"{path}: the error check kept {kept.size} retype(s) but \
      handed back no elaboration of them"
    fileMap := st.inputCtx.fileMap
    fe := st.toState
    base? := some st
  for (_, pos, m) in remaining do
    IO.println s!"{path}:{pos.line}:{pos.column}: error of another kind remains: {(m.splitOn "\n").headD ""}"
  IO.println s!"{path}: retype: {count} edit(s) in {rounds} round(s)"
  if text == source then return 3
  IO.FS.writeFile stagePath text
  return 0

/-! ## Dropping a conversion that has become redundant

`uncoerce (A B f)...` follows a binder whose type went from `A` to `B`: the source still applies
`f : A → B` to a term that is already a `B`, or where an `A` is expected again.  The file is elaborated
with markers that make both meetings elaborate: a `Coe B A` through an axiom `back`, so `f x` with
`x : B` reads `f (back x)` and `f x` in an `A` position reads `back (f x)`; and, for `f = A.g`, an
identity `B.g`, so the field access `x.g` with `x : B` resolves.  A round trip `f (g y)` through a
listed `g : B → A` is dropped only where `simp` proves `f (g y) = y`.  Each marker read off the info
trees names a conversion's range and its argument's; the edit is judged by `errorGate`, unmarked. -/

private def uncoerceMarker (kind : String) (i : Nat) : Name := .mkSimple s!"lean-refactor-uncoerce-{kind}-{i}"

/-- `env` with each conversion's `back` axiom, its `Coe B A` through it, `fwd` (`f` read back as a
    constant), the identity `B.g` where `f` is `A.g` and `B.g` does not exist, and every round trip
    `simp` proves. -/
private def withRedundancy (cs : Array Coercion) (env : Environment) (opts : Options) : IO Environment := do
  let run (env : Environment) (text : String) : IO (Environment × Option Message) := do
    let st ← Elab.IO.processCommands (Parser.mkInputContext text "<uncoerce>") {} (Elab.Command.mkState env {} opts)
    return (st.commandState.env, st.commandState.messages.toList.find? (·.severity == .error))
  let (env, err?) ← run env <| String.join (cs.mapIdx fun i c =>
    s!"axiom {uncoerceMarker "back" i} : {c.dst} → {c.src}\nnoncomputable instance : Coe ({c.dst}) ({c.src}) := \
    ⟨{uncoerceMarker "back" i}⟩\ndef {uncoerceMarker "fwd" i} (x : {c.src}) : {c.dst} := {c.conv} x\n").toList
  if let some m := err? then throw <| IO.userError s!"the conversions do not elaborate: {← m.toString}"
  let mut env := env
  for i in [0:cs.size] do
    let some (.defnInfo d) := env.find? (uncoerceMarker "fwd" i) | continue
    let some (.axiomInfo b) := env.find? (uncoerceMarker "back" i) | continue
    let .lam _ a body _ := d.value | continue
    let .forallE _ dst _ _ := b.type | continue
    match body.getAppFn.constName?, a.getAppFn.constName?, dst.getAppFn.constName? with
    | some (.str t g), some ah, some bh =>
        if t == ah && !env.contains (.str bh g) then
          let (e, err?) ← run env s!"def {Name.str bh g} (x : {cs[i]!.dst}) : {cs[i]!.dst} := x\n"
          if let some m := err? then throw <| IO.userError s!"the identity {Name.str bh g} does not elaborate: {← m.toString}"
          env := e
    | _, _, _ => pure ()
    for j in [0:cs.size] do
      if cs[j]!.src != cs[i]!.dst || cs[j]!.dst != cs[i]!.src then continue
      let (e, err?) ← run env s!"theorem {uncoerceMarker s!"trip-{j}" i} (y : {cs[i]!.dst}) : \
        {cs[i]!.conv} ({cs[j]!.conv} y) = y := by simp\n"
      if err?.isNone then env := e
  return env

private def uncoerceStage (path stagePath : String) (cs : Array Coercion) : IO UInt32 := do
  claimElaboration path
  let moduleName ← moduleNameOfPath path
  let source ← IO.FS.readFile path
  initSearchPath (← findSysroot) (← targetSearchPath)
  let (inputCtx, importEnv, frontend) ← match ← Elaborate.frontendOf path source (parseName moduleName)
      (prepare := withRedundancy cs) (refresh := true) with
    | .ok result => pure result
    | .error e =>
        for msg in e.messages.toList do IO.eprintln (← msg.toString)
        return 1
  let fileMap := inputCtx.fileMap
  let env := frontend.commandState.env
  let lineOf (p : String.Pos.Raw) := (fileMap.toPosition p).line
  -- Each conversion's constant, its `A`, and its identity `B.g` when one was declared here.
  let backs := (Array.range cs.size).map (uncoerceMarker "back")
  let mut convs := #[]
  let mut srcs := #[]
  let mut ids := #[]
  for i in [0:cs.size] do
    let some (.defnInfo d) := env.find? (uncoerceMarker "fwd" i) | throw <| IO.userError s!"{path}: marker of {cs[i]!.conv} was not declared"
    let .lam _ a body _ := d.value | throw <| IO.userError s!"{path}: marker of {cs[i]!.conv} is no function: {d.value}"
    let some f := body.getAppFn.constName? | throw <| IO.userError s!"{path}: {cs[i]!.conv} is not a constant: {body}"
    convs := convs.push f; srcs := srcs.push a
    let some (.axiomInfo b) := env.find? backs[i]! | throw <| IO.userError s!"{path}: marker {backs[i]!} was not declared"
    ids := ids.push <| match b.type, f with
      | .forallE _ dst _ _, .str _ g => (dst.getAppFn.constName?.map (Name.str · g)).filter fun n => env.contains n && !importEnv.contains n
      | _, _ => none
  let trips := (Array.range cs.size).flatMap fun i => ((Array.range cs.size).filter fun j =>
    env.contains (uncoerceMarker s!"trip-{j}" i)).map (i, ·)
  for i in [0:cs.size] do
    for j in [0:cs.size] do
      if cs[j]!.src == cs[i]!.dst && cs[j]!.dst == cs[i]!.src && !trips.contains (i, j) then
        IO.println s!"{path}: simp does not prove {cs[i]!.conv} ({cs[j]!.conv} y) = y; that round trip is kept"
  let argOf (k : Nat) (e : Expr) : Option Expr := if e.isAppOf convs[k]! && e.isApp then some e.appArg! else none
  let nodes := frontend.commandState.infoState.trees.foldl (fun acc t => termNodes none none t acc) #[]
  let exprs ← nodes.mapM fun (ci, ti, _) => ci.runMetaM ti.lctx (instantiateMVars ti.expr)
  let parents := nodes.foldl (fun s (_, _, p?) => match p? with | some j => s.insert j | none => s)
    (∅ : Std.HashSet Nat)
  let marks : Std.HashMap Nat (Array (Nat × Expr)) :=
    parents.fold (fun m j => m.insert j (markerArgs backs exprs[j]!)) {}
  -- (site range, the argument it drops to) of every redundant conversion.
  let index := frontend.commands.foldl indexNodes {}
  let mut sites : Array (Syntax.Range × Expr) := #[]
  let mut unplaced := 0
  for (ci, ti, parent?) in nodes, e in exprs do
    -- A node elaborating to the same term as its parent (parentheses) leaves the site to the parent.
    if parent?.any (exprs[·]! == e) then continue
    let mut found : Array Expr := #[]
    for k in [0:cs.size] do
      if let some id := ids[k]! then if e.isAppOf id && e.isApp then found := found.push e.appArg!
      let some x := argOf k e | continue
      -- `back y`: the argument is a `B` as it stands.  A marker deeper in it (`a + b` with `a b : B`,
      -- whose binop coerces the leaves) leaves the argument as written to the gate.
      if x.isAppOfArity backs[k]! 1 then found := found.push x.appArg!
      else if !(markerArgs #[backs[k]!] x).isEmpty then found := found.push x
      for (_, j) in trips.filter (·.1 == k) do if let some y := argOf j x then found := found.push y
      let expectedA ← match parent? with
        | some j => pure <| (marks.getD j #[]).contains (k, e)
        | none => match ti.expectedType? with
          | none => pure false
          | some ex => try ci.runMetaM ti.lctx do Meta.isDefEq (← instantiateMVars ex) srcs[k]!
              catch err => IO.println s!"{path}: not judged, the expected type does not unify: {err}"; pure false
      if expectedA then found := found.push x
    -- Faithful only when this node and every node inside it elaborating to the same conversion (the
    -- notation a bracket holds) are the source's own syntax at their ranges.
    if found.isEmpty then continue
    let own := ownRange? index
    let source? := own ti.stx |>.filter fun r => (nodes.zip exprs).all fun ((_, t, _), x) =>
      x != e || !(t.stx.getRange?.any fun q => r.start ≤ q.start && q.stop ≤ r.stop) || (own t.stx).isSome
    for y in found.toList.eraseDups do
      match source? with
      | some r => unless sites.any (· == (r, y)) do sites := sites.push (r, y)
      | none =>
        IO.println s!"{path}:{ti.stx.getPos?.map (lineOf ·) |>.getD 0}: a redundant conversion in a macro or \
          notation expansion, with no source range of its own; not rewritten"
        unplaced := unplaced + 1
  let ambiguous := sites.filter fun (r, y) => sites.any fun (r', y') => r' == r && y' != y
  for (r, _) in ambiguous do
    IO.println s!"{path}:{lineOf r.start}: drops to two different arguments; not rewritten"
  -- Innermost first, so a site holding another is written around the inner rewrite.
  let mut written : Array Edit := #[]
  for (r, y) in (sites.filter (!ambiguous.contains ·)).qsort fun (r, _) (s, _) =>
      r.stop.byteIdx - r.start.byteIdx < s.stop.byteIdx - s.start.byteIdx do
    -- The argument as written: the widest node inside the site elaborating to it.
    let inside := (nodes.zip exprs).filterMap fun ((_, ti, _), x) => ti.stx.getRange?.filter fun q =>
      x == y && r.start ≤ q.start && q.stop ≤ r.stop && !(q.start == r.start && q.stop == r.stop)
    let some q := inside.foldl (fun b? q => match b? with
        | some b => if q.stop.byteIdx - q.start.byteIdx > b.stop.byteIdx - b.start.byteIdx then some q else b?
        | none => some q) none
      | IO.println s!"{path}:{lineOf r.start}: the argument has no source range inside the conversion; not rewritten"
        continue
    -- Brackets go when the parse keeps the bare argument as one node there; a bare argument gets them
    -- when it does not.
    let text := textWithEdits source q.start q.stop written
    let inner? := (Parser.runParserCategory env `term text).toOption.bind fun s =>
      if s.isOfKind ``Lean.Parser.Term.paren then s[1].getRange?.map fun i => String.Pos.Raw.extract text i.start i.stop
      else none
    let candidates := inner?.toArray ++ #[text, s!"({text})"]
    let above := (frontend.commands.findSome? (syntaxAt r.start)).map (fun (s, ps) => s :: ps) |>.getD []
      |>.filter fun s => s.getRange?.any fun p => p.start ≤ r.start && r.stop ≤ p.stop
    let edit (t : String) : Edit := { start := r.start, stop := r.stop, line := lineOf r.start, replacement := t }
    let some replacement := candidates.find? fun t => fitsIn env source written (edit t) above
      | IO.println s!"{path}:{lineOf r.start}: `{text}` does not parse in place of the conversion; not rewritten"
        continue
    written := written.push (edit replacement)
  let edits := written.filter fun e => !written.any fun o =>
    o.start ≤ e.start && e.stop ≤ o.stop && !(o.start == e.start && o.stop == e.stop)
  if edits.isEmpty then
    for m in frontend.commandState.messages.toList.filter (·.severity == .error) do
      IO.println s!"{path}:{m.pos.line}:{m.pos.column}: error, no redundant conversion: {((← m.toString).splitOn "\n").headD ""}"
    IO.println s!"{path}: no redundant conversion"
    return 3
  let (kept, remaining, _) ← errorGate importEnv path source (frontend.commands.filterMap (·.getRange?)) edits
  IO.println s!"{path}: uncoerce: {sites.size} site(s) in {edits.size} edit(s), {kept.size} kept, \
    {edits.size - kept.size} dropped by the error check, {unplaced} in macro expansions, {ambiguous.size} ambiguous"
  writeStage path source stagePath kept remaining

/-- The type each explicit parameter of `c` takes where its result is expected at `ty?`: the
    parameters are opened as metavariables and the result unified with `ty?`, so `Except.ok`'s
    argument at `Except ε QValue` is a `QValue`, as the elaborator would have it. -/
private def explicitArgTypes (c : Name) (ty? : Option Expr) (all := false) : MetaM (Array Expr) := do
  let (xs, bis, r) ← Meta.forallMetaTelescopeReducing (← Meta.inferType (← Meta.mkConstWithFreshMVarLevels c))
  if let some ty := ty? then discard <| Meta.isDefEq r ty
  (xs.zip bis).filterMapM fun (x, bi) => do
    if all || bi.isExplicit then return some (← instantiateMVars (← Meta.inferType x)) else return none

/-- Every application, identifier and `.c` written in pattern `p`, with the constant its head names
    (`none` where that cannot be told).  Read from the syntax, so it does not depend on the info tree
    it is a check on.  A `.c` resolves as the elaborator resolves it, in the namespace of the type
    expected there, `ty?`: a discriminant's, or a parameter's of the enclosing constructor or
    `@[match_pattern]` application, or a field's of the enclosing `⟨…⟩`.  Where the syntax cannot
    tell — no expected type is known here — `elaborated` answers the head the elaborator gave the
    node at that position, if it recorded one.  `@c` lists every parameter, so its arguments are
    typed by all of them. -/
private partial def patternHeads (elaborated : Syntax → Option Name) (ty? : Option Expr) (p : Syntax) :
    MetaM (Array (Syntax × Option Name)) := do
  let k := p.getKind
  let tyHead? : MetaM (Option Name) := match ty? with
    | some ty => return (← Meta.whnfR ty).getAppFn.constName?
    | none => return none
  let resolve (h : Syntax) : MetaM (Option Name) := do
    if h.isIdent then
      match (← resolveGlobalName h.getId).filter (·.2.isEmpty) with
      | [(n, _)] => return some n
      | _ => return none
    if h.isOfKind ``Lean.Parser.Term.dotIdent then
      let some t ← tyHead? | return none
      let n := t ++ h[1].getId
      return if (← getEnv).contains n then some n else none
    return none
  let headOf (h : Syntax) : MetaM (Option Name) := do
    let h := if h.isOfKind ``Lean.Parser.Term.explicit then h[1] else h
    return (← resolve h) <|> elaborated h
  let inner (tys : Array Expr) (args : Array Syntax) acc :=
    args.zipIdx.foldlM (init := acc) fun acc (a, i) => return acc ++ (← patternHeads elaborated tys[i]? a)
  if k == ``Lean.Parser.Term.paren || k == ``Lean.Parser.Term.typeAscription then
    return ← patternHeads elaborated ty? p[1]
  if k == ``Lean.Parser.Term.namedPattern then return ← patternHeads elaborated ty? p[p.getNumArgs - 1]
  if p.isIdent || k == ``Lean.Parser.Term.dotIdent then return #[(p, ← headOf p)]
  if k == ``Lean.Parser.Term.app then
    let c? ← headOf p[0]
    let all := p[0].isOfKind ``Lean.Parser.Term.explicit
    let tys ← match c? with | some c => explicitArgTypes c ty? all | none => pure #[]
    return ← inner tys (p[1].getArgs.filter fun a => !a.isOfKind ``Lean.Parser.Term.namedArgument &&
      !a.isOfKind ``Lean.Parser.Term.ellipsis) #[(p, c?)]
  if k == ``Lean.Parser.Term.anonymousCtor then
    let tys ← match ← tyHead? with
      | some t => match (← getEnv).find? t with
        | some (.inductInfo { ctors := [c], .. }) => explicitArgTypes c ty?
        | _ => pure #[]
      | none => pure #[]
    return ← inner tys p[1].getSepArgs #[]
  return #[]

/-- The explicit binders an application of `info` writes, name, domain and position among ALL the
    binders, which is where `@c …` writes it: a constructor's are its fields, past the inductive's
    parameters. -/
private def explicitBinders (info : ConstantInfo) : Array (Name × Expr × Nat) := Id.run do
  let params := match info with | .ctorInfo c => c.numParams | _ => 0
  let mut (ty, k, acc) := (info.type, 0, #[])
  while ty.isForall do
    if k ≥ params && ty.bindingInfo!.isExplicit then acc := acc.push (ty.bindingName!, ty.bindingDomain!, k)
    (ty, k) := (ty.bindingBody!, k + 1)
  return acc

/-- The child that reads the NEW parameter off the declaration's NEW signature: `path` is the file
    that declares it, already edited, elaborated up to that declaration.  Every other file is read
    against the built (old) declaration, so this is the one place the new binder exists.  Prints
    `{"name": n, "default": b}`, `b` when the binder is an `optParam` or `autoParam`. -/
private def insertArgBinder (path declName : String) (n : Nat) : IO UInt32 := do
  claimElaboration path
  let some moduleName ← okOr "" (← moduleNameOf? path) | return 2
  initSearchPath (← findSysroot) (← targetSearchPath)
  let decl := parseName declName
  let env ← match ← Elaborate.frontendOf path (← IO.FS.readFile path) (parseName moduleName)
      (stop? := some (·.contains decl)) with
    | .ok (_, _, frontend) => pure frontend.commandState.env
    | .error e =>
        for msg in e.messages.toList do IO.eprintln (← msg.toString)
        IO.eprintln s!"{path}: imports failed to elaborate"
        return 1
  let some info := env.find? decl
    | IO.eprintln s!"{path}: does not declare `{declName}`, though the index places it here"; return 1
  let binders := explicitBinders info
  let some (name, domain, full) := binders[n]?
    | IO.eprintln s!"{path}: `{declName}` has {binders.size} explicit parameter(s), so there is no \
        argument {n + 1}: add the new parameter to the declaration before running insert-arg"
      return 1
  IO.println (Json.mkObj [("name", toJson name), ("default", domain.isOptParam || domain.isAutoParam),
    ("ctor", info.isCtor), ("full", full)]).compress
  return 0

/-- How a use of a constructor is spelled, which decides its edit. -/
private inductive CtorUse | anon | app | inst | update
  deriving BEq

open Meta in
/-- `insert-arg` on one file, staged: insert `term` before explicit argument `n` (0-based) of every
    elaborated application of `declName` — `f a b`, `.mk a b`, and for a constructor the anonymous
    `⟨a, b⟩`, which `.ilean` does not record as a use.  The uses come from the info trees: a term
    whose elaborated head is `declName`, or an anonymous constructor whose expected type is its
    inductive (so a file that already declares the new field, where `⟨a, b⟩` fails to elaborate,
    still names its sites).  A use inside a `match` pattern gets `_`.  Named-field instances
    `{ f := … }` are reported, not edited: the insertion is positional and they name their fields,
    so the new field needs a default there or a hand edit; a `{ c with … }` copies it.

    `defaulted?` names the new parameter when the declaration's NEW signature gives it a default
    (`insertArgBinder`).  Then a term that writes no argument from `n` on takes the default and is
    left alone, unapplied uses included; a pattern still needs `_`, because there the default is a
    pattern too (`.f x _` with `(a := none)` matches only `none`), and one that stops short of `n`
    gets `(a := _)`, which leaves the defaults of the parameters it skips as they were. -/
private partial def insertArgStage (path stagePath declName : String) (n full : Nat) (term : String)
    (defaulted? : Option Name) (done? : Option (Array (Nat × Nat))) : IO UInt32 := do
  claimElaboration path
  let some moduleName ← okOr "" (← moduleNameOf? path) | return 2
  -- A later pass over the declaring file reads the staged text; `done` is what earlier passes wrote.
  let done := done?.getD #[]
  let source ← IO.FS.readFile (if done?.isSome then stagePath else path)
  initSearchPath (← findSysroot) (← targetSearchPath)
  let (inputCtx, _, frontend) ← match ← Elaborate.frontendOf path source (parseName moduleName) with
    | .ok result => pure result
    | .error e =>
        for msg in e.messages.toList do IO.eprintln (← msg.toString)
        IO.eprintln s!"{path}: imports failed to elaborate"
        return 1
  let env := frontend.commandState.env
  let fileMap := inputCtx.fileMap
  let decl := parseName declName
  let some info := env.find? decl
    | IO.println s!"{path}: `{declName}` is not in scope"; return 3
  -- A command that errs records a partial info tree, and its sites are then missed with no sign: a
  -- `.lake` built from other sources fails a match and drops every pattern after the failure.  The
  -- declaring file alone is read through, since there the edited declaration itself is the error.
  if (env.getModuleIdxFor? decl).isSome then
    let errors := frontend.commandState.messages.toList.filter (·.severity == .error)
    unless errors.isEmpty do
      for m in errors do
        IO.eprintln s!"refusing: {path}:{m.pos.line}: does not elaborate against the built imports: \
          {(← m.data.toString).trimAscii}"
      IO.eprintln s!"refusing: {path}: its sites cannot all be found; build its imports from these \
        sources first (with the edited declaration stashed)"
      return 1
  let induct? := match info with | .ctorInfo c => some c.induct | _ => none
  -- Explicit fields of a constructor are what `⟨…⟩` lists; flattening hands the surplus to the last.
  let explicit := (explicitBinders info).size
  let infos := termInfos frontend.commandState.infoState.trees.toArray
  let patterns := patternRanges infos
  let inPattern (r : Syntax.Range) := patterns.any fun p => p.start ≤ r.start && r.stop ≤ p.stop
  let written : Array (Syntax × Syntax.Range) := Id.run do
    let mut acc := #[]
    for c in frontend.commands do
      for s in c.topDown do
        if s.isOfKind ``Lean.Parser.Term.anonymousCtor then
          if let some r := s.getRange? (canonicalOnly := true) then acc := acc.push (s, r)
    return acc
  -- An application whose ELABORATED head is another constant — a `@[match_pattern]` definition in a
  -- pattern is unfolded first — leaves only its head's info naming `declName`; this finds the rest.
  let writtenApps : Array (Syntax × Syntax.Range) := Id.run do
    let mut acc := #[]
    for c in frontend.commands do
      for s in c.topDown do
        if s.isOfKind ``Lean.Parser.Term.app then
          if let some r := s.getRange? (canonicalOnly := true) then acc := acc.push (s, r)
    return acc
  let headIs (ci : Elab.ContextInfo) (ti : Elab.TermInfo) : IO (Option Name × Bool) := ci.runMetaM ti.lctx do
    let head := (← instantiateMVars ti.expr).consumeMData.getAppFn.constName?
    let expected ← match ti.expectedType? with
      | some ty => pure (← whnfR (← instantiateMVars ty)).getAppFn.constName?
      | none => pure none
    return (head, induct?.isSome && expected == induct?)
  -- The info tree may hold a REWRITTEN copy of a pattern at its written head — `_` as `.(_)`, `#[k]`
  -- as `List.toArray`, `..` as holes — whose arguments are not the text: the site is the written
  -- application with that head, at that position.
  let headId (h : Syntax) :=
    if h.isOfKind ``Lean.Parser.Term.explicit || h.isOfKind ``Lean.Parser.Term.dotIdent then h[1].getId else h.getId
  let writtenApp? (stx : Syntax) := writtenApps.find? fun (w, _) =>
    w[0].getPos? == stx[0].getPos? && w[0].getKind == stx[0].getKind && headId w[0] == headId stx[0]
  -- `cases … with | c x y` names a constructor and binds its fields; there is no argument list.
  let altNames : Array Syntax.Range := Id.run do
    let mut acc := #[]
    for c in frontend.commands do
      for s in c.topDown do
        if s.isOfKind ``Lean.Parser.Tactic.inductionAltLHS then
          for i in s[1].topDown do
            if i.isIdent then if let some r := i.getRange? (canonicalOnly := true) then acc := acc.push r
    return acc
  let mut uses : Array (CtorUse × Syntax × Syntax.Range) := #[]
  let mut fnRanges : Array Syntax.Range := #[]
  let mut refusals : Array String := #[]
  let mut foreignAnon : Array Syntax.Range := #[]
  let mut bare : Array Syntax.Range := #[]
  -- The constant the elaborator gave each name it read, by position: what types a `.c` the syntax
  -- alone cannot, because the type expected there is known only to the elaborator.
  let mut elaborated : Array (String.Pos.Raw × Name) := #[]
  let lineOf (pos : String.Pos.Raw) := (fileMap.toPosition pos).line
  -- Where the elaborator BOUND a name — a pattern variable spelled like the constructor — it is none.
  let mut boundAt : Array String.Pos.Raw := #[]
  for (ci, ti) in infos do
    -- The name a declaration binds is no use of it.
    if ti.isBinder then
      if let some p := ti.stx.getPos? (canonicalOnly := true) then boundAt := boundAt.push p
      continue
    let stx := ti.stx
    let (head?, expectsInduct) ← headIs ci ti
    let isHead := head? == some decl
    let canonical? := stx.getRange? (canonicalOnly := true)
    if stx.isIdent || stx.isOfKind ``Lean.Parser.Term.dotIdent then
      if let (some h, some p) := (head?, canonical?) then elaborated := elaborated.push (p.start, h)
    if stx.isOfKind ``Lean.Parser.Term.anonymousCtor && !isHead && !expectsInduct then
      if let some r := canonical? then foreignAnon := foreignAnon.push r
    unless isHead || (expectsInduct && stx.isOfKind ``Lean.Parser.Term.anonymousCtor) do continue
    if stx.isOfKind ``Lean.Parser.Term.app then
      if let some (w, wr) := writtenApp? stx then
        uses := uses.push (.app, w, wr)
        if let some f := w[0].getRange? then fnRanges := fnRanges.push f
        continue
    let some r := canonical? | do
      -- Generated text is no site, except where it stands for a `⟨…⟩` the author wrote: a pattern's
      -- `⟨…⟩` reaches the elaborator rewritten as a synthetic `C.mk …` positioned at its bracket, and
      -- so does the inner `⟨…⟩` Lean builds when it flattens ANOTHER structure's `⟨a, b, c⟩`.
      let some pos := stx.getPos? | continue
      let some (orig, o) := written.find? (·.2.start == pos) | continue
      if foreignAnon.contains o then
        refusals := refusals.push s!"{path}:{lineOf pos}: `⟨…⟩` of another structure flattens \
          into a `{declName}`; write the inner `⟨…⟩` out by hand first"
      else uses := uses.push (.anon, orig, o)
      continue
    if stx.isOfKind ``Lean.Parser.Term.anonymousCtor then uses := uses.push (.anon, stx, r)
    else if stx.isOfKind ``Lean.Parser.Term.app then
      uses := uses.push (.app, stx, r)
      if let some f := stx[0].getRange? then fnRanges := fnRanges.push f
    else if stx.isOfKind ``Lean.Parser.Term.structInst then
      uses := uses.push (if stx[1].getNumArgs > 0 then .update else .inst, stx, r)
    else if stx.isIdent || stx.isOfKind ``Lean.Parser.Term.dotIdent ||
        stx.isOfKind ``Lean.Parser.Term.explicit then
      bare := bare.push r
  -- `⟨…⟩` elaborates as `C.mk a b` with a CANONICAL head spanning the brackets (for hover), so that
  -- application and its head are the anonymous constructor again, not a second use.
  -- One site per range: a pattern is elaborated more than once.
  uses := uses.foldl (init := #[]) fun acc u => if acc.any (·.2.2 == u.2.2) then acc else acc.push u
  let anonRanges := uses.filterMap fun (k, _, r) => if k == .anon then some r else none
  uses := uses.filter fun (k, stx, _) => k != .app || !(stx[0].getRange?.any anonRanges.contains)
  -- The head of an application is recorded too; only one that heads no application is unapplied.
  let mut counts : Array (String × Nat) := #[]
  let bump (counts : Array (String × Nat)) (key : String) :=
    match counts.findIdx? (·.1 == key) with
    | some i => counts.modify i fun (k, c) => (k, c + 1)
    | none => counts.push (key, 1)
  -- A head is the name, or `@` and the name, so the name's range ends where the head's does.
  let mut unapplied : Array Syntax.Range := #[]
  for r in bare do
    let heads (f : Syntax.Range) := f.start ≤ r.start && r.stop == f.stop
    if fnRanges.any heads || anonRanges.contains r then continue
    if altNames.contains r then counts := bump counts "cases-alternative"; continue
    if let some (app, appRange) := writtenApps.find? (·.1[0].getRange?.any heads) then
      unless uses.any (·.2.2 == appRange) do uses := uses.push (.app, app, appRange)
    else if defaulted?.isSome && !inPattern r then counts := bump counts "unapplied-term-default"
    else if inPattern r then refusals := refusals.push s!"{path}:{lineOf r.start}: `{declName}` is used \
      unapplied in a pattern; there is no argument list to insert into"
    else unapplied := unapplied.push r
  -- The check on the info tree, from the syntax: every pattern is resolved by itself, typed from its
  -- match's discriminants down, and each that is the declaration must already be a site.  A node
  -- whose head could spell it (its last component is the declaration's) and does not resolve is
  -- refused, never taken for a term.
  let lastOf (n : Name) := n.componentsRev.head?
  let elaboratedAt (h : Syntax) : Option Name :=
    h.getPos? (canonicalOnly := true) >>= fun p => (elaborated.find? (·.1 == p)).map (·.2)
  let mut patternSites : Array Syntax.Range := #[]
  for (ci, ti) in infos do
    unless ti.stx.isOfKind ``Lean.Parser.Term.match do continue
    let heads ← ci.runMetaM ti.lctx do
      let discrs := match ← Meta.matchMatcherApp? (← instantiateMVars ti.expr).consumeMData with
        | some m => m.discrs | none => #[]
      let tys ← discrs.mapM fun d => do instantiateMVars (← Meta.inferType d)
      let mut acc := #[]
      for alts in ti.stx.getArgs do
        unless alts.isOfKind ``Lean.Parser.Term.matchAlts do continue
        for alt in alts[0].getArgs do
          for pats in alt[1].getSepArgs do
            for (pat, j) in pats.getSepArgs.zipIdx do
              acc := acc ++ (← patternHeads elaboratedAt tys[j]? pat)
      return acc
    for (stx, c?) in heads do
      let some r := stx.getRange? (canonicalOnly := true) | continue
      let app := stx.isOfKind ``Lean.Parser.Term.app
      let spelled := if app then stx[0] else stx
      let id := headId spelled
      if c? == some decl then
        if app then
          patternSites := patternSites.push r
          unless uses.any (·.2.2 == r) do
            refusals := refusals.push s!"{path}:{lineOf r.start}: the info tree records no \
              elaboration of this pattern of `{declName}`; edit it by hand"
        else unless anonRanges.contains r || fnRanges.contains r do
          refusals := refusals.push s!"{path}:{lineOf r.start}: `{declName}` is used unapplied in \
            a pattern; there is no argument list to insert into"
      else if c?.isNone && lastOf id == lastOf decl &&
          !(spelled.getPos? (canonicalOnly := true)).any boundAt.contains then
        refusals := refusals.push s!"{path}:{lineOf r.start}: pattern `{spelled}` may be \
          `{declName}` and its type is not known here; edit it by hand"
  uses := uses.foldl (init := #[]) fun acc u => if acc.any (·.2.2 == u.2.2) then acc else acc.push u
  let parsed := Parser.runParserCategory env `term term
  let atomic := match parsed with
    | .ok t => t.isIdent || t.isAtom || [``Lean.Parser.Term.paren, ``Lean.Parser.Term.anonymousCtor,
        ``Lean.Parser.Term.hole, ``Lean.Parser.Term.dotIdent, ``Lean.Parser.Term.typeAscription,
        Lean.numLitKind, Lean.strLitKind, Lean.scientificLitKind, Lean.charLitKind].any t.isOfKind
    | .error _ => false
  if let .error message := parsed then IO.eprintln s!"`{term}` does not parse as a term: {message}"; return 2
  let mut edits : Array Edit := #[]
  let spelledTerm := if atomic then term else s!"({term})"
  -- A term that stops short of the new position is eta-expanded up to it: `f a` becomes
  -- `(fun x2 => f a x2 t)`, which is `f a` with `t` given.  The binders avoid every name the term reads.
  let etaBinders (stx : Syntax) (k : Nat) : String := Id.run do
    let mut taken : Array Name := #[]
    for s in stx.topDown do if s.isIdent then taken := taken.push s.getId
    let mut xs : Array String := #[]
    let mut i := 1
    while xs.size < k do
      unless taken.contains (Name.mkSimple s!"x{i}") do xs := xs.push s!"x{i}"
      i := i + 1
    return " ".intercalate xs.toList
  let handled (r : Syntax.Range) := done.any fun (a, b) =>
    (r.start.byteIdx ≤ a && b ≤ r.stop.byteIdx) || (a ≤ r.start.byteIdx && r.stop.byteIdx ≤ b)
  for r in unapplied do
    if handled r then continue
    let xs := etaBinders .missing n
    let replacement := if n == 0 then s!"({declName} {spelledTerm})"
      else s!"(fun {xs} => {declName} {xs} {spelledTerm})"
    edits := edits.push { start := r.start, stop := r.stop, line := lineOf r.start, replacement }
    counts := bump counts "unapplied-term-eta"
  let explicitNames := (explicitBinders info).map (·.1)
  -- An `@c …` or `c ..` pattern that already covers the new position needs no edit.
  let mut covered : Array Syntax.Range := #[]
  for (kind, stx, r) in uses do
    if handled r then continue
    let line := lineOf r.start
    let pattern := inPattern r || patternSites.contains r
    let text := if pattern then "_" else term
    match kind with
    | .inst | .update =>
        let what := if kind == .update then "`{ … with … }` copies the field" else
          "named-field instance: give the new field a default or name it here"
        IO.println s!"{path}:{line}: report: {what}"
        counts := bump counts (if kind == .update then "with-update" else "instance")
    | .anon | .app =>
        let anon := kind == .anon
        let head := stx[0]
        let explicitHead := !anon && head.isOfKind ``Lean.Parser.Term.explicit
        let written := if anon then stx[1].getSepArgs else stx[1].getArgs
        let ellipsis := !anon && written.any (·.isOfKind ``Lean.Parser.Term.ellipsis)
        let args := written.filter fun a => !a.isOfKind ``Lean.Parser.Term.namedArgument &&
          !a.isOfKind ``Lean.Parser.Term.ellipsis
        -- `(x := …)` naming a parameter the positions skip leaves the positions as they are.
        let namedExplicit := written.any fun a => a.isOfKind ``Lean.Parser.Term.namedArgument &&
          (explicitHead || explicitNames.contains a[1].getId)
        if !anon && (namedExplicit || !(head.isIdent || head.isOfKind ``Lean.Parser.Term.dotIdent ||
            explicitHead && head[1].isIdent)) then
          refusals := refusals.push s!"{path}:{line}: application of `{declName}` naming an explicit \
            argument, or with a head that is not its name; edit it by hand"
          continue
        -- `@c` writes every parameter, so the new one goes at its position among all of them.
        let idx := if explicitHead then full else n
        let ranges := args.filterMap (·.getRange?)
        if anon && args.size > explicit && n + 1 ≥ explicit then
          refusals := refusals.push s!"{path}:{line}: `⟨…⟩` flattens {args.size - explicit + 1} \
            components into the last field; nest them as `⟨…⟩` by hand first"
          continue
        if ellipsis && ranges.size < idx then
          if pattern then
            covered := covered.push r
            counts := bump counts "ellipsis-pattern"
          else refusals := refusals.push s!"{path}:{line}: `..` stands for argument {idx + 1} of \
            `{declName}`, which it cannot elaborate; write the arguments before it out by hand"
          continue
        if !anon && !pattern && defaulted?.isSome && ranges.size ≤ idx then
          counts := bump counts "app-term-default"
          continue
        let spelled := if anon || atomic || pattern then text else s!"({text})"
        let named? := match defaulted? with
          | some name => if !anon && !explicitHead && pattern && idx > ranges.size && ranges.size > 0 &&
              !name.hasMacroScopes then some s!" ({name} := _)" else none
          | none => none
        let afterHead := head.getRange?.map (·.stop)
        let edit? : Option Edit := if let some named := named? then
            some { start := ranges.back!.stop, stop := ranges.back!.stop, line, replacement := named }
          else if h : idx < ranges.size then
            some { start := ranges[idx].start, stop := ranges[idx].start, line,
                   replacement := spelled ++ (if anon then ", " else " ") }
          else if idx == ranges.size && (ranges.size > 0 || !anon) then
            let p := if ranges.size > 0 then ranges.back!.stop else afterHead.getD r.stop
            some { start := p, stop := p, line, replacement := (if anon then ", " else " ") ++ spelled }
          else none
        let some edit := edit? | do
          if anon || pattern then
            refusals := refusals.push s!"{path}:{line}: `{declName}` applied to {ranges.size} \
              argument(s); inserting before argument {idx + 1} needs the {idx} before it"
            continue
          let xs := etaBinders stx (idx - ranges.size)
          let (stop, name) := if head.isOfKind ``Lean.Parser.Term.dotIdent then
            (afterHead.getD r.start, s!"{declName}") else (r.start, "")
          edits := edits.push { start := r.start, stop, line, replacement := s!"(fun {xs} => {name}" }
          edits := edits.push { start := r.stop, stop := r.stop, line, replacement := s!" {xs} {spelledTerm})" }
          counts := bump counts "app-term-eta"
          continue
        edits := edits.push edit
        counts := bump counts s!"{if anon then "anon" else "app"}-{if pattern then "pattern" else "term"}\
          {if named?.isSome then "-named" else ""}"
  unless refusals.isEmpty do
    for r in refusals do IO.eprintln s!"refusing: {r}"
    return 1
  let (kept, overlapping) := independentEdits edits
  if overlapping > 0 then
    IO.eprintln s!"refusing: {path}: {overlapping} edit(s) overlap another; edit those by hand first"
    return 1
  -- The check this command exists to pass: every pattern of the declaration, as the syntax resolves
  -- it, ends up spelling the new position — an edit lands in it, or it already names more than `n`.
  let unspelled := patternSites.filter fun r =>
    let stx? := uses.find? (·.2.2 == r) |>.map (·.2.1)
    let given := stx?.map fun s => (s[1].getArgs.filter fun a => !a.isOfKind ``Lean.Parser.Term.namedArgument &&
      !a.isOfKind ``Lean.Parser.Term.ellipsis).size
    let idx := if stx?.any (·[0].isOfKind ``Lean.Parser.Term.explicit) then full else n
    !covered.contains r && !(kept.any fun e => r.start ≤ e.start && e.start ≤ r.stop) && !(given.any (· > idx))
  unless unspelled.isEmpty do
    for r in unspelled do
      IO.eprintln s!"refusing: {path}:{lineOf r.start}: a pattern of `{declName}` would not spell \
        argument {n + 1}, so it would match only the default"
    return 1
  for edit in kept.qsort (·.start.byteIdx < ·.start.byteIdx) do
    IO.println s!"{path}:{edit.line}: insert {repr edit.replacement}"
  if !counts.isEmpty then
    IO.println s!"{path}: {String.intercalate ", " (counts.toList.map fun (k, c) => s!"{k} {c}")}"
  if kept.isEmpty then return if done?.isSome then 0 else 3
  IO.FS.writeFile stagePath (applyEdits source kept)
  -- In the declaring file a pattern written for the old arity fails, and the elaborator never reaches
  -- its right-hand side: elaborate the edited text again until a pass finds no new site.
  if (env.getModuleIdxFor? decl).isSome then return 0
  let shift (p : Nat) : Nat := (kept.foldl (init := (p : Int)) fun q e => if e.start.byteIdx < p then
    q + (e.replacement.utf8ByteSize : Int) + (e.start.byteIdx : Int) - (e.stop.byteIdx : Int) else q).toNat
  let spans := done.map (fun (a, b) => (shift a, shift b)) ++
    kept.map fun e => let s := shift e.start.byteIdx; (s, s + e.replacement.utf8ByteSize)
  let out ← spawnSelf (#["insert-arg-stage", path, stagePath, declName, toString (n + 1), term,
    "--full", toString full, "--done", ",".intercalate (spans.toList.map fun (a, b) => s!"{a}-{b}")] ++
    (defaulted?.map (#["--defaulted", toString ·])).getD #[])
  IO.print out.stdout
  IO.eprint out.stderr
  return out.exitCode

private def notateGlob (pattern declName form : String) (apply : Bool) : IO UInt32 := do
  if let .error message := parseForm form then IO.eprintln s!"form `{form}`: {message}"; return 2
  stagedGlob pattern s!"wrote `{declName}` as `{form}`"
    (fun path stage => spawnSelf #["notate-stage", path, declName, form, stage]) apply
    (selection? := some (← useSelection (← refreshedIndex?) pattern #[declName]))

/-- Every `.lean` file in the repository — what a command works on when the caller did not narrow
    with `--in`.  Renaming is repository-wide by nature, and `useSelection` is what makes the
    default affordable: a file the index records no reference to the declaration in is never opened. -/
private def wholeRepository : String := "**.lean"

private partial def firstIdentSyntax? (stx : Syntax) : Option Syntax :=
  if stx.isIdent then some stx else stx.getArgs.findSome? firstIdentSyntax?

/-- `source` with every import of an old module of `renames` naming the new one, and how many imports
    changed.  Lean's header parser finds the imports, so every modifier (`public`, `meta`, `all`) and
    layout it accepts is covered, and only the module name's own source range is replaced. -/
private def renameImports (path source : String) (renames : Array (Name × Name)) : IO (String × Nat) := do
  let (header, _, _) ← Parser.parseHeader (Parser.mkInputContext source path)
  let mut out := ""
  let mut last : String.Pos.Raw := 0
  let mut count := 0
  for imp in importNodes header.raw do
    let some ident := firstIdentSyntax? imp | continue
    let some (_, new) := renames.find? (·.1 == ident.getId) | continue
    let (some s, some e) := (ident.getPos?, ident.getTailPos?) | continue
    out := out ++ String.Pos.Raw.extract source last s ++ new.toString
    last := e
    count := count + 1
  return (out ++ String.Pos.Raw.extract source last ⟨source.utf8ByteSize⟩, count)

/-- The ancestors of `path` that do not exist, outermost first: what creating its directory adds. -/
private partial def missingDirs (path : System.FilePath) : IO (Array System.FilePath) := do
  let some dir := path.parent | return #[]
  if dir.toString.isEmpty || (← dir.pathExists) then return #[]
  return (← missingDirs dir).push dir

/-- Rename a GROUP of modules as one transaction: rewrite every import of each, move each file
    (creating the directories its new path needs), and judge the whole group by ONE capped repository
    build.  One build, not one per pair: moving modules that import each other passes through states
    where some are moved and some not, and those states need not build (an import cycle), so a
    per-pair check rejected a group whose end state builds.  On failure everything is restored —
    files, imports and the directories this run created — unless `--keep`. -/
private def renameModules (renames : Array (String × String)) (apply : Bool) : IO UInt32 := do
  let mut moves : Array (String × String) := #[]
  for (oldModule, newModule) in renames do
    let some oldPath ← okOr "" (modulePath oldModule) | return 2
    let some newPath ← okOr "" (modulePath newModule) | return 2
    if oldPath == newPath then
      IO.eprintln s!"{oldModule}: old and new module names resolve to the same path"
      return 2
    unless ← System.FilePath.pathExists oldPath do
      IO.eprintln s!"module source does not exist: {oldPath}"
      return 1
    if ← System.FilePath.pathExists newPath then
      IO.eprintln s!"refusing to overwrite existing module source: {newPath}"
      return 1
    if moves.any (·.2 == newPath) then
      IO.eprintln s!"two modules of the group would move to {newPath}"
      return 2
    moves := moves.push (oldPath, newPath)
  let names := renames.map fun (o, n) => (o.toName, n.toName)
  let mut changes : Array (String × String × String × Nat) := #[]
  for rawPath in ← leanFilesUnder "." do
    let path := if rawPath.startsWith "./" then (rawPath.drop 2).toString else rawPath
    let source ← IO.FS.readFile path
    let (updated, count) ← renameImports path source names
    if count > 0 then changes := changes.push (path, source, updated, count)
  for (oldPath, newPath) in moves do IO.println s!"rename {oldPath} -> {newPath}"
  for (path, _, _, count) in changes do IO.println s!"{path}: rewrite {count} import(s)"
  unless apply do
    IO.println "preview only; pass --apply to write"
    return 0
  let mut created : Array System.FilePath := #[]
  -- Artefacts at a path whose source has moved away are debris: a source-less module's split parts
  -- make every later command refuse to run.  The old paths after a move, the new ones after a restore.
  let dropArtefactsOf (paths : Array String) : IO Unit := do
    for path in paths do
      for artefact in ← buildArtefacts path do
        if ← System.FilePath.pathExists artefact then IO.FS.removeFile artefact
  -- Moves are undone before the importers are rewritten back: a moved module can be an importer.
  let restore (created : Array System.FilePath) : IO Unit := do
    for (oldPath, newPath) in moves.reverse do
      if ← System.FilePath.pathExists newPath then IO.FS.rename newPath oldPath
    for (path, source, _, _) in changes do IO.FS.writeFile path source
    dropArtefactsOf (moves.map (·.2))
    for dir in created.reverse do
      try IO.FS.removeDir dir catch e => IO.eprintln s!"{dir}: created by this rename, not removed: {e}"
  try
    for (path, _, updated, _) in changes do IO.FS.writeFile path updated
    for (oldPath, newPath) in moves do
      let missing ← missingDirs newPath
      for dir in missing do IO.FS.createDir dir
      created := created ++ missing
      IO.FS.rename oldPath newPath
  catch error =>
    restore created
    IO.eprintln s!"module rename failed and was restored: {error}"
    return 1
  let build ← repositoryBuild
  unless build.stdout.isEmpty do IO.eprint build.stdout
  unless build.stderr.isEmpty do IO.eprint build.stderr
  let what := s!"renaming {renames.size} module(s)"
  if build.exitCode == 0 then
    dropArtefactsOf (moves.map (·.1))
    IO.println s!"{what}: whole-repository build passed"
    return 0
  if ← keepFailedEdit.get then
    dropArtefactsOf (moves.map (·.1))
    IO.eprintln s!"whole-repository build failed after {what}; the edit is KEPT (--keep)"
    return build.exitCode
  restore created
  -- The failed build wrote artefacts for the edited importers; rebuilding puts them back in step
  -- with the restored sources, which the index's freshness check would otherwise flag.
  discard repositoryBuild
  IO.eprintln s!"whole-repository build failed after {what}; restored"
  return build.exitCode
/-- `rename`, over whatever the caller named.  The kind decides the machinery — a declaration is a
    batch over the files that mention it, a module is a file rename plus every import of it, a
    notation token is a syntax-atom rewrite — and the caller states none of it.

    A batch must be of ONE kind.  Renames are batched because scanning is the whole cost of a
    repository-wide pass, and only same-kind renames share a scan; a mixed batch would run two
    machineries and could only report the outcome of one. -/
private def renameAll (selector? : Option String) (renames : Array Rename)
    (apply usesOnly noIndex : Bool) (inPattern? : Option Bool := none) : IO UInt32 := do
  if noIndex then elaborateSites.set true
  let dbPath? ← if noIndex then pure none else refreshedIndex?
  let mut kinds := #[]
  for r in renames do
    match ← kindOfName dbPath? r.declName with
    | .error message => IO.eprintln message; return 2
    | .ok kind => kinds := kinds.push kind
  -- `parseRenames` refuses an empty batch, so the `none` here is unreachable; it is spelled out
  -- rather than asserted away, an `Inhabited NameKind` being a worse price than one line.
  let some first := kinds[0]?
    | IO.eprintln "expected at least one <old> <replacement> pair"; return 2
  let word := kindWord first
  unless kinds.all (kindWord · == word) do
    IO.eprintln <| "a batch renames one kind of thing at a time, and this one names several:\n" ++
      String.intercalate "\n" ((kinds.zip renames).toList.map fun (kind, r) =>
        s!"  {r.declName}: {kindWord kind}")
    return 2
  IO.println s!"rename {word}: {renameList renames}"
  -- Flushed here: the drivers below report through child processes whose unbuffered stderr would
  -- otherwise reach the terminal before the line that says what kind this run decided on.
  (← IO.getStdout).flush
  match first with
  | .decl _ =>
      let pattern := selector?.getD wholeRepository
      -- `--uses-only` leaves the binding site alone, so each file still elaborates on its own and
      -- the cheap per-file path applies; where the imports' builds lack the target (moved in a source
      -- not built since), the build of the changed modules is the check (`renameReferences`).  A real rename moves the binding site too, which no
      -- ordering of per-file edits keeps valid, so it stages every file and builds once.
      if usesOnly then renameGlob dbPath? pattern renames apply inPattern?
      else renameDeclGlob dbPath? pattern renames apply
  | .token _ =>
      let mut status : UInt32 := 0
      for r in renames do
        let code ← renameTokenGlob (selector?.getD wholeRepository) r.declName r.replacement apply
        if code != 0 then status := code
      return status
  -- A file rename IS a module rename: the module name and the path are two spellings of one thing,
  -- so both sides are put in the spelling `renameModules` works in, and the batch is one group.
  | .file _ | .module _ =>
      let asModule (name : String) : IO (Except String String) :=
        if name.endsWith ".lean" then moduleNameOf? name else pure (.ok name)
      let mut pairs := #[]
      for r in renames do
        match ← asModule r.declName, ← asModule r.replacement with
        | .ok oldModule, .ok newModule => pairs := pairs.push (oldModule, newModule)
        | .error message, _ | _, .error message => IO.eprintln message; return 2
      renameModules pairs apply

private def refactorSuggestedWarnings (selector : WarningSelector) (apply : Bool)
    (tryRemoval := false) (includeVariables := true) : IO UInt32 := do
  claimElaboration selector.path
  let some moduleName ← okOr "" (← moduleNameOf? selector.path) | return 2
  let source ← IO.FS.readFile selector.path
  initSearchPath (← findSysroot) (← targetSearchPath)
  let (inputCtx, env, frontend) ←
    match ← Elaborate.frontendOf selector.path source (parseName moduleName) with
    | .ok result => pure result
    | .error e =>
        for msg in e.messages.toList do IO.eprintln (← msg.toString)
        return 1
  unless !frontend.commandState.messages.hasErrors do
    for msg in frontend.commandState.messages.toList do IO.eprintln (← msg.toString)
    return 1
  let ileanPath := ileanPath moduleName
  -- Reference data is consulted only when we actually delete a binder (the removal path); the default
  -- underscore fix needs none.  Load it best-effort so a missing `.ilean` never aborts a glob run.
  let ilean? ← if includeVariables && tryRemoval then do
      try pure (some (← Ilean.load ileanPath)) catch _ => pure none
    else pure none
  let commands := frontend.commands
  let mut edits := #[]
  let mut simpLines : Array Nat := #[]
  let mut selectedWarning := selector.line?.isNone
  for msg in frontend.commandState.messages.toList do
    let rendered := toString (← msg.data.format)
    if msg.severity == .warning && rendered.contains "unused" then
      let matchesPosition := match selector.line?, selector.column? with
        | some line, some column => msg.pos.line == line && msg.pos.column == column
        | some line, none => msg.pos.line == line
        | none, _ => true
      if matchesPosition then
        selectedWarning := true
        let hintEdits ← messageHintEdits msg.data inputCtx.fileMap
        if !hintEdits.isEmpty then
          edits := edits ++ hintEdits
        else match (if includeVariables then unusedBinderName? rendered else none) with
          | some binderName =>
            match unusedVariableEdits source inputCtx.fileMap commands ilean? moduleName binderName msg.pos tryRemoval with
            | .ok binderEdits => edits := edits ++ binderEdits
            | .error error => IO.eprintln s!"{selector.path}:{msg.pos.line}:{msg.pos.column}: {error}"
          | none =>
            -- e.g. "This simp argument is unused": the fix is a Lean code action stored in the info
            -- tree, gathered from `tryThisEdits` below for exactly the lines we flagged here.
            simpLines := simpLines.push msg.pos.line
  unless selectedWarning do
    IO.eprintln s!"no unused warning at {selector.path}:{selector.line?.getD 0}:{selector.column?.getD 0}"
    return 1
  let availableEdits := tryThisEdits frontend inputCtx.fileMap
  edits := edits ++ availableEdits.filter fun edit => simpLines.contains edit.line
  let (selectedEdits, deferred) := independentEdits edits
  for edit in selectedEdits do
    let old := String.Pos.Raw.extract source edit.start edit.stop
    IO.println s!"{selector.path}:{edit.line}: replace {repr old} with {repr edit.replacement}"
  if selectedEdits.isEmpty then
    IO.println (s!"{selector.path}: selected warning(s) have no matching Lean code-action edit " ++
      s!"({availableEdits.size} code action(s) found)")
  else
    if deferred > 0 then
      IO.println s!"deferred {deferred} overlapping edit(s) until the next elaboration pass"
    if apply then
      let verified ← verifiedEdits env selector.path source selectedEdits
      if verified.isEmpty then
        IO.eprintln (s!"{selector.path}: every candidate edit introduces an elaboration error " ++
          "(linter false positive or a name-referenced parameter); leaving the file unchanged")
      else
        IO.FS.writeFile selector.path (applyEdits source verified)
        let skipped := selectedEdits.size - verified.size
        if skipped == 0 then
          IO.println s!"applied {verified.size} edit(s) to {selector.path}"
        else
          IO.println (s!"applied {verified.size} of {selectedEdits.size} edit(s) to {selector.path}; " ++
            s!"skipped {skipped} that would not elaborate")
  pure 0

private partial def refactorSuggestedWarningsUntilStable
    (selector : WarningSelector) (fuel : Nat := 100) : IO UInt32 := do
  if fuel == 0 then
    IO.eprintln s!"refusing: warning refactoring did not stabilize for {selector.path}"
    return 1
  let before ← IO.FS.readFile selector.path
  let status ← refactorSuggestedWarnings selector true
  if status != 0 then return status
  let after ← IO.FS.readFile selector.path
  if before == after then return 0
  refactorSuggestedWarningsUntilStable selector (fuel - 1)

private def transactionalWarningRefactor (selector : WarningSelector) : IO UInt32 := do
  let original ← IO.FS.readFile selector.path
  let status ← refactorSuggestedWarnings selector true (tryRemoval := true)
  if status != 0 then return status
  let candidate ← IO.FS.readFile selector.path
  if candidate == original then return 0
  IO.println "verifying complete repository after removing the binder..."
  let removalBuild ← repositoryBuild
  if removalBuild.exitCode == 0 then
    IO.println "whole-repository build passed; retained binder removal"
    return 0
  IO.FS.writeFile selector.path original
  IO.println "whole-repository build failed; restored removal candidate and applying anonymous `_` fallback"
  let fallbackStatus ← refactorSuggestedWarnings selector true
  if fallbackStatus != 0 then return fallbackStatus
  let fallbackBuild ← repositoryBuild
  if fallbackBuild.exitCode != 0 then
    IO.FS.writeFile selector.path original
    IO.eprintln fallbackBuild.stderr
    IO.eprintln "anonymous fallback also failed; restored original source"
    return 1
  IO.println "whole-repository build passed with anonymous `_`; removal is not type-correct in the repository"
  return 0

private def showContext (fileMap : FileMap) (site : ReferenceSite)
    (commands : Array Syntax) : IO Unit := do
  let pos := fileMap.lspPosToUtf8Pos site.range.start
  let some (_, parents) := commands.findSome? (syntaxAt pos)
    | IO.println s!"{site.range.start.line + 1}:{site.range.start.character + 1}: no syntax node"
      return
  let kinds := parents.take 8 |>.map (toString ·.getKind)
  IO.println s!"{site.range.start.line + 1}:{site.range.start.character + 1}\t{site.parent?.getD "<command>"}"
  IO.println s!"  {String.intercalate " → " kinds}"

/-! ## Renaming a bound variable

`rename-binder` renames ONE bound variable of one declaration; `rename-objects` sweeps a repository
and capitalises every binder that stands for an object of a category; `rename-var` sweeps it for one
named binder and writes one given name, which is what a `variable` line needs — a declaration under
it may not rename it alone, and neither its letter nor its type decides anything.  None of the three
searches the source for an occurrence: the elaborator's info trees carry a `TermInfo` per occurrence with the `FVarId`
it denotes, so a shadowing `a` inside a proof is a different variable and is left alone.  The source
text is read only to CONFIRM a range before it is overwritten, never to find one. -/

open Elab in
/-- Is `type` the objects of a category?  Decided by instance SYNTHESIS, so a carrier whose only
    instance is a class extending `objectClass` answers yes; a sort and an element of a hom-set
    answer no.  The caller supplies the context: a binder's own, or a callee telescope's. -/
private def isObjectType (objectClass : Name) (type : Expr) : MetaM Bool := do
  let ty ← Meta.whnf type
  if ty.isSort then return false
  let cls ← Meta.mkConstWithFreshMVarLevels objectClass
  return (← Meta.synthInstance? (mkApp cls ty)).isSome

open Elab in
/-- Run `x` in `lctx` WITH the classes it binds as local instances.  `runMetaM` restores the
    declarations but not the instances, and without them a `[Cat 𝒞]` hypothesis in scope is unseen,
    so every binder of a section-variable category answers "not an object". -/
private def withLocalContext {α} (ci : ContextInfo) (lctx : LocalContext) (x : MetaM α) : IO α :=
  ci.runMetaM lctx do
    let insts ← lctx.foldlM (init := (#[] : LocalInstances)) fun acc d => do
      if d.isImplementationDetail then return acc
      match ← Meta.isClass? d.type with
      | some className => return acc.push { className, fvar := d.toExpr }
      | none => return acc
    Meta.withLCtx lctx insts x

open Elab in
/-- Is this local variable an object of a category?  Tested in the binder's own local context, so an
    instance binder and a `Type`-valued binder answer no. -/
private def isObjectVariable (objectClass : Name) (ci : ContextInfo) (lctx : LocalContext)
    (fvarId : FVarId) : IO Bool := do
  let some decl := lctx.find? fvarId | return false
  if decl.binderInfo == .instImplicit || decl.isImplementationDetail then return false
  withLocalContext ci lctx (isObjectType objectClass decl.type)

private def containedIn (start stop : String.Pos.Raw) : Option (String.Pos.Raw × String.Pos.Raw) → Bool
  | none => true
  | some (lo, hi) => lo.byteIdx ≤ start.byteIdx && stop.byteIdx ≤ hi.byteIdx

/-- Every named argument `(x := e)` of `stx`, as the keyword identifier paired with the application
    node it sits in — the node whose elaborated term says which constant is being called. -/
private partial def namedArguments : Syntax → Array (Syntax × Syntax) := fun stx =>
  let below := stx.getArgs.foldl (init := #[]) fun acc s => acc ++ namedArguments s
  if stx.isOfKind ``Lean.Parser.Term.app then
    stx[1].getArgs.foldl (init := below) fun acc arg =>
      if arg.isOfKind ``Lean.Parser.Term.namedArgument && arg[1].isIdent then acc.push (arg[1], stx)
      else acc
  else below

open Elab in
/-- Does the sweep capitalise the callee's binder named `keyword`?  A named argument's keyword is
    the CALLEE's binder name, and the callee is usually declared in another file, so the decision is
    read off its TYPE: the same object test and the same capital clash `objectBinderEdits` makes
    from a binder's source, made instead from the telescope of the function being applied.  `call`
    is the elaborated application, so a hypothesis is read exactly like a constant. -/
private def calleeBinderCapitalised (objectClass : Name) (ci : ContextInfo) (call : TermInfo)
    (keyword : String) (new? : Option String := none) : IO Bool := do
  let fn := call.expr.getAppFn
  -- A structure field is elaborated with no `self` in scope — its carrier is a bare type variable
  -- there — so a binder whose type mentions `self` was never testable as an object where it was
  -- written, however well the test answers here.  `self` is the binder after the parameters.
  let self? := match fn with
    | .const name _ => (ci.env.getProjectionFnInfo? name).map (·.numParams)
    | _ => none
  withLocalContext ci call.lctx do
    let ty ← Meta.inferType fn
    Meta.forallTelescopeReducing ty fun binders _ => do
      let upper := new?.getD keyword.toUpper
      for binder in binders do
        let decl ← binder.fvarId!.getDecl
        let name := decl.userName.eraseMacroScopes.toString
        -- The capital already bound where the callee's binder sits is the clash that keeps it
        -- lowercase.  Decide at the FIRST binder of that name and stop: Lean resolves a named
        -- argument against the first one too, and `P → Q` in the result type adds another `a`.
        if name == upper then return false
        if name == keyword && decl.binderInfo != .instImplicit then
          -- An explicit rename has already decided; only the derived capitalisation needs the type
          -- test, and only it can be defeated by a binder the structure elaborator hid.
          if new?.isSome then return true
          let hidden : Bool := match self? with
            | some i => i < binders.size && decl.type.containsFVar (Expr.fvarId! binders[i]!)
            | none => false
          if hidden then return false
          return ← isObjectType objectClass decl.type
      return false

/-- One file's object-binder edits, split by WHO can check them.  `edits` this file's elaboration
    settles; `deferred` is right by an imported callee's type and unknowable here, since this file's
    imports still spell that binder the old way; `candidates` name a binder of a LOCAL callee, whose
    type is as often an imported statement's, so they are staged with the file but never gate it. -/
structure ObjectEdits where
  edits : Array Edit
  clashes : Array String
  outside : Array String
  deferred : Array Edit
  candidates : Array Edit

open Elab in
/-- Edits capitalising every single-lowercase-letter object binder of one elaborated file.

    `within?` keeps only the variables with an occurrence inside that range — one declaration —
    and any occurrence of a kept variable that falls OUTSIDE it is reported instead of edited,
    which is exactly the `variable`-introduced binder a single declaration may not rename alone.
    `only?` keeps only the binder spelled that way, and then `letters` does not apply: the caller
    named the variable, so it is not the sweep's business which letter it is.  `rename?` names the
    NEW spelling as well, so neither the letter test nor the object test applies: the caller has
    decided both ends, and a binder that is not an object of a category renames like any other.

    A named-argument keyword names a binder of the CALLEE, so which of the three edit fields it
    lands in is which file answers for it. -/
private def objectBinderEdits (objectClass : Name) (letters : String) (source : String)
    (fileMap : FileMap) (trees : PersistentArray InfoTree) (commands : Array Syntax)
    (within? : Option (String.Pos.Raw × String.Pos.Raw) := none)
    (only? : Option String := none) (rename? : Option String := none) : IO ObjectEdits := do
  let infos := termInfos trees.toArray
  let lineOf (p : String.Pos.Raw) : Nat := (fileMap.toPosition p).line
  -- Every binder already spelled with a capital, and the context it was introduced in.  A clash is
  -- not only a capital ALREADY bound where this binder sits: one introduced LATER in the same
  -- telescope is equally fatal (`{a : 𝒜} {A B : a ⟶ a}`), and it is later exactly when this
  -- binder is in ITS context.
  let mut capitals : Std.HashMap String (Array LocalContext) := {}
  for (_, ti) in infos do
    unless ti.isBinder do continue
    let some range := ti.stx.getRange? | continue
    let text := String.Pos.Raw.extract source range.start range.stop
    -- Every binder spelling, not only the single capitals: the clash test asks whether the TARGET
    -- name is already bound, and an explicit rename's target need not be a capitalised letter.
    capitals := capitals.insert text ((capitals.getD text #[]).push ti.lctx)
  let mut chosen : Std.HashMap FVarId (String × String) := {}
  let mut renamed : Std.HashMap (Nat × Nat) (String × String) := {}
  let mut clashed : Std.HashSet (Nat × Nat) := {}
  let mut seen : Std.HashSet FVarId := {}
  let mut clashes : Array String := #[]
  for (ci, ti) in infos do
    let .fvar fvarId := ti.expr | continue
    unless ti.isBinder do continue
    if seen.contains fvarId then continue
    seen := seen.insert fvarId
    let some range := ti.stx.getRange? | continue
    let old := String.Pos.Raw.extract source range.start range.stop
    unless only?.all (· == old) do continue
    -- A type test alone is not the convention: in a THIN category the objects are the elements of a
    -- lattice, so `x`, `i` and `f` are object-typed there too, and capitalising them would undo the
    -- very naming the sweep exists to impose — objects a–d, arrows f–h, indices i–k, elements x–z.
    -- None of it applies once the caller has named both ends: an explicit rename says which binder
    -- and which new spelling, so the sweep's letter and object tests have nothing left to decide.
    if rename?.isNone then
      unless old.length == 1 && old.front.isLower do continue
      unless only?.isSome || letters.contains old.front do continue
      unless ← isObjectVariable objectClass ci ti.lctx fvarId do continue
    let new := rename?.getD old.toUpper
    let key := (range.start.byteIdx, range.stop.byteIdx)
    if (ti.lctx.findFromUserName? new.toName).isSome ||
        (capitals.getD new #[]).any fun lctx => (lctx.find? fvarId).isSome then
      unless clashed.contains key do
        clashed := clashed.insert key
        clashes := clashes.push
          s!"line {lineOf range.start}: `{old}` stays — `{new}` is already bound in the same scope"
      continue
    renamed := renamed.insert key (old, new)
    chosen := chosen.insert fvarId (old, new)
  -- One WRITTEN binder can have two FVarIds: an auto-bound implicit in a signature makes Lean
  -- elaborate that signature a second time, and only the later attempt has the real type, so the
  -- first attempt's fvar carries the USES while failing the object test.  Both are the same binder.
  for (_, ti) in infos do
    let .fvar fvarId := ti.expr | continue
    unless ti.isBinder && !chosen.contains fvarId do continue
    let some range := ti.stx.getRange? | continue
    if let some names := renamed[(range.start.byteIdx, range.stop.byteIdx)]? then
      chosen := chosen.insert fvarId names
  let mut occurrences : Std.HashMap FVarId (Array (String.Pos.Raw × String.Pos.Raw)) := {}
  for (_, ti) in infos do
    let .fvar fvarId := ti.expr | continue
    let some (old, _) := chosen[fvarId]? | continue
    let some range := ti.stx.getRange? | continue
    unless String.Pos.Raw.extract source range.start range.stop == old do continue
    occurrences := occurrences.insert fvarId
      ((occurrences.getD fvarId #[]).push (range.start, range.stop))
  let mut edits : Array Edit := #[]
  let mut outside : Array String := #[]
  for (fvarId, (old, new)) in chosen do
    let ranges := occurrences.getD fvarId #[]
    -- `within?` picks the VARIABLES the declaration mentions; another declaration's own `a` is a
    -- different fvar with no occurrence here, and is not this command's business.
    unless ranges.any fun (lo, hi) => containedIn lo hi within? do continue
    for (lo, hi) in ranges do
      if containedIn lo hi within? then
        let edit : Edit := { start := lo, stop := hi, line := lineOf lo, replacement := new }
        edits := edits.push edit
      else
        outside := outside.push s!"line {lineOf lo}: `{old}`"
  -- A variable kept for `within?` but also bound outside it is shared, and half a rename does not
  -- compile, so the whole run is refused rather than written.
  if !outside.isEmpty then return { edits := #[], clashes, outside, deferred := #[], candidates := #[] }
  -- Now the other side of the same rename: `(a := e)` writes a binder name of the CALLEE, so it
  -- moves exactly when the callee's binder does — which a sweep does and a single declaration
  -- (`within?`) does not: there the keyword names some other declaration's binder, and must stay.
  let mut callee : Std.HashMap (Nat × Nat) (ContextInfo × TermInfo) := {}
  for (ci, ti) in infos do
    let some range := ti.stx.getRange? | continue
    let fn := ti.expr.getAppFn
    unless fn.isConst || fn.isFVar do continue
    callee := callee.insert (range.start.byteIdx, range.stop.byteIdx) (ci, ti)
  let mut deferred : Array Edit := #[]
  let mut candidates : Array Edit := #[]
  if within?.isNone && (only?.isNone || rename?.isSome) then
    for cmd in commands do
      for (keyword, app) in namedArguments cmd do
        let some range := keyword.getRange? | continue
        let old := shortName keyword.getId.toString
        if rename?.isNone then
          unless old.length == 1 && old.front.isLower && letters.contains old.front do continue
        else
          unless only?.all (· == old) do continue
        unless containedIn range.start range.stop within? do continue
        let some appRange := app.getRange? | continue
        let some (ci, call) := callee[(appRange.start.byteIdx, appRange.stop.byteIdx)]? |
          clashes := clashes.push s!"line {lineOf range.start}: `({old} := …)` stays — the \
            elaborator records no term for this call, so the callee's binder cannot be read"
          continue
        unless ← calleeBinderCapitalised objectClass ci call old rename? do continue
        let edit : Edit :=
          { start := range.start, stop := range.stop, line := lineOf range.start,
            replacement := rename?.getD old.toUpper }
        match call.expr.getAppFn with
        | .const fn _ =>
            if (ci.env.getModuleIdxFor? fn).isSome then deferred := deferred.push edit
            else edits := edits.push edit
        | _ => candidates := candidates.push edit
  return { edits := (independentEdits edits).1, clashes, outside := #[],
           deferred := (independentEdits deferred).1,
           candidates := (independentEdits candidates).1 }

/-- The class that says a type is a category's objects.  `--class` may spell it in full; a bare name
    is resolved in the file's own environment, so `Cat` finds `Freyd.Cat`. -/
private def resolveObjectClass (env : Environment) (name : String) : Except String Name := do
  let wanted := parseName name
  if env.contains wanted && Lean.isClass env wanted then return wanted
  let found := env.constants.fold (init := #[]) fun acc n _ =>
    if !n.isInternal && n.getRoot != `_root_ && (match n with | .str _ s => s == name | _ => false)
      && Lean.isClass env n then acc.push n else acc
  match found with
  | #[n] => return n
  | #[] => throw s!"no class named `{name}` is in scope in this file; give `--class` its full name"
  | many => throw s!"`{name}` is ambiguous ({many.toList}); give `--class` its full name"

private def objectClassOf (env : Environment) (class? : Option String) : Except String Name :=
  resolveObjectClass env (class?.getD "Cat")

/-- `rename-binder d old new`: rename one bound variable of `d`, everywhere the elaborator says that
    variable occurs — signature, statement and proof alike. -/
private def renameBinder (path declName old new : String) (class? : Option String) (apply : Bool) :
    IO UInt32 := do
  initSearchPath (← findSysroot) (← targetSearchPath)
  claimElaboration path
  let moduleName ← moduleNameOfPath path
  let source ← IO.FS.readFile path
  let (ctx, importEnv, frontend) ← match ← Elaborate.frontendOf path source (parseName moduleName) with
    | .ok result => pure result
    | .error e =>
        for msg in e.messages.toList do IO.eprintln (← msg.toString)
        return 1
  -- `rename?` names both ends, so a binder renames whatever its type is — arrow, relator, proof —
  -- and the object test, with the class it needs, never runs: a file without one renames like any other.
  let objectClass := (objectClassOf frontend.commandState.env class?).toOption.getD Name.anonymous
  let some (range, _) ← okOr s!"{path}: " (declarationSite source frontend.commands declName) | return 1
  let { edits, clashes, outside, .. } ← objectBinderEdits objectClass "" source ctx.fileMap
    frontend.commandState.infoState.trees frontend.commands (within? := some range)
    (only? := some old) (rename? := some new)
  for message in clashes do IO.eprintln s!"{path}: {message}"
  unless outside.isEmpty do
    IO.eprintln s!"{path}: `{old}` is bound outside `{declName}` — a `variable` line, or another \
      declaration sharing it — so renaming it here alone would not compile.  Occurrences: \
      {outside.toList}.  Use `rename-objects`, which renames the `variable` line and every \
      declaration under it together."
    return 1
  if edits.isEmpty then
    IO.eprintln s!"{path}: `{declName}` binds no variable named `{old}` that `{new}` is free in — \
      an occurrence is what this command locates, and the elaborator reports none it may write"
    return 1
  reportEdits path source edits
  let updated := applyEdits source edits
  unless apply do IO.println "preview only; pass --apply to write"; return 0
  if !(← elaboratesCleanly importEnv path updated) then
    IO.eprintln s!"{path}: `{old}` → `{new}` does not elaborate; nothing was written"
    return 1
  IO.FS.writeFile path updated
  IO.println s!"applied {edits.size} edit(s) to {path}"
  return 0

/-- The errors a set of edits INTRODUCES: those at a position the untouched source does not already
    err at.  A gate must catch what the RENAME breaks, not what the file already has — an attribute
    these imports do not register would make a file unrenameable for good otherwise. -/
private def errorsIntroduced (importEnv : Environment) (path source : String)
    (chosen : Array Edit) : IO (Array (Position × String)) := do
  let errors ← elaborationErrors importEnv path (applyEdits source chosen)
  if errors.isEmpty then return #[]
  let baseline ← elaborationErrors importEnv path source
  return errors.filter fun (p, _) => !baseline.any fun (q, _) => q == p

/-- The staging child of `rename-objects`: one file, whose renamed text goes to `stagePath`. -/
private def renameObjectsStage (path stagePath : String) (class? letters? : Option String) :
    IO UInt32 := do
  initSearchPath (← findSysroot) (← targetSearchPath)
  claimElaboration path
  let moduleName ← moduleNameOfPath path
  let source ← IO.FS.readFile path
  let (ctx, importEnv, frontend) ←
    match ← Elaborate.frontendOf path source (parseName moduleName) with
    | .ok result => pure result
    | .error _ => return 3
  let fileMap := ctx.fileMap
  -- A file whose environment does not even have the class cannot bind one of its objects, so this
  -- is "not affected" (3), not a failure; only a `--class` no file at all knows fails the sweep.
  let .ok objectClass := objectClassOf frontend.commandState.env class? | return 3
  let { edits, clashes, deferred, candidates, .. } ←
    objectBinderEdits objectClass (letters?.getD "abcd") source fileMap
      frontend.commandState.infoState.trees frontend.commands
  for message in clashes do IO.println s!"{path}: {message}"
  if edits.isEmpty && deferred.isEmpty && candidates.isEmpty then return 3
  -- The sweep is all-or-nothing across the repository, so one file the rename breaks would throw
  -- away every file it got right.  Each file carries its own elaboration and drops out alone.
  -- A candidate keyword names a LOCAL's binder, which a hypothesis often takes from an IMPORTED
  -- statement: these imports still spell it the old way, so this elaboration would reject the one
  -- edit the repository build then demands.  Gate on the rest, and let them ride with the file.
  let kept := edits
  let errors ← errorsIntroduced importEnv path source kept
  unless errors.isEmpty do
    IO.println s!"{path}: NOT renamed — the file does not elaborate with its object binders \
      capitalised ({errors.size} error(s)); rename it by hand, or say why it cannot be"
    for (_, message) in errors.take 3 do IO.println message
    -- A deferred keyword follows ANOTHER file's binder, so this file's refusal does not touch it:
    -- dropping it would break the call exactly as leaving the callee's rename half done would.
    if deferred.isEmpty then return 3
    IO.println s!"{path}: its {deferred.size} named-argument keyword(s) follow their callee anyway"
    reportEdits path source deferred
    IO.FS.writeFile stagePath (applyEdits source deferred)
    return 0
  let staged := kept ++ candidates ++ deferred
  reportEdits path source staged
  IO.FS.writeFile stagePath (applyEdits source staged)
  return 0

/-- `text` as the fold for `ty`: the printer hides coercions and implicit arguments, so a printed
    argument can denote another term; the fold is made only when its text elaborates back to the very
    type it replaces.  A def of its own because Lean 4.36's `do` elaborator cannot solve the universe
    constraints of this tail when it sits after the loop of `foldAbbrevEdits`. -/
private def foldBack (text : String) (ty : Expr) : MetaM (Except String String) := do
  let back : Except String Expr ← match Parser.runParserCategory (← getEnv) `term text with
    | .error e => pure (Except.error e)
    | .ok stx => try
        let e ← (Elab.Term.elabType stx <* Elab.Term.synthesizeSyntheticMVarsNoPostponing).run'
        pure (Except.ok (← instantiateMVars e))
      catch ex => pure (Except.error (← ex.toMessageData.toString))
  match back with
  | .ok e => if ← Meta.isDefEq e ty then return Except.ok text
             else return Except.error s!"`{text}` elaborates to `{← Meta.ppExpr e}`"
  | .error msg => return Except.error s!"`{text}` does not elaborate: {msg}"

open Elab in
/-- Edits writing the abbreviation `d` wherever the source writes a type that is an instance of its
    body — `Alg F X` for `F.obj X ⟶ X`.  Decided by unifying the body (its parameters as metavariables,
    reducible transparency) with the ELABORATED term, never by reading the text, so the same object on
    both sides is the unifier's business.  The innermost node wins, so `(F.obj X ⟶ X)` keeps its
    parentheses. -/
private def foldAbbrevEdits (d : Name) (inst? : Option String) (source : String) (fileMap : FileMap)
    (trees : PersistentArray InfoTree) : IO (Array Edit × Array String) := do
  let infos := termInfos trees.toArray
  let some (ci₀, _) := infos[0]? | return (#[], #[])
  let some info := ci₀.env.find? d | return (#[], #[])
  let some value := info.value? | throw (IO.userError s!"`{d}` has no definition body to fold")
  let rec strip : Expr → Expr | .lam _ _ b _ => strip b | e => e
  let head := (strip value).getAppFn.constName?
  let mut found : Array Edit := #[]
  let mut refused : Array String := #[]
  for (ci, ti) in infos do
    if ti.isBinder || ti.expr.getAppFn.constName? != head then continue
    let some range := ti.stx.getRange? | continue
    let line := (fileMap.toPosition range.start).line
    let text? : Option (Except String String) ← withLocalContext ci ti.lctx do
      let ty ← instantiateMVars ti.expr
      if ty.hasMVar then return none
      -- Only a TYPE is folded: a term or pattern position (`(xs, ys)`) is never a candidate.
      unless ← (try Meta.isType ty catch _ => pure false) do return none
      -- A pattern's node carries the type it was ELABORATED AGAINST as `expr`, so `expr` being a type
      -- is not enough: the node's own syntax, elaborated as a type here, must denote that type.
      let some own ← (try some <$> (Term.elabType ti.stx <* Term.synthesizeSyntheticMVarsNoPostponing).run'
        catch _ => pure none) | return none
      -- Elaboration recovers from an error with `sorry`, which is defeq to anything: it is no match.
      let own ← instantiateMVars own
      -- A hole or a pattern variable elaborates to a metavariable, which unifies with every type.
      if own.hasSorry || own.hasMVar then return none
      unless ← Meta.isDefEq own ty do return none
      -- `--inst "Str A"`: fold only types defeq to that instance, elaborated in this node's own
      -- context; a node where it does not elaborate (its variables are not in scope) is no match.
      if let some instText := inst? then
        let some stx := (Parser.runParserCategory (← getEnv) `term instText).toOption | return none
        let some target ← (try some <$> (Term.elabType stx <* Term.synthesizeSyntheticMVarsNoPostponing).run'
          catch _ => pure none) | return none
        unless ← Meta.isDefEq (← instantiateMVars target) ty do return none
      let levels ← info.levelParams.mapM fun _ => Meta.mkFreshLevelMVar
      let (args, binders, body) ← Meta.lambdaMetaTelescope (value.instantiateLevelParams info.levelParams levels)
      unless ← Meta.withReducible (Meta.isDefEq body ty) do return none
      let mut shown : Array String := #[]
      for arg in args, bi in binders do
        unless bi.isExplicit do continue
        let e ← instantiateMVars arg
        if e.hasMVar then return none
        -- The source's own spelling of the argument when the replaced node contains it: the
        -- printer may drop a coercion or an argument the reader wrote.
        let mut spelled : Option (Nat × String) := none
        for (_, sub) in infos do
          let some r := sub.stx.getRange? | continue
          unless range.start.byteIdx ≤ r.start.byteIdx && r.stop.byteIdx ≤ range.stop.byteIdx do continue
          unless (← instantiateMVars sub.expr) == e do continue
          let size := r.stop.byteIdx - r.start.byteIdx
          if spelled.all (·.1 < size) then
            spelled := some (size, String.Pos.Raw.extract source r.start r.stop)
        let s ← match spelled with
          | some (_, t) => pure t
          | none => pure (toString (← Meta.ppExpr e))
        let wrapped := s.startsWith "(" && s.endsWith ")"
        shown := shown.push (if s.any (·.isWhitespace) && !wrapped then s!"({s})" else s)
      let text := String.intercalate " " (toString (← unresolveNameGlobal d) :: shown.toList)
      return some (← foldBack text ty)
    match text? with
    | none => continue
    | some (.error why) => refused := refused.push s!"line {line}: stays — {why}"
    | some (.ok text) =>
        found := found.push { start := range.start, stop := range.stop, line, replacement := text }
  let inner := found.filter fun e => !found.any fun o => (o.start != e.start || o.stop != e.stop) &&
    e.start.byteIdx ≤ o.start.byteIdx && o.stop.byteIdx ≤ e.stop.byteIdx
  return (inner, refused.foldl (init := #[]) fun acc r => if acc.contains r then acc else acc.push r)

/-- The staging child of `fold-abbrev`: one file, with `d` written in at every match. -/
private def foldAbbrevStage (path stagePath declName : String) (inst? : Option String) : IO UInt32 := do
  initSearchPath (← findSysroot) (← targetSearchPath)
  claimElaboration path
  let moduleName ← moduleNameOfPath path
  let source ← IO.FS.readFile path
  let (ctx, importEnv, frontend) ←
    match ← Elaborate.frontendOf path source (parseName moduleName) with
    | .ok result => pure result
    | .error e =>
        IO.eprintln s!"{path}: does not elaborate as it stands; fix it before folding"
        for msg in e.messages.toList.take 3 do IO.eprintln (← msg.toString)
        return 1
  let d := parseName declName
  -- A file whose environment lacks `d` cannot write it; that is "not affected", not a failure.
  unless frontend.commandState.env.contains d do return 3
  let (found, refused) ← foldAbbrevEdits d inst? source ctx.fileMap frontend.commandState.infoState.trees
  for why in refused do IO.println s!"{path}: {why}"
  let edits := (independentEdits found).1
  if edits.isEmpty then return 3
  reportEdits path source edits
  let errors ← errorsIntroduced importEnv path source edits
  unless errors.isEmpty do
    IO.println s!"{path}: NOT folded — {errors.size} error(s) with `{declName}` written in"
    for (_, message) in errors.take 5 do IO.println message
    return 1
  IO.FS.writeFile stagePath (applyEdits source edits)
  return 0

/-- The staging child of `rename-var`: one file, in which every occurrence of the variable `old` —
    its `variable` line, every signature and proof under it, and every named argument spelling it —
    becomes `new`.  Renamed by the elaborator's fvars, so a shadowing `old` inside a proof, and the
    unrelated `old` inside a longer identifier, are different things and are left alone. -/
private def renameVarStage (path stagePath old new : String) (class? : Option String) :
    IO UInt32 := do
  initSearchPath (← findSysroot) (← targetSearchPath)
  claimElaboration path
  let moduleName ← moduleNameOfPath path
  let source ← IO.FS.readFile path
  let (ctx, importEnv, frontend) ←
    match ← Elaborate.frontendOf path source (parseName moduleName) with
    | .ok result => pure result
    | .error _ => return 3
  -- The object test never runs here, so a file with no such class in scope is renameable like any
  -- other; failing it would silently skip exactly the file the rename was asked for.
  let objectClass := (objectClassOf frontend.commandState.env class?).toOption.getD Name.anonymous
  let { edits, clashes, deferred, candidates, .. } ←
    objectBinderEdits objectClass "" source ctx.fileMap
      frontend.commandState.infoState.trees frontend.commands
      (only? := some old) (rename? := some new)
  for message in clashes do IO.println s!"{path}: {message}"
  if edits.isEmpty && deferred.isEmpty && candidates.isEmpty then return 3
  let errors ← errorsIntroduced importEnv path source edits
  unless errors.isEmpty do
    IO.println s!"{path}: NOT renamed — `{old}` → `{new}` does not elaborate here \
      ({errors.size} error(s)); rename it by hand, or say why it cannot be"
    for (_, message) in errors.take 3 do IO.println message
    return 1
  let staged := edits ++ candidates ++ deferred
  reportEdits path source staged
  IO.FS.writeFile stagePath (applyEdits source staged)
  return 0

/-- The staging child of `open-qualify`: one file's `open`/`export` namespace tokens, each written as
    the namespaces it opens (`openQualifyEdits`). -/
private def openQualifyStage (path stagePath : String) : IO UInt32 := do
  let .ok scan ← scanFile path (← moduleNameOfPath path) | return 1
  match openQualifyEdits scan with
  | .error e => IO.println s!"{path}: {e}"; return 1
  | .ok edits =>
    if edits.isEmpty then return 3
    reportEdits path scan.source edits
    IO.FS.writeFile stagePath (applyEdits scan.source edits)
    return 0

/-- One usage line: the command shape, then what it does, at a fixed column. -/
private def row (cmd desc : String) : String :=
  "  " ++ cmd ++ "".pushn ' ' (max 2 (40 - cmd.length)) ++ desc

/-- One screen, one line per command.  Arguments are the single letters of the legend, so a command
    line reads as a shape; a letter that occurs in one command only is spelled out instead.

    Every command takes the THING it edits and works the rest out: which file declares a declaration
    comes from the index, and whether a name is a declaration, a module, a file or a notation token
    is decided the same way.  `--in` is the only file selector, and it only ever NARROWS. -/
private def usage : String := String.intercalate "\n" [
  "usage: lean-refactor command [args] [--in g] [--apply]",
  "",
  "  --apply writes the edit; without it a command only previews.  A repository-wide edit is",
  "  verified by a build and restored if that build fails.",
  "  --keep  ... leaves it written when that build fails, for the failures a human has to fix.",
  "",
  "  --in g  which files to work on: one path, a glob, or a comma-list where a leading ! subtracts",
  "          'Lib/Basic.lean' | 'Lib/*.lean' | 'Lib/*.lean,!Lib/Slow.lean'",
  "          Default: the file the index says declares d; every file the index recorded a use of",
  "          d in for inspect; every file the index records a reference to d in for the commands",
  "          that rewrite d's uses (rename, collapse, notate, infix, unwrap, insert-arg); the whole",
  "          repository for the other sweeps (unused, unused-simp, modularize, coerce).",
  "",
  "  d  declaration, full name      r  replacement      n  index, counting from 1",
  "  tok  a notation token: the symbol a `notation`/`infixl` command introduces, as the source",
  "       literally writes it — `≫`, `⊆ₛ`.  Not a declaration, so the index has no row for it.",
  "",
  "query",
  row "index [--full] [-K k=v]" "bring the index up to date: changed modules only, every package;",
  row "" "fails naming each module edited since its last build",
  row "stale" "print what `index` would re-extract or drop, changing nothing",
  row "serve [--stop]" "start or stop the DuckDB Quack server for the repository index",
  row "uses d" "modules that use d",
  row "stmt frag" "signatures of declarations whose name has frag in it",
  row "dup [--min-nodes n]" "repeated source subtrees",
  row "  --same-statement" "... declarations stating the same thing, however proved",
  row "  --same-proof" "... declarations whose proof term has the same shape",
  row "inspect d" "call sites of d",
  row "graph [out.html]" "the dependency graph as one page (default refactor-graph.html)",
  row "halstead db m..." "n₁ n₂ N₁ N₂ V E per declaration of module m, from db (TSV; a total row per module)",
  row "halstead-diff nA dA nB dB m... [--only-b m...]" "the same for two indexes, as markdown",
  "",
  "rename",
  row "rename (old r)..." "old is a declaration, a module, a .lean file, or a notation token",
  row "  --uses-only" "write r where old is used, but not where it is declared",
  row "  --terms-only" "... only the uses in a term: a match/fun/let pattern keeps old",
  row "  --patterns-only" "... only the uses in such a pattern",
  row "  --no-index" "find the files by elaborating them, not from the index",
  row "rename-binder d old new" "rename one bound variable of d, in its signature and its proof",
  row "rename-var old new" "rename a variable-bound binder, and its uses, repository-wide",
  row "open-qualify" "write each open/export namespace token that names several namespaces as",
  row "" "  one token per namespace, each spelled to name it alone (_root_. if need be)",
  row "rename-objects" "capitalise every binder that is an object of a category",
  row "  --class C" "... which is the type C has an instance for (default Cat)",
  row "  --letters s" "... only these binder letters (default abcd, the object letters)",
  row "fold-abbrev d" "write the abbreviation d wherever a type is an instance of its body",
  row "  --inst \"d a\"" "  ... only types defeq to this application, elaborated where each type sits",
  row "infix d token" "give d the infix notation token",
  row "notate d --form f" "write every application of d as f; $0, $1, ... are its explicit arguments",
  row "unwrap d" "d's Except/Option result became plain: let x ← d a to :=, (← d a) to (d a),",
  row "" "  let some r := d a | alt to let r := d a, d a = .ok r (some, pure) to d a = r,",
  row "" "  match d a with | .ok p (some p) to | p, its .error/none arms dropped;",
  row "" "  where Except/Option is still expected, d a to pure (d a)",
  row "coerce (A B f)..." "a type changed: where a term e of type A meets the expected type B, write",
  row "" "  e.f when f is A.f, else (f e), at the sites the elaborator coerces through a temporary",
  row "" "  Coe A B; module after module in import order, other errors reported with file:line",
  row "uncoerce (A B f)..." "a type changed back: drop the conversion f : A → B where its argument is",
  row "" "  already a B, or where an A is expected again (f x to x), and f (g y) to y for a listed",
  row "" "  g : B → A when simp proves it; the sites from the elaborator, as for coerce",
  row "retype A B" "a type changed: where a variable whose binder writes A meets an expected B, write B in",
  row "" "  that binder (splitting its group), and B for a written result type A whose body is a B;",
  row "" "  to a fixed point in each file, files in import order as for coerce; what is left is reported",
  row "  --convert g" "  ... and write (g x) where a retyped x : B is used as an A",
  "",
  "move",
  row "move d dest" "dest is another .lean file, or a declaration or section to sit before",
  row "  --into ns" "... into namespace ns",
  row "  --omit binders" "... omitting binders",
  "",
  "replace",
  row "collapse d r" "replace duplicate d by its survivor r",
  row "  --drop-arg n" "... dropping argument n at every call",
  row "replace (d text)..." "replace each d entirely, in one file and one build",
  row "  --body" "... replace only the body of d",
  row "remove d" "remove d",
  "",
  "arguments",
  row "remove-arg d n" "remove argument n at every call of d",
  row "  --syntax" "read calls off this file's elaboration, not the built .ilean",
  row "  --token tok" "also match calls written as the notation tok",
  row "insert-arg d n term" "insert term before argument n of every application of d, ⟨…⟩ included;",
  row "" "  a pattern gets _; a parameter with a default leaves the terms that omit it alone;",
  row "" "  refuses a file that does not elaborate, or a pattern the edit would not reach",
  row "remove-param d binder n" "remove a parameter that is unused, or only passed on to d itself",
  "",
  "cleanup",
  row "unused [f:line:col]" "remove unused binders",
  row "unused-simp" "remove unused `simp` arguments",
  row "modularize" "convert to the Lean module system",
  row "remove-import (module import)..." "delete each named import, found by the header parser",
  row "remove-import file" "... the pairs read from a file",
  row "move-decl dest d..." "move each d into the new module dest, reopening its scopes",
  row "move-decl file" "... the (dest d) pairs read from a file"]

/-- One file's call sites of `declName`, printed exactly as the single-file report always has.
    Also the body the `inspect-file` child runs: one elaboration per process, so `inspectReport`'s
    fan-out over many files stays inside `claimElaboration`'s bound instead of piling up
    environments the way an in-process loop would. -/
private def inspectOneFile (declModule declName path : String) : IO UInt32 := do
  let some moduleName ← okOr "" (← moduleNameOf? path) | return 2
  claimElaboration path
  let source ← IO.FS.readFile path
  initSearchPath (← findSysroot) (← targetSearchPath)
  let (inputCtx, _, frontend) ← match ← Elaborate.frontendOf path source (parseName moduleName) with
    | .ok result => pure result
    | .error e =>
        for msg in e.messages.toList do IO.eprintln (← msg.toString)
        return 1
  unless !frontend.commandState.messages.hasErrors do
    for msg in frontend.commandState.messages.toList do IO.eprintln (← msg.toString)
    return 1
  let commands := frontend.commands
  let ilean ← Ilean.load (ileanPath moduleName)
  let sites := usageSitesIn ilean.references declModule declName
  IO.println s!"{declName}: {sites.size} resolved use(s) in {moduleName}; parsed {commands.size} command(s)"
  for site in sites do showContext inputCtx.fileMap site commands
  return 0

/-- `lean-refactor inspect d`: every call site of `d`, not just the ones in the file that declares
    it.  The single-file version this replaced only ever looked at `d`'s own module's `.ilean`, so a
    call site reached through an `open`ed SIBLING namespace — a different file resolving `d` under a
    short name via its own `open` — was silently absent: the site is real and the index's
    `use_site` table already has it (Lean's own reference tracking resolves those `open`s
    correctly), but nothing before this read that table for anything other than the declaring
    file. Every module the index recorded a use in is checked here, each in its OWN child process
    (`inspect-file`) so a heavily-used declaration cannot pile up environments in one process.
    `--in` still names one file and means just that one, like every other command; the fix is only
    to the default (no `--in`) file set. -/
private def inspectReport (selector? : Option String) (declName : String) : IO UInt32 := do
  let .ok declaringSource ← fileOf selector? declName | return 2
  let some moduleName ← okOr "" (← moduleNameOf? declaringSource) | return 2
  let dbPath? ← refreshedIndex? (strict := true)
  let declModule ← match dbPath? with
    | some dbPath => pure <| match (← Query.declaringModules dbPath declName)[0]? with
        | some (declaring, _) => declaring
        | none => moduleName
    | none => pure moduleName
  let files ← match selector?, dbPath? with
    | some _, _ | none, none => pure #[declaringSource]
    | none, some dbPath =>
        let sources ← Query.moduleSources dbPath
        let useModules ← Query.useModules dbPath declName
        pure ((#[declaringSource] ++ useModules.map fun (p : String × Nat) => sources.getD p.1 p.1)
          |>.toList.eraseDups.toArray)
  match files with
  | #[path] => inspectOneFile declModule declName path
  | _ =>
      let outputs ← mapFilesParallel (← scanJobs) files fun path =>
        spawnSelf #["inspect-file", path, declModule, declName]
      reportOutputs outputs

def main (args : List String) : IO UInt32 := do
  -- Reads only the db and the sources it names, so it runs from any directory, before the `LEAN_PATH` check.
  if let "halstead" :: dbPath :: modules := args then return ← Halstead.run dbPath modules
  if let "halstead-diff" :: rest := args then return ← Halstead.runDiff rest
  if let ["relay", p, portFile] := args then
    -- idx-sql's tunnel: write the port to connect to into `portFile`, hold the relay until our stdin closes
    let some port := p.toNat? | throw <| IO.userError s!"relay: {p} is not a port number"
    let (ep, relay) ← match ← Db.startRelay port with
      | .ok r => pure r
      | .error why => IO.eprintln why; return 1
    IO.FS.writeFile (portFile ++ ".tmp") s!"{ep}\n"
    IO.FS.rename (portFile ++ ".tmp") portFile
    let stdin ← IO.getStdin
    while !(← stdin.getLine).isEmpty do pure ()
    relay.forM Db.stopRelay
    return 0
  if args == ["serve"] then
    let db := (← Db.locate).db
    let info ← Db.ensureServer db
    IO.println s!"serving {db} on quack:localhost:{info.port} (pid {info.pid})"
    return 0
  if args == ["serve", "--stop"] then
    Db.stopServer (← Db.locate).db
    return 0
  if let ["serve", dbPath] := args then
    let canon ← Db.canonicalDbPath dbPath
    let info ← Db.ensureServer canon
    IO.println s!"serving {canon} on quack:localhost:{info.port} (pid {info.pid})"
    return 0
  if let ["serve", "--stop", dbPath] := args then
    Db.stopServer dbPath
    return 0
  -- Flags mean the same thing for every command that takes them, so they are read once here rather
  -- than in each arm; that also makes their position in the argument list free.
  let apply := args.contains "--apply"
  let sameStatement := args.contains "--same-statement"
  let sameProof := args.contains "--same-proof"
  -- Which uses a rename moves: only those in a pattern, only those in a term, or all.
  let inPattern? : Option Bool := if args.contains "--patterns-only" then some true
    else if args.contains "--terms-only" then some false else none
  if args.contains "--patterns-only" && args.contains "--terms-only" then
    IO.eprintln "--terms-only and --patterns-only select disjoint uses; pass one"; return 2
  -- A pattern or a term is a use, never the binding site.
  let usesOnly := args.contains "--uses-only" || inPattern?.isSome
  let noIndex := args.contains "--no-index"
  let body := args.contains "--body"
  let syntaxMatch := args.contains "--syntax"
  keepFailedEdit.set (args.contains "--keep")
  let args := args.filter fun a =>
    !["--apply", "--uses-only", "--terms-only", "--patterns-only", "--no-index", "--body", "--syntax", "--keep",
      "--same-statement", "--same-proof"].contains a
  -- Repeatable, so not a `stripFlag`; and before them, which would take `-K` as a flag's value.
  let rec lakeOpts : List String → List String × Array String
    | "-K" :: kv :: rest => let (r, ks) := lakeOpts rest; (r, #["-K", kv] ++ ks)
    | a :: rest => let (r, ks) := lakeOpts rest; (a :: r, ks)
    | [] => ([], #[])
  let (args, lakeArgs) := lakeOpts args
  -- Once here, not once per file in every child: without it each import fails on its own.
  if (← IO.getEnv "LEAN_PATH").isNone then
    unless ← ((← IO.currentDir) / ".lake" / "build" / "lib" / "lean").isDir do
      IO.eprintln s!"LEAN_PATH is unset and {← IO.currentDir}/.lake/build/lib/lean does not exist: run \
        `lake build` in the repository being edited, then run lean-refactor from its root"
      return 2
  let (args, defaulted?) := stripFlag "--defaulted" args
  let (args, full?) := stripFlag "--full" args
  let (args, done?) := stripFlag "--done" args
  let (args, selector?) := stripFlag "--in" args
  let (args, convert?) := stripFlag "--convert" args
  let (args, token?) := stripFlag "--token" args
  let (args, into?) := stripFlag "--into" args
  let (args, omitBinders?) := stripFlag "--omit" args
  let (args, dropArg?) := stripFlag "--drop-arg" args
  let (args, minNodes?) := stripFlag "--min-nodes" args
  let (args, class?) := stripFlag "--class" args
  let (args, letters?) := stripFlag "--letters" args
  let (args, form?) := stripFlag "--form" args
  let (args, inst?) := stripFlag "--inst" args
  -- One place turns a flag's text into a number, so every command reports a bad one the same way.
  let natFlag (name : String) : Option String → Except String (Option Nat)
    | none => .ok none
    | some text => match text.toNat? with
      | some n => .ok (some n)
      | none => .error s!"`{name} {text}` is not a number"
  let (dropArg?, minNodes?) ← match natFlag "--drop-arg" dropArg?, natFlag "--min-nodes" minNodes? with
    | .ok a, .ok b => pure (a, b)
    | .error message, _ | _, .error message => IO.eprintln message; return 2
  match args with
  | [] | ["--help"] | ["-h"] => IO.println usage; return 0
  -- `Index.run` reaches the refresh without going through `refreshedIndex?`, so repeat the
  -- split-part guard here.
  | ["index"] => return ← if ← staleSplitParts then pure 1 else Index.run false lakeArgs builtIn
  | ["index", "--full"] => return ← if ← staleSplitParts then pure 1 else Index.run true lakeArgs builtIn
  | ["stale"] => return ← Index.staleReport builtIn
  | ["freshen"] =>
      let some dbPath ← refreshedIndex? (strict := true) | return 1
      _ ← Db.ensureServer dbPath
      IO.println dbPath
      return 0
  -- The child half of `Index.freshen` for a package other than the caller's (`.` is the root).
  | "index-package" :: "--full" :: dbPath :: pkg :: packages =>
      return ← if ← staleSplitParts then pure 1 else
        Index.runPackage dbPath (if pkg == "." then none else some pkg) (packages.toArray.map System.FilePath.mk) true
  | "index-package" :: dbPath :: pkg :: packages =>
      return ← if ← staleSplitParts then pure 1 else
        Index.runPackage dbPath (if pkg == "." then none else some pkg) (packages.toArray.map System.FilePath.mk) false
  -- The child half of the index's syntax-tree pass: elaborate `path`, print its `syntax_node`
  -- records and then its `decl_stmt_in` records (cells joined by `fieldSep`, records by
  -- `recordSep`, the two groups by `groupSep`) on stdout, and exit.  Only the index driver calls
  -- this; a human running it gets the same records.
  | "syntax-rows" :: path :: rest =>
      let some moduleName ← okOr "" (← moduleNameOf? path) | return 2
      -- `--runs`: this child again, elaborating the runs too; one elaboration per process.
      let some rows ← SyntaxRows.ofFile path (toString moduleName) (rest != ["--runs"]) | do
        let child ← spawnSelf #["syntax-rows", path, "--runs"]
        IO.eprint child.stderr; IO.print child.stdout; return child.exitCode
      -- `groupSep` unconditionally, so a reader always sees `Db.childGroupCount` groups; a child
      -- that failed prints nothing at all, and that is the case `Db.childGroups` tells apart.
      IO.print (Db.groupSep.intercalate ([rows.nodes, rows.stmts, rows.refs, rows.opens, rows.attrs, rows.scopes, rows.sites].map
        (Db.recordSep.intercalate ·.toList)))
      return 0
  -- The oracle of `scripts/test-rename-rows.sh`; not in the usage.
  | ["check-rename-rows", path] =>
      let some moduleName ← okOr "" (← moduleNameOf? path) | return 2
      return ← SyntaxRows.checkRenameRows (← Db.locate).db path (toString moduleName)
  | ["uses", declName] => return ← usesReport declName
  | ["inspect", declName] => return ← inspectReport selector? declName
  | ["stmt", fragment] => return ← stmtReport fragment
  | ["graph"] => return ← graphPage "refactor-graph.html"
  | ["graph", outPath] => return ← graphPage outPath
  -- 200 nodes is about a ten-line proof block: 459 groups on this repository, against 8901 at 40,
  -- where a report is mostly shapes Lean's syntax gives no other spelling.
  | ["dup"] =>
      if sameStatement && sameProof then
        IO.eprintln "`--same-statement` and `--same-proof` are different keys; pass one"
        return 2
      -- The two semantic keys default to a 40-node floor, not 200: they group whole declarations
      -- rather than subtrees, and a 200-node declaration is already a long proof.
      if sameStatement then return ← semanticDupReport "stmt_key" "statement" 0
      if sameProof then return ← semanticDupReport "skel" "proof shape" (minNodes?.getD 40)
      return ← dupReport (minNodes?.getD 200)
  | ["modularize"] =>
      -- One file converts on its own; a set has to convert together, since a module may not import
      -- a plain one.  So the two are different machinery, and which one runs follows from `--in`.
      match ← selectedFiles (selector?.getD wholeRepository) with
      | #[path] => return ← modularize path apply
      | #[] => return 1
      | _ => return ← modularizeGlob (selector?.getD wholeRepository) apply
  | "rename" :: rest =>
      match parseRenames rest with
      | .error message => IO.eprintln message; return 2
      | .ok renames => return ← renameAll selector? renames apply usesOnly noIndex inPattern?
  -- One argument is a file of the pairs: a sweep's list is too long to type and the shell's
  -- splitting tools are not to be trusted with it.
  | ["remove-import", file] =>
      let words := ((← IO.FS.readFile file).split Char.isWhitespace).filter (!·.isEmpty)
      return ← removeImports (words.map (toString ·)).toList apply
  | "remove-import" :: pairs => return ← removeImports pairs apply
  | ["move-decl", file] =>
      let words := ((← IO.FS.readFile file).split Char.isWhitespace).filter (!·.isEmpty) |>.map (toString ·) |>.toList
      if words.length % 2 != 0 then IO.eprintln s!"{file}: expected (dest-module decl) pairs"; return 2
      return ← moveDecls ((List.range (words.length / 2)).map fun k => (words[2*k]!, words[2*k+1]!)).toArray apply
  | "move-decl" :: dest :: decls => return ← moveDecls (decls.map (dest, ·)).toArray apply
  -- The staging children of the batch drivers.  Not in the usage: each is one file of a run the
  -- parent is orchestrating, and running one by hand stages an edit nothing then applies.
  | ["inspect-file", path, declModule, declName] => return ← inspectOneFile declModule declName path
  | "rename-file" :: path :: rest =>
      let some moduleName ← okOr "" (← moduleNameOf? path) | return 2
      match parseRenames rest with
      | .error message => IO.eprintln message; return 2
      | .ok renames => return ← renameReferences path moduleName renames apply inPattern?
  | ["collapse-stage", path, stagePath, declName, replacement, away] =>
      return ← collapseStage path stagePath declName replacement (away == "away") none
  | ["collapse-stage", path, stagePath, declName, replacement, away, argIndex] =>
      let some n := argIndex.toNat?
        | IO.eprintln s!"collapse-stage: `{argIndex}` is not an argument index"; return 2
      return ← collapseStage path stagePath declName replacement (away == "away") (some n)
  | "rename-decl-stage" :: path :: stagePath :: pairs =>
      match parseRenames pairs with
      | .error message => IO.eprintln message; return 2
      | .ok renames => return ← renameDeclStage path stagePath renames
  | ["rename-token-file", path, oldToken, newToken] =>
      return ← renameTokenFile path oldToken newToken apply
  | ["infix-stage", path, declName, token, stagePath] =>
      return ← infixStage path declName token stagePath
  | ["unused-file", path] =>
      if apply then return ← refactorSuggestedWarningsUntilStable { path }
      return ← refactorSuggestedWarnings { path } false
  | ["unused-simp-file", path] =>
      return ← refactorSuggestedWarnings { path } apply (includeVariables := false)
  | ["infix", declName, token] =>
      return ← infixGlob (selector?.getD wholeRepository) declName token apply
  | ["insert-arg-binder", path, declName, index] =>
      return ← insertArgBinder path declName (index.toNat?.getD 1 - 1)
  | ["insert-arg-stage", path, stagePath, declName, index, term] =>
      let n := index.toNat?.getD 1 - 1
      let done? := done?.map fun s => ((s.splitOn ",").filter (· ≠ "")).toArray.filterMap fun ab =>
        match ab.splitOn "-" with | [a, b] => (·, ·) <$> a.toNat? <*> b.toNat? | _ => none
      return ← insertArgStage path stagePath declName n ((full? >>= (·.toNat?)).getD n) term
        (defaulted?.map parseName) done?
  | ["insert-arg", declName, index, term] =>
      let some n := index.toNat? | IO.eprintln "argument index must be a positive integer"; return 2
      if n == 0 then IO.eprintln "argument index is 1-based"; return 2
      -- Whether the new parameter has a default is in the edited declaration, which no built
      -- artefact holds yet: read it there once, in a child, rather than asking the caller.
      let .ok declPath ← fileOf none declName | return 2
      let binder ← withSetups #[declPath] (spawnSelf #["insert-arg-binder", declPath, declName, index])
      IO.eprint binder.stderr
      if binder.exitCode != 0 then return binder.exitCode
      let .ok json := Json.parse binder.stdout
        | IO.eprintln s!"insert-arg-binder printed no JSON: {binder.stdout}"; return 1
      let .ok name := json.getObjValAs? Name "name"
        | IO.eprintln s!"insert-arg-binder: no `name` in {binder.stdout}"; return 1
      let .ok hasDefault := json.getObjValAs? Bool "default"
        | IO.eprintln s!"insert-arg-binder: no `default` in {binder.stdout}"; return 1
      IO.println s!"argument {n} of `{declName}` is `{name}`, \
        {if hasDefault then "with a default: terms that omit it are left alone" else "with no default"}"
      let .ok ctor := json.getObjValAs? Bool "ctor"
        | IO.eprintln s!"insert-arg-binder: no `ctor` in {binder.stdout}"; return 1
      let .ok full := json.getObjValAs? Nat "full"
        | IO.eprintln s!"insert-arg-binder: no `full` in {binder.stdout}"; return 1
      let extra := #["--full", toString full] ++ if hasDefault then #["--defaulted", name.toString] else #[]
      -- Every use must take the argument or the build fails, so the default is the whole repository.
      -- A file the index records no reference in holds no use, except a constructor's `⟨…⟩`.
      let selection? ← if ctor then pure none
        else some <$> useSelection (← refreshedIndex?) (selector?.getD wholeRepository) #[declName]
      return ← stagedGlob (selector?.getD wholeRepository) s!"inserted `{term}` before argument {n} of `{declName}`"
        (fun path stage => spawnSelf (#["insert-arg-stage", path, stage, declName, index, term] ++ extra))
        apply (selection? := selection?)
  | ["unwrap-stage", path, declName, stagePath] =>
      return ← unwrapStage path declName stagePath
  | ["unwrap", declName] =>
      return ← stagedGlob (selector?.getD wholeRepository) s!"unwrapped the callers of `{declName}`"
        (fun path stage => spawnSelf #["unwrap-stage", path, declName, stage]) apply
        (selection? := some (← useSelection (← refreshedIndex?) (selector?.getD wholeRepository) #[declName]))
        (buildGate := false)
  | "coerce-stage" :: path :: stagePath :: triples =>
      let some cs := parseCoercions triples | IO.eprintln "coerce-stage: expected (A B f) triples"; return 2
      return ← coerceStage path stagePath cs
  | "coerce" :: triples =>
      let some cs := parseCoercions triples
        | IO.eprintln "coerce takes (A B f) triples, e.g. `coerce Nat USize Nat.toUSize USize Nat USize.toNat`"; return 2
      if cs.isEmpty then IO.eprintln "coerce needs at least one (A B f) triple"; return 2
      return ← coerceGlob "coerce-stage" (selector?.getD wholeRepository) (cs.flatMap fun c => #[c.src, c.dst, c.conv]) apply
  | "uncoerce-stage" :: path :: stagePath :: triples =>
      let some cs := parseCoercions triples | IO.eprintln "uncoerce-stage: expected (A B f) triples"; return 2
      return ← uncoerceStage path stagePath cs
  | "uncoerce" :: triples =>
      let some cs := parseCoercions triples
        | IO.eprintln "uncoerce takes (A B f) triples, e.g. `uncoerce Nat USize Nat.toUSize USize Nat USize.toNat`"; return 2
      if cs.isEmpty then IO.eprintln "uncoerce needs at least one (A B f) triple"; return 2
      return ← coerceGlob "uncoerce-stage" (selector?.getD wholeRepository) (cs.flatMap fun c => #[c.src, c.dst, c.conv]) apply
  | "retype-stage" :: path :: stagePath :: src :: dst :: conv =>
      return ← retypeStage path stagePath src dst conv.head?
  | ["retype", src, dst] =>
      return ← coerceGlob "retype-stage" (selector?.getD wholeRepository) (#[src, dst] ++ convert?.toArray) apply
  | ["notate-stage", path, declName, form, stagePath] =>
      return ← notateStage path declName form stagePath
  | ["notate", declName] =>
      let some form := form? | IO.eprintln "notate needs --form, e.g. --form 'P[$0]'"; return 2
      return ← notateGlob (selector?.getD wholeRepository) declName form apply
  | ["move", declName, dest] =>
      let .ok path ← fileOf selector? declName | return 2
      -- A `.lean` destination is another file; anything else is an anchor within this one.  The
      -- destination says which, so there is no second command and no flag to pick between them.
      if dest.endsWith ".lean" then
        return ← moveDeclaration path declName dest apply omitBinders? into?
      return ← relocateDeclarationBefore path declName dest apply
  | ["collapse", declName, replacement] =>
      if dropArg? == some 0 then IO.eprintln "`--drop-arg` is 1-based"; return 2
      return ← collapseGlob (selector?.getD wholeRepository) declName replacement dropArg? apply
  | "replace" :: declName :: text :: more =>
      let rec pairsOf : List String → Option (List (String × String))
        | [] => some []
        | d :: t :: rest => ((d, t) :: ·) <$> pairsOf rest
        | [_] => none
      let some rest := pairsOf more | IO.eprintln usage; return 2
      let .ok path ← fileOf selector? declName | return 2
      return ← replaceDeclarations path ((declName, text) :: rest).toArray body apply
  | ["remove", declName] =>
      let .ok path ← fileOf selector? declName | return 2
      return ← removeDeclaration path declName apply
  | ["unused"] =>
      -- Forked, not looped: an in-process loop retained one `Environment` per file and so died on
      -- the third, on `claimElaboration`'s bound.  This subcommand was unusable above two files.
      return ← forkPerFile (selector?.getD wholeRepository) (apply := apply) fun path =>
        #["unused-file", path] ++ (if apply then #["--apply"] else #[])
  | ["unused", warningSelector] =>
      let parsed ← match parseWarningSelector warningSelector with
        | .ok parsed => pure parsed
        | .error message => IO.eprintln message; return 2
      if apply then return ← transactionalWarningRefactor parsed
      return ← refactorSuggestedWarnings parsed false
  | ["unused-simp"] =>
      return ← forkPerFile (selector?.getD wholeRepository) (apply := apply) fun path =>
        #["unused-simp-file", path] ++ (if apply then #["--apply"] else #[])
  | ["rename-binder", declName, old, new] =>
      let .ok path ← fileOf selector? declName | return 2
      return ← renameBinder path declName old new class? apply
  | ["rename-objects-stage", path, stagePath] =>
      return ← renameObjectsStage path stagePath class? letters?
  | ["fold-abbrev-stage", path, stagePath, declName] =>
      return ← foldAbbrevStage path stagePath declName inst?
  | ["fold-abbrev", declName] =>
      return ← stagedGlob (selector?.getD wholeRepository) s!"`{declName}` folded in"
        (fun path stage => spawnSelf (#["fold-abbrev-stage", path, stage, declName] ++
          (match inst? with | some i => #["--inst", i] | none => #[]))) apply
  | ["rename-var-stage", path, stagePath, old, new] =>
      return ← renameVarStage path stagePath old new class?
  -- Same staging as `rename-objects`, and for the same reason: the `variable` line and every
  -- declaration under it are one rename, so they are swapped in together and built once.
  | ["rename-var", old, new] =>
      let childFlags := (match class? with | some c => #["--class", c] | none => #[])
      return ← stagedGlob (selector?.getD wholeRepository) s!"`{old}` renamed to `{new}`"
        (fun path stage => spawnSelf (#["rename-var-stage", path, stage, old, new] ++ childFlags))
        apply (mentioning := #[old])
  | ["open-qualify-stage", path, stagePath] => return ← openQualifyStage path stagePath
  -- Staged: a file's opens feed the namespaces other files open, so all are swapped in for one build.
  | ["open-qualify"] =>
      return ← stagedGlob (selector?.getD wholeRepository) "open tokens name the namespaces they open"
        (fun path stage => spawnSelf #["open-qualify-stage", path, stage]) apply (mentioning := #["open", "export"])
  -- A `variable` line and every declaration under it must be renamed together, so this is a STAGED
  -- glob (all files swapped in at once, one build) rather than a file-at-a-time fork.
  | ["rename-objects"] =>
      let childFlags := (match class? with | some c => #["--class", c] | none => #[]) ++
        (match letters? with | some l => #["--letters", l] | none => #[])
      return ← stagedGlob (selector?.getD wholeRepository) "capitalised object binders"
        (fun path stage => spawnSelf (#["rename-objects-stage", path, stage] ++ childFlags)) apply
  | _ => pure ()
  -- The argument-editing commands below share one elaboration of one file, so they are dispatched
  -- together rather than each opening it again (`inspect` is separate — see `inspectReport` — since
  -- it has no edit to verify and so is free to check every file the index names, not just this one).
  -- `M` — the module that DECLARES the name — is what the index answers; the fallbacks that match by
  -- name alone stand in when it cannot.
  let (mode, declName, binderName?, argIndex?) ← match args with
    | ["remove-arg", declName, index] =>
        pure (if syntaxMatch then "remove-live" else "remove", declName, none, index.toNat?)
    | ["remove-param", declName, binderName, index] =>
        pure ("parameter", declName, some binderName, index.toNat?)
    | _ => IO.eprintln usage; return 2
  let .ok sourcePath ← fileOf selector? declName | return 2
  let some moduleName ← okOr "" (← moduleNameOf? sourcePath) | return 2
  -- The declaring module, from the index.  Falling back to the edited file's own module is right
  -- for the common case — a call site in the file that declares it — and where it is wrong the
  -- `sitesNamed` fallbacks below match by name alone and still find the sites.
  let declModule ← match ← refreshedIndex? with
    | some dbPath => pure <| match (← Query.declaringModules dbPath declName)[0]? with
        | some (declaring, _) => declaring
        | none => moduleName
    | none => pure moduleName
  claimElaboration sourcePath
  let source ← IO.FS.readFile sourcePath
  initSearchPath (← findSysroot) (← targetSearchPath)
  let (inputCtx, env, frontend) ←
    match ← Elaborate.frontendOf sourcePath source (parseName moduleName) with
    | .ok result => pure result
    | .error e =>
        for msg in e.messages.toList do IO.eprintln (← msg.toString)
        return 1
  unless !frontend.commandState.messages.hasErrors do
    if mode != "remove" && mode != "remove-live" then
      for msg in frontend.commandState.messages.toList do IO.eprintln (← msg.toString)
      return 1
  let commands := frontend.commands
  let ileanPath := ileanPath moduleName
  let ilean ← Ilean.load ileanPath
  -- A use is a node the elaborator resolved to the CONSTANT `declName`, read from the info trees,
  -- never an identifier spelled like it: a local or binder named `R` is not the declaration `R`.
  if mode == "remove-live" && !env.contains (parseName declName) then
    IO.eprintln s!"`{declName}` is not a constant in scope in {sourcePath}; give its full name"
    return 2
  let mut sites := if mode == "remove-live" then #[] else
    usageSitesIn ilean.references declModule declName
  if sites.isEmpty && (mode == "remove" || mode == "remove-live") then
    let refs := Server.findModuleRefs inputCtx.fileMap
      frontend.commandState.infoState.trees.toArray (localVars := false)
    let (liveReferences, _) ← refs.toLspModuleRefs
    sites := usageSitesIn liveReferences declModule declName
    if sites.isEmpty then sites := sitesNamed liveReferences declName (·.usages)
  if let some token := token? then
    for command in frontend.commands do
      sites := sites ++ tokenSitesNamed inputCtx.fileMap token command
  IO.println s!"{declName}: {sites.size} resolved use(s) in {moduleName}; parsed {commands.size} command(s)"
  let some oneBased := argIndex? | IO.eprintln "argument index must be a positive integer"; return 2
  if oneBased == 0 then IO.eprintln "argument index is 1-based"; return 2
  let mut edits := #[]
  for site in sites do
    let result := editForSite inputCtx.fileMap site commands (oneBased - 1) source
    match result with
    | .error message =>
        -- `--syntax` is used on files mid-change, where an unapplied use (`h f`, `[f]`) is
        -- expected: report and carry on rather than abandoning the file.
        unless mode == "remove-live" do
          IO.eprintln message
          return 1
        IO.println s!"skipped: {message}"
    | .ok edit => edits := edits.push edit
  if mode == "parameter" then
    let some binderName := binderName? | IO.eprintln "missing binder name"; return 2
    let declInfo? := ilean.references.get? (.const declModule declName)
    let some definitionSite := declInfo?.bind (·.definition?) |>.map siteOf
      | IO.eprintln "declaration definition is absent from this module's semantic references"
        return 1
    match declarationBinderEdit source inputCtx.fileMap definitionSite commands binderName with
    | .error message => IO.eprintln message; return 1
    | .ok edit => edits := edits.push edit
  -- Two records of one use give the same edit twice, and `applyEdits` splices by the ORIGINAL
  -- offsets, so a second copy cut text the first had already moved (`(cost tc) : dT` lost 9 bytes).
  -- Identical edits collapse; overlapping ones (an argument inside another call) are refused, since
  -- a re-run would remove a second argument from the calls already edited.
  let (kept, overlapping) := independentEdits edits
  if overlapping > 0 then
    IO.eprintln s!"refusing: {overlapping} edit(s) overlap another (a call of `{declName}` inside \
      the argument being edited); edit those calls by hand first"
    return 1
  edits := kept
  if mode == "parameter" then
    let some binderName := binderName? | IO.eprintln "missing binder name"; return 2
    let warningNeedle := s!"unused variable `{binderName}`"
    let mut hasUnusedWarning := false
    for msg in frontend.commandState.messages.toList do
      if (toString (← msg.data.format)).contains warningNeedle then hasUnusedWarning := true
    -- Lean counts a parameter as used when the declaration only hands it on to its own recursive
    -- calls; those calls are among `sites`, so the file without the binder and without those
    -- arguments still elaborating is what says no other use was left.
    unless hasUnusedWarning do
      unless (← elaborationErrors env sourcePath (applyEdits source edits)).isEmpty do
        IO.eprintln s!"refusing: `{binderName}` is used beyond being passed on to `{declName}` itself"
        return 1
  -- `insert-call-arg` produces a zero-width edit, which spans no text to report as removed; the
  -- preview is the only thing the caller sees before `--apply`, so it must name the real operation.
  for edit in edits do
    if edit.start == edit.stop then
      IO.println s!"line {edit.line}: insert {repr edit.replacement}"
    else
      IO.println s!"line {edit.line}: remove {repr (String.Pos.Raw.extract source edit.start edit.stop)}"
  if apply && mode == "parameter" then
    -- the signature changes, so the callers in other files (taken first with `remove-arg --in`)
    -- are held to it by the build
    return ← gatedWrite sourcePath source (applyEdits source edits) s!"removing `{binderName?.getD ""}` from `{declName}`"
  if apply then
    IO.FS.writeFile sourcePath (applyEdits source edits)
    IO.println s!"applied {edits.size} edit(s) to {sourcePath}"
  else
    IO.println "preview only; pass --apply to write"
  return 0

end LeanRefactor

-- What `lean` itself does: an imported `initialize` (a user attribute such as `[diag_bridge]`) must
-- run, or a file using it fails to elaborate here while it builds fine.
public unsafe def main (args : List String) : IO UInt32 := do
  enableInitializersExecution
  -- A command's failure (an unbuilt module a strict refresh refuses, an unreachable server) is its
  -- named stop with exit 1, not the runtime's "uncaught exception".
  try LeanRefactor.main args
  catch e =>
    IO.eprintln s!"{args.headD "lean-refactor"} stopped: {e}"
    return 1
