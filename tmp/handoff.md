# lr-idx-rename handoff (WIP, nothing builds yet)

Done
- Db.schemaVersion 15 -> 16 (source-hash row added).
- RenameRows: rn_site gets a `what = "source"` row per module (name column = hash of the text offsets index into).
- LeanRefactor/SiteIndex.lean written, NOT yet compiled and NOT yet in the lakefile/imports:
  `SiteIndex.load dbPath path moduleName source ilean renames : IO (Except String Scan)` rebuilds commands (Syntax from
  syntax_node), InfoTrees (commandCtx per rn_scope + TermInfo for locals/fvar rows), sparse Environment from rn_env closure
  query, unrecorded idents with resolved lists, patterns, shadowed names, isToken.
  Unverified guesses: column names of rn_env (what,name,info,prot,last,scope), rn_closure(module,dep), import_edge(src,dst),
  RenameRows.scopeOfFields / siteOfFields / ofNameCell names and return shapes, SyntaxRows.Node fields, Db.escaped.

Left
1. Make SiteIndex compile (check against RenameRows.lean / Db.lean / Index.lean rn_env staging).
2. ScannedFile (LeanRefactor.lean:1044): add `unrecorded : Array (Syntax × CommandContextInfo × List Name)`, `patterns`,
   `shadowed : NameSet`, `isToken`; scanFile fills them from the trees; renameEdits (1434, 1440, 1445), renameReferences
   (1556), spellingFor (1285, takes isToken) read them. Hook `scanFileFor` (index) into renameReferences 1547,
   renameDeclStage ~2602, collapseStage 2784. elaboratesCleanly (1568) stays as the apply-time check.
3. Oracle switch (env LEAN_REFACTOR_FORCE_ELAB), staleness/missing-row errors (done in load), tests, measurement
   on /data/tmp/lr-idx-md (baseline binary /data/tmp/lr-idx-base-bin, before-run log /data/tmp/lr-idx-elab-before.log,
   task output /tmp/claude-1000/-home-dh-repo-rel/b72ee745-c432-4bc3-a1c5-0e4cc317e445/tasks/b6s1tt1nd.output).
4. Unlock worktree: git worktree unlock /data/tmp/lr-idx-rename.
