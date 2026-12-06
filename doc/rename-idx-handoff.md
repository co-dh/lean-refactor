# rename-idx handoff (branch lr-rename-idx, 945078b on 587c8d1)

## Done
- `claimElaboration` (LeanRefactor.lean ~698) appends one line per elaboration to `$LEAN_REFACTOR_ELAB_LOG`,
  summed across forked `rename-file` children (gate counter). Built green.

## Measured (copy /data/tmp/RENAME-IDX/md of rel/.claude/worktrees/mathlib-dedup @ d54b801 + M Rel/Core/Rel.lean)
- Elaborating preview `rename Rel.Core.Rel.inter Rel.Core.Rel.meet --uses-only`: wall 2:39, user 1678 s, peak 2.7 GB,
  exit 1 (log /data/tmp/job/ridx-base.log; perf /data/tmp/perf/time-1206-160017-3.data: 71% libleanshared,
  replace_rec_fn on top).
- Empty-selection rename (parent alone): wall 57.6 s, exit 1. The parent's freshen does real work:
  `lake build --no-build` reports RelRun:shared, Rel.HyloSpec out of date; index refresh re-extracts 104 modules and
  all 104 `syntax-rows` children fail "cannot import X's dependencies"; then it runs
  `lake build +Rel.Programs.ListFix +Rel.Programs.Aop.A6_TreeTip`. Rel.RepTreeMapSound fails to build.
- So the project is NOT up to date: the <10 s and perf gates are blocked by project state before any provider runs.

## Part 1: the index lacks what spelling needs
renameEdits/spellingFor read off ScannedFile (LeanRefactor.lean ScannedFile ~1048, spellingFor ~1274,
renameEdits ~1404, renameReferences ~1523 = hook at its `scanFile` call). Missing from index and .ilean:
- per-command scope: currNamespace, OpenDecl list, options (hygiene) — `commandCtxAt?` (Elaborate.lean 211);
- positions + resolutions of unrecorded identifiers (`unrecordedIdents`, Elaborate.lean 254);
- local-context user names at each site (`termInfos` 1058; .ilean drops `.fvar`);
- macro-expansion locals (`shadowedAtExpansion`, only when hygiene off);
- pattern ranges (`patternRanges`, only for --patterns-only/--terms-only);
- ident Names in syntax_node (only kind/b0/b1; atom text = source slice);
- the non-project constant universe: decl_info covers 432 project modules only; protected flags, aliases (export),
  private names, reserved names (`f.eq_1`) needed by `ResolveName.resolveGlobalName`;
- token table (`Parser.getTokenTable`, used by `siteIdent?`).

## Design (advisor-endorsed) for the next agent
- New groups from `SyntaxRows.ofFile` (SyntaxRows.lean 242; raise `Db.childGroupCount`, add to schema Db.lean 178-251
  and `deletePartitionsSql` Index.lean 132, stage in Index.refresh 242-326):
  rn_scope(module, id, parent, b0, b1, ns, opens json, options json); rn_site(module, b0, unrec, resolved json,
  locals json); rn_env(module, what const|alias|token, name, last, info, prot, avail scope id); rn_closure(module, dep).
- Foreign (Mathlib/core) rn_env rows read once per olean hash via `readModuleData` (pattern: OleanRows.ofModules 226,
  SyntaxRows.importedNamespacesUnsafe 155): constants, protectedExt, aliasExtension, parserExtension `.token`.
- Provider (new LeanRefactor/SiteIndex.lean) rebuilds a ScannedFile: commands from syntax_node + source (idents via
  `Syntax.decodeNameLit`), references from .ilean + fake `.fvar` at recorded locals, trees as synthetic
  commandCtx/TermInfo nodes, env = `mkEmptyEnvironment` + setMainModule + every constant whose LAST component is in
  {old, new, site texts} (exact for resolvedAt: prefix-level hits are projections, filtered).
- Hook: in renameReferences use the provider iff !apply ∧ inPattern?.isNone ∧ builtFromSource path ∧ rows present
  ∧ no hygiene-off scope; else elaborate with a one-line stderr reason. Force switch: env LEAN_REFACTOR_FORCE_ELAB.
- Gate test on /data/tmp/RCA-RENAME/repro (core-only): ELAB_LOG lines 0 up to date, 1 after touching one file;
  diff preview stdout with and without LEAN_REFACTOR_FORCE_ELAB.
