# handoff: index-backed rename step 2
- done: rename/collapse choose sites from rn_* rows (LeanRefactor/SiteIndex.lean); elaboration only in the final build check; --no-index and LEAN_REFACTOR_FORCE_ELAB select the elaborating oracle.
- real preview (collapse Rel.Core.Rel.union Max.max, 483 files): staging 111 s / 115 elaborations before, 20.4 s / 0 after; 10 s target NOT met.
- cost left: SyntaxQuery.nodesOfModule loads every syntax_node row of each file as JSON through one Quack server and rebuilds all commands; load only commands holding a site.
- test-unwrap and test-insert-ctor fail the same way on the base commit a258247.
