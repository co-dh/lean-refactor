# lean-refactor

Conservative, semantic refactoring for Lean 4 repositories. It renames declarations, modules, files
and notation tokens; finds and collapses duplicated source; and answers what a built repository
contains. A **notation token** is the symbol a `notation` or `infixl` command introduces — `≫`, `⊆ₛ`
— as the source literally writes it; it is not a declaration, so nothing in the index knows it by
name.

Every command previews. `--apply` is the one flag that writes; it may sit anywhere in the argument
list. An applied repository-wide edit is verified by a build and restored if that build fails.

Edits come from Lean's own data — `.ilean` reference data says which occurrence is semantically the
declaration, the elaborated syntax tree says its exact range — so an edit the tool cannot establish
is refused rather than guessed at. There is no text-search fallback.

## Build and run

```sh
lake build                                   # once, in this repository
cd /path/to/target-repo
lake build                                   # produces the .ilean data the tool reads
/path/to/lean-refactor/scripts/lean-refactor rename Foo.old new_name
```

Run from the target repository root. The target and this tool must be on the same Lean toolchain.

A nested lake package (one with its own lakefile and `.lake`, such as `sub/` with `require parent from ".."`)
is a target of its own: `lean-refactor -C sub <op> …` runs there, as `git -C` does, so it reads
`sub`'s `.ilean`s and the verify step builds `sub`'s default targets; its index rows still live in the ONE
database at the repository root (the outermost lakefile below the git top level), and a query from `sub`
gets its source paths relative to `sub`. Run from the parent, a
selection never takes a file of a nested package (its imports resolve through `sub/.lake`, not the parent's):
the run skips it and names `-C sub` for it. Every build the tool starts runs under `cap` (found on PATH), whose limit
is `CAP_MEM_MB` from the environment (default 12288): a package that needs more says so on the command line,
`CAP_MEM_MB=20480 lean-refactor -C sub …`.

## Commands

`lean-refactor -h`, inserted verbatim by `scripts/sync-readme` — run it after changing the usage
text so the two cannot drift apart.

<!-- usage:begin -->

```text
usage: lean-refactor command [args] [--in g] [--apply]

  --apply writes the edit; without it a command only previews.  A repository-wide edit is
  verified by a build and restored if that build fails.
  --keep  ... leaves it written when that build fails, for the failures a human has to fix.

  --in g  which files to work on: one path, a glob, or a comma-list where a leading ! subtracts
          'Lib/Basic.lean' | 'Lib/*.lean' | 'Lib/*.lean,!Lib/Slow.lean'
          Default: the file the index says declares d; every file the index recorded a use of
          d in for inspect; every file the index records a reference to d in for the commands
          that rewrite d's uses (rename, collapse, notate, infix, unwrap, insert-arg); the whole
          repository for the other sweeps (unused, unused-simp, modularize, coerce).

  d  declaration, full name      r  replacement      n  index, counting from 1
  tok  a notation token: the symbol a `notation`/`infixl` command introduces, as the source
       literally writes it — `≫`, `⊆ₛ`.  Not a declaration, so the index has no row for it.

query
  index [--full] [-K k=v]                 bring the index up to date: changed modules only, every package;
                                          fails naming each module edited since its last build
  serve [--stop]                          start or stop the DuckDB Quack server for the repository index
  uses d                                  modules that use d
  stmt frag                               signatures of declarations whose name has frag in it
  dup [--min-nodes n]                     repeated source subtrees
    --same-statement                      ... declarations stating the same thing, however proved
    --same-proof                          ... declarations whose proof term has the same shape
  inspect d                               call sites of d
  graph [out.html]                        the dependency graph as one page (default refactor-graph.html)
  halstead db m...                        n₁ n₂ N₁ N₂ V E per declaration of module m, from db (TSV; a total row per module)
  halstead-diff nA dA nB dB m... [--only-b m...]  the same for two indexes, as markdown

rename
  rename (old r)...                       old is a declaration, a module, a .lean file, or a notation token
    --uses-only                           write r where old is used, but not where it is declared
    --terms-only                          ... only the uses in a term: a match/fun/let pattern keeps old
    --patterns-only                       ... only the uses in such a pattern
    --no-index                            find the files by elaborating them, not from the index
  rename-binder d old new                 rename one bound variable of d, in its signature and its proof
  rename-var old new                      rename a variable-bound binder, and its uses, repository-wide
  open-qualify                            write each open/export namespace token that names several namespaces as
                                            one token per namespace, each spelled to name it alone (_root_. if need be)
  rename-objects                          capitalise every binder that is an object of a category
    --class C                             ... which is the type C has an instance for (default Cat)
    --letters s                           ... only these binder letters (default abcd, the object letters)
  fold-abbrev d                           write the abbreviation d wherever a type is an instance of its body
    --inst "d a"                            ... only types defeq to this application, elaborated where each type sits
  infix d token                           give d the infix notation token
  notate d --form f                       write every application of d as f; $0, $1, ... are its explicit arguments
  unwrap d                                d's Except/Option result became plain: let x ← d a to :=, (← d a) to (d a),
                                            let some r := d a | alt to let r := d a, d a = .ok r (some, pure) to d a = r,
                                            match d a with | .ok p (some p) to | p, its .error/none arms dropped;
                                            where Except/Option is still expected, d a to pure (d a)
  coerce (A B f)...                       a type changed: where a term e of type A meets the expected type B, write
                                            e.f when f is A.f, else (f e), at the sites the elaborator coerces through a temporary
                                            Coe A B; module after module in import order, other errors reported with file:line
  uncoerce (A B f)...                     a type changed back: drop the conversion f : A → B where its argument is
                                            already a B, or where an A is expected again (f x to x), and f (g y) to y for a listed
                                            g : B → A when simp proves it; the sites from the elaborator, as for coerce
  retype A B                              a type changed: where a variable whose binder writes A meets an expected B, write B in
                                            that binder (splitting its group), and B for a written result type A whose body is a B;
                                            to a fixed point in each file, files in import order as for coerce; what is left is reported
    --convert g                             ... and write (g x) where a retyped x : B is used as an A

move
  move d dest                             dest is another .lean file, or a declaration or section to sit before
    --into ns                             ... into namespace ns
    --omit binders                        ... omitting binders

replace
  collapse d r                            replace duplicate d by its survivor r
    --drop-arg n                          ... dropping argument n at every call
  replace (d text)...                     replace each d entirely, in one file and one build
    --body                                ... replace only the body of d
  remove d                                remove d

arguments
  remove-arg d n                          remove argument n at every call of d
    --syntax                              read calls off this file's elaboration, not the built .ilean
    --token tok                           also match calls written as the notation tok
  insert-arg d n term                     insert term before argument n of every application of d, ⟨…⟩ included;
                                            a pattern gets _; a parameter with a default leaves the terms that omit it alone;
                                            refuses a file that does not elaborate, or a pattern the edit would not reach
  remove-param d binder n                 remove a parameter that is unused, or only passed on to d itself

cleanup
  unused [f:line:col]                     remove unused binders
  unused-simp                             remove unused `simp` arguments
  modularize                              convert to the Lean module system
  remove-import (module import)...        delete each named import, found by the header parser
  remove-import file                      ... the pairs read from a file
  move-decl dest d...                     move each d into the new module dest, reopening its scopes
  move-decl file                          ... the (dest d) pairs read from a file
```

<!-- usage:end -->

A command takes the thing it edits and works the rest out: the index says which file declares a
declaration, and whether a name is a declaration, a module, a file or a notation token. The decision
is printed before any edit. A name that is both a module and a declaration is refused rather than
guessed — write the module as its path to say which you meant.

`--in` is the only file selector, and it only narrows.

## DuckDB index

`index` writes the derived cache at `.lake/build/refactor-index.duckdb`, owned by one detached
DuckDB Quack server (`quack`/`httpfs` extensions; set `LEAN_REFACTOR_DUCKDB` if the binary is not
`duckdb`). It is safe to delete after `lean-refactor serve --stop`: the next `index` recreates it.
Positions in `decl_range` and `use_site` are zero-based UTF-16 LSP positions; `syntax_node.b0` and
`b1` are byte offsets into the source file. The DDL is `LeanRefactor.Db.schemaSql`.

The server is started on demand and records `port token pid` in `.lake/build/refactor-index.duckdb.quack`
(mode `0600`); `lean-refactor serve [--stop]` starts or stops it explicitly. Every refresh writes in
place inside one transaction per package, so concurrent readers see the previous committed index via
snapshot isolation until commit, while concurrent `index` runs queue on `.lake/build/refactor-index.duckdb.lock`.

**From a Claude Code sandbox.** A sandboxed command has a private network namespace, so the server (started outside)
is not reachable on `localhost`; Quack has no unix-socket transport and ignores `http_proxy`, and the sandbox blocks
creating unix sockets.  The client therefore probes the port first and, when nothing answers and `http_proxy` is set,
starts a `socat` relay on a loopback port that tunnels `localhost:<port>` through the sandbox's HTTP proxy
(`CONNECT`), for `lean-refactor` itself and, via `lean-refactor relay`, for `idx-sql`.  It needs one setting, in the
Claude Code user settings: `{"sandbox": {"network": {"allowedDomains": ["localhost"]}}}` (every host-localhost port
becomes reachable to proxied commands); without it the proxy answers 403 and the command fails naming that entry.
`scripts/test-quack-relay.sh` tests the tunnel against a fake proxy.

A server is started only in the host pid namespace (`/proc/self/ns/pid` is `pid:[4026531836]`, the kernel's fixed
inode for it): a sandboxed command's processes die with it, so a server it started would leave a `.quack` no later
command can use.  Outside it, with no server that answers, the command fails naming the one to run on the host —
`<dir>/idx-sql --no-refresh --db <db> "select 1"`, `<dir>` being where `lean-refactor`/`idx-sql` was invoked from,
run alone so `sandbox.excludedCommands` matches it.  A `.quack` whose port answers neither directly nor through the
proxy (its `CONNECT` answered 5xx, measured `502 Bad Gateway`) is reported as a stale server file; only a 4xx
(`403`, `X-Proxy-Error: blocked-by-allowlist`) blames allowedDomains.  `scripts/test-quack-sandbox.sh` tests both.

The database stays up to date by itself: every command that reads it first runs the same freshness check
as `index`, over every package of the repository (root and nested), because a query reads all their rows.
Per package it compares each module's artefact hashes (`<M>.ilean.hash`, `<M>.olean*.hash`) with the
`module.ilean_hash`/`olean_hash` recorded at extraction, and re-extracts only the modules that differ, are
new, or are gone. A package with no changed module costs hash-file reads and one `select`; a changed one is
refreshed in-process when it is the current package, otherwise by a child of the tool under `lake env` in
that package, because its modules import through its own search path; `-K key=value` (repeatable) goes to
that `lake`. A module whose SOURCE changed since its last build (Lake's `<M>.trace` records the source hash it
compiled) has unchanged artefacts and so stale rows: it is named with the `lake -d <pkg> build …` that fixes
it, and the command fails — a query exits nonzero, a rename falls back to per-file elaboration — rather than
answering from those rows. So does a package with indexed rows but no build directory.

A reader that bypasses the tool queries through the Quack server (`./scripts/idx-sql "<sql>"`, or
`./scripts/idx-sql --list "<sql>"`; opening `.lake/build/refactor-index.duckdb` directly while the
server holds it hits DuckDB's file lock) and runs `lean-refactor index` first: on an unchanged
repository it re-extracts nothing and returns in well under a second. `module.source` stays
root-relative (`sub/Sub/X.lean`); `--full` re-extracts every module in place and runs only from the
root. A database found under a nested package is left from an older version of the tool: every run
that refreshes the index names it on stderr as stale, and it can be deleted.

The nine tables below are the whole readable schema. (Two more, `syntax_node_in` and
`decl_stmt_in`, exist only inside a refresh: it fills them, interns their names into IDs, and empties
them again.) **Bold** columns form the primary key; `use_site` and `dep` have none — they are fact
tables, and the same pair legitimately occurs many times.

Every row is owned by exactly one module — the one whose artefact produced it — so refreshing a
module is `delete where module = 'M'` and re-insert, with no cross-module invalidation.

```mermaid
erDiagram
  module ||--o{ decl_info : declares
  module ||--o{ decl_range : declares
  module ||--o{ use_site : contains
  module ||--o{ dep : owns
  module ||--o{ syntax_node : "parses to"
  module ||--o{ import_edge : imports
  syntax_kind ||--o{ syntax_node : types
  decl_info ||--|| decl_range : "says vs sits"
  decl_info ||--o{ use_site : "occurs at"
  decl_info ||--o{ dep : "names or is named"

  module {
    text name PK
    integer id UK "what syntax_node stores"
    text source "path"
  }
  decl_info {
    text name PK "mangled if private"
    text module PK
    text user_name "de-mangled"
    text stmt "signature as written"
    bigint stmt_key "same statement"
    bigint skel "same proof shape"
  }
  decl_range {
    text name PK
    text module PK
    int sl1 "line of the name token"
  }
  use_site {
    text name FK "the declaration referred to"
    text use_module FK "where the occurrence is"
    int is_definition "1 = binding site"
  }
  dep {
    text src FK "names dst"
    text dst FK
    int in_type "1 = in src statement"
  }
  syntax_node {
    int module "module.id"
    int id "preorder index"
    int kind FK "syntax_kind.id"
    bigint hash "the dup key"
  }
  syntax_kind {
    integer id PK
    text name UK "Lean.Parser…"
  }
  import_edge {
    text src PK "importing module"
    text dst PK "imported module"
  }
```


`decl_range` and `decl_info` share a key, one row each per declaration — where it sits on one side,
what it says on the other. The `FK` marks are conventions, not constraints: DuckDB enforces none
here, and `dep.dst` deliberately dangles for every constant that lives in Lean core rather than in
this repository — a dangling target is a true fact about the dependency, not a defect.

### `meta` — schema metadata

| Column    | Type | Meaning        | Example          |
| --------- | ---- | -------------- | ---------------- |
| **`key`** | text | Metadata name. | `schema_version` |
| `value`   | text | Its value.     | `8`              |

### `module` — one row per indexed module

| Column       | Type    | Meaning                                                      | Example                |
| ------------ | ------- | ------------------------------------------------------------ | ---------------------- |
| `id`         | integer | Stable internal ID; `syntax_node` stores this, not the name. | `1`                    |
| **`name`**   | text    | Lean module name.                                            | `AOP.A6_1_Digits`      |
| `source`     | text    | Repository-relative source path.                             | `AOP/A6_1_Digits.lean` |
| `ilean_hash` | text    | Hash of the module's `.ilean`, for detecting stale rows.     | `52deb1f0…`            |
| `olean_hash` | text    | Hash of its `.olean`, likewise.                              | `872f1ebc…`            |

`id` is assigned from `max(id) + 1`, never from internal row IDs.

### `syntax_kind` — interned parser node kinds

| Column   | Type    | Meaning                   | Example                         |
| -------- | ------- | ------------------------- | ------------------------------- |
| **`id`** | integer | Interned ID.              | `1`                             |
| `name`   | text    | Lean syntax kind, unique. | `Lean.Parser.Command.namespace` |

434 kinds against 4.15 M nodes; interning them saved 42 MB of repeated `Lean.Parser.…`.

### `decl_range` — where each declaration sits

| Column       | Type | Meaning                              | Example                             |
| ------------ | ---- | ------------------------------------ | ----------------------------------- |
| **`name`**   | text | Declaration name.                    | `Freyd.effective_of_quotient_cover` |
| **`module`** | text | Declaring module.                    | `Freyd.S1_95`                       |
| `l1`         | int  | Start line of the whole declaration. | `53`                                |
| `c1`         | int  | Start column of it.                  | `0`                                 |
| `l2`         | int  | End line of it.                      | `67`                                |
| `c2`         | int  | End column of it.                    | `53`                                |
| `sl1`        | int  | Start line of its name token.        | `61`                                |
| `sc1`        | int  | Start column of its name token.      | `15`                                |
| `sl2`        | int  | End line of its name token.          | `61`                                |
| `sc2`        | int  | End column of its name token.        | `42`                                |

### `decl_info` — what each declaration is and says

| Column       | Type | Meaning                                            | Example                            |
| ------------ | ---- | -------------------------------------------------- | ---------------------------------- |
| **`name`**   | text | Compiler name, mangled if private.                 | `_private.S1_95.0.Freyd.mono_comp` |
| `user_name`  | text | De-mangled name — what a person writes.            | `Freyd.mono_comp`                  |
| **`module`** | text | Declaring module.                                  | `Freyd.S1_95`                      |
| `kind`       | text | `thm`, `def`, `axiom`, `ind`, or `opaque`.         | `thm`                              |
| `internal`   | int  | `1` for a compiler-written name (`eq_1`, `injEq`). | `0`                                |
| `stmt`       | text   | The signature as the source spells it.             | `{X Y Z : 𝒞} {m : X ⟶ Y} …`        |
| `stmt_key`   | bigint | Hash of the normalised statement.                  | `4220617423569220`                 |
| `skel`       | bigint | Hash of the proof term's shape.                    | `1874455213056551`                 |
| `skel_size`  | int  | Distinct nodes in that shape.                      | `312`                              |

Query `user_name`: a private copy re-proving a public lemma is invisible under its mangled `name`.

`stmt_key` and `skel` are the two duplicate keys, each finding what the other cannot. Equal
`stmt_key` means the same statement up to binder and universe renaming — the same fact however it was
proved, which no source or dependency comparison can see, since two independent proofs share neither.
Equal `skel` means the proof term has the same application tree and calls the same constants, with
names, literals and universes blanked — a proof copied and adapted to a different statement, which
the statement key misses by construction. `dup` reports both, and neither is the source-text key it
reports by default.

### `use_site` — every recorded occurrence

| Column          | Type | Meaning                                            | Example               |
| --------------- | ---- | -------------------------------------------------- | --------------------- |
| `name`          | text | The declaration referred to.                       | `Freyd.Subobject.arr` |
| `decl_module`   | text | The module that declares it.                       | `Freyd.S1_51`         |
| `use_module`    | text | The module the occurrence is in.                   | `Freyd.S1_51`         |
| `l1`            | int  | Start line of the occurrence.                      | `29`                  |
| `c1`            | int  | Start column of it.                                | `2`                   |
| `l2`            | int  | End line of it.                                    | `29`                  |
| `c2`            | int  | End column of it.                                  | `5`                   |
| `parent`        | text | The enclosing declaration, empty at command level. | `Freyd.Subobject.le`  |
| `is_definition` | int  | `1` for the binding site, `0` for a use.           | `1`                   |

Indexed on `name`.

### `dep` — which declaration names which, and in what face

| Column     | Type | Meaning                                  | Example                    |
| ---------- | ---- | ---------------------------------------- | -------------------------- |
| `src`      | text | The declaration that has the dependency. | `Freyd.Subobject.IsEntire` |
| `dst`      | text | The declaration it names.                | `Freyd.Subobject.arr`      |
| `module`   | text | The module `src` belongs to.             | `Freyd.S1_51`              |
| `in_type`  | int  | `1` if named in `src`'s statement.       | `0`                        |
| `in_value` | int  | `1` if named in `src`'s body.            | `1`                        |

The two faces decide what an edit must do: a private constant in a public *statement* is illegal
where the same constant in the *proof* is fine. One row per pair, both flags set if named in both.
Indexed on `dst`.

### `import_edge` — the import graph

| Column    | Type | Meaning               | Example       |
| --------- | ---- | --------------------- | ------------- |
| **`src`** | text | The importing module. | `Freyd.S1_49` |
| **`dst`** | text | A module it imports.  | `Freyd.S1_45` |

Direct edges only, taken from the header each `.olean` was compiled with. This is what decides
whether one declaration can SEE another, which `dep` cannot answer: `dep` records what a module
*used*, and a module can see far more than it used. `dup` walks it to name the member of a duplicate
group the others can collapse onto.

### `syntax_node` — the command syntax tree, flattened

| Column       | Type | Meaning                                                        | Example              |
| ------------ | ---- | -------------------------------------------------------------- | -------------------- |
| `module`     | int    | `module.id`.                                                   | `1`                  |
| `id`         | int    | Preorder index in the module; a subtree is a contiguous range. | `0`                  |
| `parent`     | int    | Enclosing node's `id`, `-1` for a root command.                | `-1`                 |
| `kind`       | int    | `syntax_kind.id`.                                              | `1`                  |
| `b0`         | int    | Start byte offset in the source file.                          | `1572`               |
| `b1`         | int    | End byte offset; a token's text is `source[b0:b1]`.            | `1605`               |
| `hash`       | bigint | Subtree hash, identifiers blanked — the `dup` key.             | `422061742356922016` |
| `nodes`      | int    | Subtree size in nodes.                                         | `3`                  |

Columnar storage clusters by module insertion order; `hash` has no index, since the clone query
also filters on `nodes` and scans either way.

### `src_ref`, `open_ns` and the `module_need` view — what a module needs imported

`src_ref(module, name, dst)` is every constant a module's elaboration names in its info trees, with
the module `dst` declaring it — a superset of `dep`, which misses what `#eval`, `#check` or `#guard`
names. `open_ns(module, ns, dst)` is every namespace an `open` put in force (resolved by Lean, read
from `ContextInfo.openDecls`), once per module `dst` declaring it. Both come from the `syntax-rows`
child, which already elaborates the file.

`module_need(src, dst, kind, grp)` is a view over them, `dep` and `syntax_node`: `kind` is `const`,
`syntax`, `eval` or `open`, and `grp` is NULL except for `open`, where it names the namespace and any
one row of the group suffices. It is a view (measured ~0.05 s on rel in DuckDB), so it is never stale.

### Queries

What the tool asks the index, and what a person usefully asks it beyond the commands. Every one runs
through the Quack server with `./scripts/idx-sql "<sql>"` (printing JSON; pass `--list` for TSV/list
output, or stop the server with `lean-refactor serve --stop` before opening `.lake/build/refactor-index.duckdb`
directly).

```sql
-- Where is it declared, and on what line?  (`stmt` does this, plus the signature.)
select m.source, r.sl1 + 1 from decl_info i
  join module m on m.name = i.module
  join decl_range r on r.name = i.name and r.module = i.module
 where i.user_name = 'Ns.foo';

-- Every call site, with the declaration it sits in.  (`uses` aggregates this per module.)
select m.source, u.l1 + 1, u.parent from use_site u
  join module m on m.name = u.use_module
 where u.name = 'Ns.foo' and u.is_definition = 0;

-- Duplicates by statement, with their group size.  (`dup --same-statement` reports this, and adds
-- which member the others can collapse onto.)
select stmt_key, count(*) n, group_concat(user_name, '  ~  ') from decl_info
 where internal = 0 group by stmt_key having n > 1 order by n desc;

-- Name collisions: one user-facing name declared in two modules.  Renaming one is the fix, and
-- grep cannot find these — a private copy's stored `name` is mangled.
select user_name, group_concat(module, ', ') from decl_info
 where internal = 0 group by user_name having count(distinct module) > 1;

-- Dead theorems: nothing depends on them and nothing names them.
select i.user_name, i.module from decl_info i
 where i.internal = 0 and i.kind = 'thm'
   and not exists (select 1 from dep d where d.dst = i.name)
   and not exists (select 1 from use_site u where u.name = i.name and u.is_definition = 0);

-- What a module actually publishes: its declarations that something outside depends on.
select distinct d.dst from dep d join decl_info i on i.name = d.dst
 where i.module = 'Ns.Mod' and d.module != i.module;

-- A private constant named in a PUBLIC declaration's statement — illegal under the module system,
-- and the list of `private`s that have to go before `modularize` can run.  A private in a proof is
-- fine, which is why this filters on `in_type`.
select d.src, d.dst from dep d
  join decl_info i on i.name = d.src and i.module = d.module
 where d.in_type = 1 and d.dst ilike '\_private%' escape '\'
   and i.name not ilike '\_private%' escape '\' and i.internal = 0;

-- Dependents that reach a declaration WITHOUT naming it: notation and macro expansion.  No edit is
-- needed there, but a rename can still break them.  (`uses` reports this line.)
select distinct module from dep where dst = 'Ns.foo'
except select distinct use_module from use_site where name = 'Ns.foo' and is_definition = 0;

-- Fan-in: the declarations most modules depend on, so the ones a rename costs most to get wrong.
select dst, count(distinct module) m from dep group by dst order by m desc limit 20;

-- Where the source volume is, in syntax nodes rather than lines.
select m.source, count(*) n from syntax_node s join module m on m.id = s.module
 group by m.source order by n desc limit 20;
```

## The dependency graph

```sh
lean-refactor graph                  # writes refactor-graph.html; open it directly
```

One self-contained page — the data is inlined, so there is no server to run and nothing to keep in
step with it. It draws every declaration the source wrote and every dependency between them, grouped
by directory, with three overview levels to drill through and a search over names and signatures.
Declarations nothing depends on are as visible as the ones everything does.

Declarations named by more than 100 others are left out with their edges: composition, equality and
the like are named by nearly everything, so drawn they bury every other edge. The page says how many
it dropped.

Three optional scripts add visual structure, each writing a TSV the page picks up beside itself on
the next run. The node and edge selection is not theirs and not the page's either: it is two views
in the index, `graph_node` and `graph_edge`, which all four read, so all four draw the same graph:

```sh
scripts/svd-layout   # a reproducible layout seed, instead of a random one (numpy, scipy)
scripts/community    # Louvain communities, for the 'communities' level (networkx)
scripts/concept      # groups a declaration under the concept it is about (stdlib only)
```

They are extras: the page degrades to a random seed and fewer levels without them, and nothing in
`lake build` needs them.

## Driving it from an agent

Every command previews by default, says what it decided before writing, and refuses rather than
guesses — so the loop is: **ask** (`stmt` for signatures, `uses` for dependents), **preview** (check
the first line: which kind, which file), **apply**, **read the warnings** (leftover textual mentions
the info trees never recorded, and modules that depend through notation without naming anything).

- **Never grep for a declaration.** A private copy's real name is mangled (`_private.Mod.0.Foo`), so
  grep reports a name as unique when it is not. Use `stmt`, or query `decl_info.user_name`.
- **Pass a short replacement, not a qualified one**, or uses inside a file that already opened the
  namespace become `Ns.Ns.name`.
- **Do not name a file** unless the tool reports the name as ambiguous.
- **Batch renames of one kind.** Scanning is the whole cost of a sweep, so `rename a b c d` costs one
  pass where two commands cost two. Mixed kinds are refused.
- **Rebuild after reverting a source by hand**: until then every command names the module and refuses the index.
- **Rename modules that move together in ONE command** (`rename A.X B.X A.Y B.Y --apply`): the group is
  verified by one build, so intermediate states that would not build (an import cycle) do not matter, and
  missing target directories are created.
- **No output for minutes means a hung import**, not a slow one — usually orphaned
  `.olean.server`/`.olean.private` parts from a rolled-back build. The tool names the files to delete.
