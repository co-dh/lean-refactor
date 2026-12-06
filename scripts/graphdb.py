"""The dependency graph `lean-refactor graph` draws, read back out of the index.

The nodes, the edges and the hub cut are the index's own `graph_node` and `graph_edge` views, which
the page reads too — this module no longer defines any of them, it only turns them into the
index-aligned form `svd-layout`, `community` and `concept` all three want.

Run from the repository being indexed — the paths below are relative to it, as the tool's are.
"""
import json
import os
import subprocess

DB = '.lake/build/refactor-index.duckdb'
OUT = 'refactor-graph-%s.tsv'      # beside the page `lean-refactor graph` writes by default


def _query(db, sql):
    duckdb = os.environ.get('LEAN_REFACTOR_DUCKDB', 'duckdb')
    r = subprocess.run([duckdb, '-no-agent', '-readonly', '-json', db, '-c', sql],
                       capture_output=True, text=True)
    if r.returncode != 0:
        raise SystemExit(f'{duckdb} failed on {db}: {r.stderr.strip()}')
    return json.loads(r.stdout) if r.stdout.strip() else []


def group(source):
    """A declaration's group: the directory its file is in, as the viewer buckets it.

    Also spelled as `dirOf` in `viz.html`; a view to share one line of string-splitting would cost
    more than the two copies do.
    """
    return source.rsplit('/', 1)[0] if '/' in source else '(root)'


def graph(db=DB):
    """(names, sources, edges): index-aligned name and source path per node, edges as index pairs.

    Straight off the views: `graph_node` has already dropped the compiler's declarations and every
    hub, and fixed the order the indices below are handed out in.
    """
    if not os.path.exists(db):
        raise SystemExit(f'no {db} in {os.getcwd()} — run this from the repository being indexed, '
                         f'after `lean-refactor index`')
    rows = [(r['n'], r['s']) for r in _query(db, 'select n, s from graph_node')]
    eds = [(r['s'], r['t']) for r in _query(db, 'select s, t from graph_edge')]
    if not rows:
        raise SystemExit(f'{db} holds no declarations — run `lean-refactor index --full` first')
    idx, names, sources = {}, [], []
    for name, source in rows:
        idx[name] = len(names)
        names.append(name)
        sources.append(source)
    edges = [(idx[a], idx[b]) for a, b in eds if a in idx and b in idx]
    return names, sources, edges
