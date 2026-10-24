#!/usr/bin/env python3
"""The SSA graphs of JIT regions, from a trace the `tracing` feature writes
(`LUNACY_JIT=ssa just trace`, working/lunacy.fxt). Only a run with
LUNACY_JIT=ssa builds regions' SSA. Each `ssa/rebuild` event starts a graph,
which the `ssa/node` and `ssa/inst` events after it fill (`ssa_rebuild`,
`ssa_node` and `ssa_inst` in tools/trace_sql.py). A region's graphs, one per
pass that rewrote it, are its rewrites in order.

    tools/ssa_graph.py list [--line L]                each graph: its region, pass, function and size
    tools/ssa_graph.py dump GRAPH [--group]           a graph as text
    tools/ssa_graph.py dot GRAPH                      a graph in graphviz's language
    tools/ssa_graph.py html REGION [-o FILE]          a page stepping through a region's graphs,
                                                      each laid out by graphviz
    tools/ssa_graph.py stats [--pass PASS]            every graph of a pass's instructions and their
                                                      uses and definitions, by kind
    tools/ssa_graph.py compare [--pass PASS]          each function's loads, stores and ops: in its
                                                      regions' last graphs (or PASS's), and as the
                                                      window planner planned its traces
    tools/ssa_graph.py phases [--top N]               how long building each region's SSA and each
                                                      cleanup round took, from the `ssa/construction`
                                                      spans, less the time spent tracing graphs

Each definition is named by its SSA value and its variable, as `v40:s3` (`r` a
vreg). `--group` puts each run of Phis, Incomings or Upsilons on one line and
counts long lists of uses, as the page does.

On the page, an instruction whose operation the node's graph before it lacked
is highlighted: values are renumbered by each pass, so only operations compare.

(in the devshell, for `trace_processor_shell` and `dot`; `just ssa-graph`)
"""
import argparse
import collections
import html
import json
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from trace_sql import connect  # noqa: E402

# Uses past this many are counted, not listed, when grouping.
MAX_USES = 8
# Phis, Incomings and Upsilons per line on the page.
PER_LINE = 6


def graphs(tp, where=''):
    return [row for row in tp.query(f"SELECT * FROM ssa_rebuild {where} ORDER BY graph")]


def load(tp, graph):
    """A graph's nodes, in order, each with its instructions in order. An instruction's
    definitions are (value, variable) and its uses values; an Upsilon also names the Phi it stores
    into."""
    nodes = {}
    for row in tp.query(f"SELECT * FROM ssa_node WHERE graph = {graph} ORDER BY node"):
        succs = [int(s) for s in (row.succs or '').split()]
        labels = ['' if label == '-' else label for label in (row.labels or '').split()]
        nodes[row.node] = {'kind': row.kind, 'block': row.block, 'start': row.start, 'end': row.end,
                           'idom': row.idom, 'succs': succs, 'labels': labels, 'leaves': bool(row.leaves), 'insts': []}
    for row in tp.query(f"SELECT * FROM ssa_inst WHERE graph = {graph} ORDER BY node, position"):
        defs = [re.fullmatch(r'(v\d+):(\S+)', d).groups() for d in (row.defs or '').split()]
        op = row.op or ''
        phi = re.fullmatch(r'upsilon \^(v\d+)', op)
        nodes[row.node]['insts'].append({'defs': defs, 'op': op, 'uses': (row.uses or '').split(), 'phi': phi and phi.group(1)})
    return nodes


# The ops that leave the region, observing every slot's memory.
LEAVING = {'thunk', 'exit', 'tripped', 'patchable_jump', 'ret', 'tail_call'}

# How values are named: a use by its value, a definition by its value and variable.
NAMING = (lambda value: value), (lambda d: f"{d[0]}:{d[1]}")


def preds(nodes):
    preds = collections.defaultdict(list)
    for node, n in nodes.items():
        for succ in n['succs']:
            preds[succ].append(node)
    return preds


def header(node, n):
    if n['kind'] == 'start':
        return f"n{node} start"
    if n['kind'] == 'entry':
        return f"n{node} entry of block {n['block']}"
    if n['kind'] == 'exit':
        return f"n{node} exit to block {n['block']}"
    if n['kind'] == 'edge':
        return f"n{node} edge n{n['start']} -> n{n['end']}"
    return f"n{node} block {n['block']} [{n['start']}..{n['end']})"


def key(n):
    """What names a node across a region's graphs."""
    return (n['kind'], n['block'], n['start'], n['end'])


def pseudo(op):
    """The kind of a pseudo-instruction that `--group` runs together, or None."""
    for kind in ('phi', 'incoming', 'upsilon'):
        if op.startswith(kind + ' '):
            return kind
    return None


def lines(n, naming, group):
    """A node's instructions as lines: (None, text, op) for each one, but with `group` (kind,
    items) for each run of one kind of pseudo-instruction, and long lists of uses counted."""
    name, defined = naming
    out, run, kind = [], [], None

    def flush():
        if run:
            out.append((kind, list(run)))
        run.clear()

    for inst in n['insts']:
        k = pseudo(inst['op']) if group else None
        if k:
            if k != kind:
                flush()
                kind = k
            run.append(f"{name(inst['uses'][0])}→^{name(inst['phi'])}" if k == 'upsilon' else defined(inst['defs'][0]))
            continue
        flush()
        kind = None
        defs = ' '.join(defined(d) for d in inst['defs'])
        op = f"upsilon ^{name(inst['phi'])}" if inst['phi'] else inst['op']
        uses = [name(use) for use in inst['uses']]
        shown = f"{len(uses)} values" if group and len(uses) > MAX_USES else ' '.join(uses)
        out.append((None, f"{defs}{' = ' if defs else ''}{op} ({shown})", inst['op']))
    flush()
    return out


def dump(nodes, naming, group):
    into = preds(nodes)
    text = []
    for node, n in nodes.items():
        p = ' '.join(f"n{x}" for x in into[node])
        s = ' '.join(f"n{x}:{label}" if label else f"n{x}" for x, label in zip(n['succs'], n['labels']))
        text.append(f"{header(node, n)} idom n{n['idom']} <- [{p}] -> [{s}]")
        for kind, *line in lines(n, naming, group):
            text.append(f"    {line[0]}" if kind is None else f"    {kind} {'  '.join(line[0])}")
    return '\n'.join(text)


def label(node, n, naming, new_ops):
    """A node's graphviz label: pseudo-instructions grouped, residuals one per line, an op the
    graph before lacked highlighted."""
    rows = [f'<TR><TD ALIGN="LEFT" BGCOLOR="#dde4ee"><B>{html.escape(header(node, n))}</B></TD></TR>']
    for kind, *line in lines(n, naming, True):
        if kind is not None:
            items = line[0]
            for i in range(0, len(items), PER_LINE):
                rows.append(f'<TR><TD ALIGN="LEFT"><FONT COLOR="#59636e">{html.escape(kind)} {html.escape("  ".join(items[i:i + PER_LINE]))}</FONT></TD></TR>')
            continue
        text, op = line
        colour = ' BGCOLOR="#fff1a8"' if new_ops[op] > 0 else ''
        new_ops[op] -= 1
        rows.append(f'<TR><TD ALIGN="LEFT"{colour}>{html.escape(text)}</TD></TR>')
    return '<<TABLE BORDER="0" CELLBORDER="0" CELLSPACING="0" CELLPADDING="2">' + ''.join(rows) + '</TABLE>>'


def dot(nodes, naming, before):
    """A graph in graphviz's language. `before` is the graph before it, or None."""
    ops_before = {key(n): collections.Counter(i['op'] for i in n['insts']) for n in before.values()} if before else {}
    text = ['digraph ssa {', '  node [shape=box fontname="monospace" fontsize=10 margin=0.05];',
            '  edge [color="#59636e"];']
    # A node that leaves the region and goes nowhere else is a side exit. It sits beside the node
    # branching to it, so the code going on stays one straight column.
    side = {node for node, n in nodes.items() if n['leaves'] and not n['succs']}
    for node, n in nodes.items():
        exits = [succ for succ in n['succs'] if succ in side]
        if exits and node not in side:
            text.append(f'  {{ rank=same; n{node}; {"; ".join(f"n{succ}" for succ in exits)} }}')
    for node, n in nodes.items():
        had = ops_before.get(key(n))
        new_ops = collections.Counter(i['op'] for i in n['insts'])
        if before is not None:
            new_ops.subtract(had or collections.Counter())
        else:
            new_ops = collections.Counter()
        border = ' color="#c8a400" penwidth=2' if before is not None and had is None else ''
        if n['leaves']:
            border = ' color="#cf222e" penwidth=2'
        group = '' if node in side else ' group=main'
        text.append(f'  n{node} [label={label(node, n, naming, new_ops)}{border}{group}];')
        for succ, edge in zip(n['succs'], n['labels']):
            attrs = ['style=dashed'] if n['kind'] in ('start', 'entry') else []
            if succ in side:
                attrs.append('constraint=false')
            if edge:
                attrs.append(f'label="{edge}" fontname="monospace" fontsize=9')
            text.append(f'  n{node} -> n{succ} [{" ".join(attrs)}];')
    text.append('}')
    return '\n'.join(text)


def svg(source):
    out = subprocess.run(['dot', '-Tsvg'], input=source.encode(), capture_output=True, check=True).stdout.decode()
    return out[out.index('<svg'):]


PAGE = """<!doctype html>
<html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>SSA region {region}</title>
<style>
:root {{ --bg: #ffffff; --fg: #1f2328; --muted: #59636e; --panel: #f6f8fa; --line: #d1d9e0; }}
@media (prefers-color-scheme: dark) {{ :root {{ --bg: #0d1117; --fg: #e6edf3; --muted: #9198a1; --panel: #151b23; --line: #3d444d; }} }}
body {{ margin: 0; background: var(--bg); color: var(--fg); font: 14px system-ui, sans-serif; }}
header {{ position: sticky; top: 0; background: var(--panel); border-bottom: 1px solid var(--line); padding: 10px 16px;
  display: flex; flex-wrap: wrap; gap: 12px; align-items: center; }}
input[type=range] {{ flex: 1; min-width: 160px; }}
button {{ font: inherit; padding: 2px 10px; }}
#info {{ color: var(--muted); font-family: monospace; }}
main {{ padding: 16px; overflow: auto; }}
main svg {{ background: #ffffff; border-radius: 4px; }}
</style></head><body>
<header>
  <strong>Region {region}</strong>
  <button id="prev" aria-label="Previous graph">&larr;</button>
  <input id="step" type="range" min="0" max="{last}" value="0" aria-label="Graph">
  <button id="next" aria-label="Next graph">&rarr;</button>
  <span id="info"></span>
</header>
<main id="graph"></main>
<script>
const graphs = {graphs};
const step = document.getElementById('step');
function show(i) {{
  step.value = i;
  const g = graphs[i];
  document.getElementById('info').textContent =
    `graph ${{g.graph}} · ${{g.pass}} · line ${{g.line}} · entry block ${{g.entry}} · ${{g.nodes}} nodes · ${{g.insts}} insts · ${{i + 1}}/${{graphs.length}}`;
  document.getElementById('graph').innerHTML = g.svg;
}}
step.addEventListener('input', () => show(+step.value));
document.getElementById('prev').onclick = () => show(Math.max(0, +step.value - 1));
document.getElementById('next').onclick = () => show(Math.min(graphs.length - 1, +step.value + 1));
document.addEventListener('keydown', e => {{
  if (e.key === 'ArrowLeft') document.getElementById('prev').click();
  if (e.key === 'ArrowRight') document.getElementById('next').click();
}});
show(0);
</script></body></html>
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--trace', default='working/lunacy.fxt')
    sub = parser.add_subparsers(dest='command', required=True)
    listing = sub.add_parser('list')
    listing.add_argument('--line', type=int)
    dumping = sub.add_parser('dump')
    dumping.add_argument('graph', type=int)
    dumping.add_argument('--group', action='store_true', help='one line per run of Phis, Incomings or Upsilons')
    sub.add_parser('dot').add_argument('graph', type=int)
    page = sub.add_parser('html')
    page.add_argument('region', type=int)
    page.add_argument('-o', '--output')
    sub.add_parser('stats').add_argument('--pass', dest='pass_', default='build')
    sub.add_parser('compare').add_argument('--pass', dest='pass_')
    sub.add_parser('phases').add_argument('--top', type=int, default=10)
    args = parser.parse_args()
    tp = connect(args.trace)
    if args.command == 'list':
        where = f"WHERE line = {args.line}" if args.line is not None else ''
        print(f"{'graph':>6} {'region':>6} {'pass':<10} {'line':>5} {'entry':>6} {'nodes':>6} {'insts':>6}")
        for g in graphs(tp, where):
            print(f"{g.graph:>6} {g.region:>6} {getattr(g, 'pass'):<10} {g.line:>5} {g.entry:>6} {g.nodes:>6} {g.insts:>6}")
    elif args.command == 'dump':
        print(dump(load(tp, args.graph), NAMING, args.group))
    elif args.command == 'dot':
        print(dot(load(tp, args.graph), NAMING, None))
    elif args.command == 'stats':
        # Every graph of the pass: its instructions and their uses, by kind.
        rows = tp.query(f"SELECT i.op, i.uses, i.defs FROM ssa_inst i JOIN ssa_rebuild r USING (graph) WHERE r.pass = '{args.pass_}'")
        kinds = collections.defaultdict(lambda: [0, 0, 0])
        for row in rows:
            op = row.op or ''
            kind = pseudo(op) or op.split('(')[0].split()[0]
            k = kinds[kind]
            k[0] += 1
            k[1] += len((row.uses or '').split())
            k[2] += len((row.defs or '').split())
        total = [sum(k[i] for k in kinds.values()) for i in range(3)]
        print(f"{'kind':<16} {'insts':>9} {'uses':>10} {'defs':>9}")
        for kind, (n, uses, defs) in sorted(kinds.items(), key=lambda item: -item[1][1] - item[1][0]):
            print(f"{kind:<16} {n:>9} {uses:>10} {defs:>9}")
        print(f"{'all':<16} {total[0]:>9} {total[1]:>10} {total[2]:>9}")
        regions = tp.query(f"SELECT COUNT(*) AS graphs, SUM(nodes) AS nodes FROM ssa_rebuild WHERE pass = '{args.pass_}'")
        for r in regions:
            print(f"{r.graphs} graphs, {r.nodes} nodes")
    elif args.command == 'compare':
        # The SSA: each region's last graph, or its graph of the pass. A window op or emitted op is
        # an op; loads and stores are the lifted ones.
        pick = f"WHERE pass = '{args.pass_}'" if args.pass_ else ''
        last = {}
        for g in graphs(tp, pick):
            last[g.region] = (g.graph, g.line)
        ssa = collections.defaultdict(lambda: [0, 0, 0, 0, 0])
        # What defines the memory each load reads, and what reads each store's memory.
        sources = collections.Counter()
        stored_for = collections.Counter()
        for graph, line in last.values():
            counts = ssa[line]
            counts[3] += 1
            rows = [(row.op or '', row.defs or '', row.uses or '') for row in tp.query(f"SELECT op, defs, uses FROM ssa_inst WHERE graph = {graph}")]
            # A store in a node that leaves the region is a snapshot entry, off the hot path.
            exits = {row.node for row in tp.query(f"SELECT node FROM ssa_node WHERE graph = {graph} AND leaves = 1")}
            for row in tp.query(f"SELECT node FROM ssa_inst WHERE graph = {graph} AND op LIKE 'store %'"):
                counts[4 if row.node in exits else 1] += 1
            defined_by = {d.split(':')[0]: op for op, defs, _ in rows for d in defs.split()}
            readers = collections.defaultdict(set)
            for op, _, uses in rows:
                kind = pseudo(op) or op.split('(')[0].split()[0] if op else ''
                for used in uses.split():
                    readers[used].add(kind)
                if op.startswith('load '):
                    source = defined_by.get(uses.split()[0], '')
                    sources[pseudo(source) or source.split('(')[0].split()[0]] += 1
            for op, defs, _ in rows:
                if op.startswith('store '):
                    kinds = readers[defs.split(':')[0]]
                    stored_for['only exits' if kinds and kinds <= LEAVING else 'others' if kinds else 'nothing'] += 1
            for op, _, _ in rows:
                if op.startswith('load '):
                    counts[0] += 1
                elif op.startswith(('window(', 'emit(')):
                    counts[2] += 1
        # The window planner: each op's loads and stores, and the dirty values each flush and exit
        # stores. The moves of a jump's window into its target's aren't traced, nor the entry
        # stubs' loads.
        line_of = {r.trace: r.line for r in tp.query("SELECT trace, MIN(line) AS line FROM alloc_step GROUP BY trace")}
        window = collections.defaultdict(lambda: [0, 0, 0, 0, 0])
        for trace in line_of:
            window[line_of[trace]][3] += 1
        for r in tp.query("SELECT trace, emits FROM alloc_op"):
            counts = window[line_of[r.trace]]
            emits = (r.emits or '').split('; ')
            counts[0] += sum(1 for e in emits if re.search(r'<- \[\d+\]$', e))
            counts[1] += sum(1 for e in emits if e.startswith('['))
            counts[2] += 1
        for view, at in (('alloc_flush', 1), ('alloc_exit', 4)):
            for r in tp.query(f"SELECT trace, window FROM {view}"):
                window[line_of[r.trace]][at] += (r.window or '').count('*')
        # Stores on the hot path, and those an exit makes (its snapshot).
        print(f"{'line':>6}  {'ssa: regions':>12} {'loads':>7} {'stores':>7} {'exit st':>7} {'ops':>6}   "
              f"{'window: traces':>14} {'loads':>7} {'stores':>7} {'exit st':>7} {'ops':>6}")
        row = lambda line, s, w: (f"{line:>6}  {s[3]:>12} {s[0]:>7} {s[1]:>7} {s[4]:>7} {s[2]:>6}   "
                                  f"{w[3]:>14} {w[0]:>7} {w[1]:>7} {w[4]:>7} {w[2]:>6}")
        total = [[0] * 5, [0] * 5]
        for line in sorted(set(ssa) | set(window)):
            s, w = ssa.get(line, [0] * 5), window.get(line, [0] * 5)
            for i in range(5):
                total[0][i] += s[i]
                total[1][i] += w[i]
            print(row(line, s, w))
        print(row('all', *total))
        print("the SSA's loads, by what defines the memory they read:")
        for source, n in sources.most_common():
            print(f"  {source:<16} {n:>7}")
        print("the SSA's stores, by what reads the memory they define (an Upsilon counts as another):")
        for readers, n in stored_for.most_common():
            print(f"  {readers:<16} {n:>7}")
    elif args.command == 'phases':
        # Each region's construction is a span; each graph traced in it ends a phase, which starts
        # where the graph before it was done being traced, or where the span starts.
        spans = {r.region: (r.ts, r.ts + r.dur) for r in tp.query(
            "SELECT ts, dur, EXTRACT_ARG(arg_set_id, 'region') AS region FROM slice WHERE category = 'ssa' AND name = 'construction'")}
        dumped = {r.graph: r.last for r in tp.query(
            "SELECT graph, MAX(ts) AS last FROM (SELECT graph, ts FROM ssa_node UNION ALL SELECT graph, ts FROM ssa_inst) GROUP BY graph")}
        phases = collections.defaultdict(int)
        regions = []
        for region, (start, end) in spans.items():
            at, spent, rounds = start, 0, 0
            for g in graphs(tp, f"WHERE region = {region}"):
                phase = getattr(g, 'pass')
                phases[phase] += g.ts - at
                phases['tracing graphs'] += dumped[g.graph] - g.ts
                spent += g.ts - at
                rounds += phase != 'build'
                at = dumped[g.graph]
            phases['last round'] += end - at
            spent += end - at
            regions.append((spent, region, rounds))
        compile_ns = sum(r.dur for r in tp.query("SELECT dur FROM slice WHERE category = 'jit' AND name = 'compile' AND dur > 0"))
        ms = lambda ns: f"{ns / 1e6:9.3f} ms"
        print("phase, over every region (a cleanup round traced only when it changed the graph)")
        for phase in ('build', 'cleanup', 'last round'):
            print(f"  {phase:<16} {ms(phases[phase])}")
        print(f"  {'construction':<16} {ms(sum(phases[p] for p in ('build', 'cleanup', 'last round')))}   ({len(spans)} regions)")
        print(f"  {'tracing graphs':<16} {ms(phases['tracing graphs'])}   (left out)")
        print(f"  {'jit compile':<16} {ms(compile_ns)}   (`jit/compile` spans, the construction in them)")
        stages = tp.query("SELECT name, SUM(dur) AS dur, COUNT(*) AS n FROM slice WHERE category = 'ssa' "
                          "AND name IN ('lift', 'dominance', 'phis', 'rename', 'passes', 'copy') GROUP BY name ORDER BY dur DESC")
        print("the stages of building and cleaning up, over every region (`Stage` spans)")
        for s in stages:
            print(f"  {s.name:<16} {ms(s.dur)}   ({s.n})")
        print(f"slowest regions: construction, cleanup rounds traced")
        for spent, region, rounds in sorted(regions, reverse=True)[:args.top]:
            print(f"  region {region:<5} {ms(spent)}  {rounds}")
    else:
        steps, before = [], None
        for g in graphs(tp, f"WHERE region = {args.region}"):
            nodes = load(tp, g.graph)
            steps.append({'graph': g.graph, 'pass': getattr(g, 'pass'), 'line': g.line, 'entry': g.entry,
                          'nodes': g.nodes, 'insts': g.insts, 'svg': svg(dot(nodes, NAMING, before))})
            before = nodes
        if not steps:
            sys.exit(f"no graphs of region {args.region}")
        output = args.output or f"working/ssa-{args.region}.html"
        with open(output, 'w') as f:
            f.write(PAGE.format(region=args.region, last=len(steps) - 1, graphs=json.dumps(steps).replace('</', '<\\/')))
        print(output)


if __name__ == '__main__':
    main()
