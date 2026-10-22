#!/usr/bin/env python3
"""The SSA graphs of JIT regions, from a trace the `tracing` feature writes
(`just trace`, working/lunacy.fxt). Each `ssa/rebuild` event starts a graph,
which the `ssa/node` and `ssa/inst` events after it fill (`ssa_rebuild`,
`ssa_node` and `ssa_inst` in tools/trace_sql.py). A region's graphs, one per
pass that rewrote it, are its rewrites in order.

    tools/ssa_graph.py list [--line L]        each graph: its region, pass, function and size
    tools/ssa_graph.py dump GRAPH             a graph as text
    tools/ssa_graph.py dot GRAPH              a graph in graphviz's language
    tools/ssa_graph.py html REGION [-o FILE]  a page stepping through a region's graphs,
                                              each laid out by graphviz

On the page, an instruction whose operation the node's graph before it lacked
is highlighted: values are renumbered by each pass, so only operations compare.

(in the devshell, for `trace_processor_shell` and `dot`; `just ssa-graph`)
"""
import argparse
import collections
import html
import json
import os
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from trace_sql import connect  # noqa: E402

# Uses past this many are counted, not listed, on the page.
MAX_USES = 8
# Phis, Incomings and Upsilons per line on the page.
PER_LINE = 6


def graphs(tp, where=''):
    return [row for row in tp.query(f"SELECT * FROM ssa_rebuild {where} ORDER BY graph")]


def load(tp, graph):
    """A graph's nodes, in order, each with its instructions in order."""
    nodes = {}
    for row in tp.query(f"SELECT * FROM ssa_node WHERE graph = {graph} ORDER BY node"):
        succs = [int(s) for s in (row.succs or '').split()]
        labels = ['' if label == '-' else label for label in (row.labels or '').split()]
        nodes[row.node] = {'kind': row.kind, 'block': row.block, 'start': row.start, 'end': row.end,
                           'idom': row.idom, 'succs': succs, 'labels': labels, 'bailout': bool(row.bailout), 'insts': []}
    for row in tp.query(f"SELECT * FROM ssa_inst WHERE graph = {graph} ORDER BY node, position"):
        nodes[row.node]['insts'].append({'defs': row.defs or '', 'op': row.op or '', 'uses': row.uses or ''})
    return nodes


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
    return f"n{node} block {n['block']} [{n['start']}..{n['end']})"


def key(n):
    """What names a node across a region's graphs."""
    return (n['kind'], n['block'], n['start'], n['end'])


def dump(nodes):
    into = preds(nodes)
    lines = []
    for node, n in nodes.items():
        p = ' '.join(f"n{x}" for x in into[node])
        s = ' '.join(f"n{x}:{label}" if label else f"n{x}" for x, label in zip(n['succs'], n['labels']))
        lines.append(f"{header(node, n)} idom n{n['idom']} <- [{p}] -> [{s}]")
        for inst in n['insts']:
            eq = ' = ' if inst['defs'] else ''
            lines.append(f"    {inst['defs']}{eq}{inst['op']} ({inst['uses']})")
    return '\n'.join(lines)


def pseudo(op):
    """The kind of a pseudo-instruction, or None for a residual."""
    for kind in ('phi', 'incoming', 'upsilon'):
        if op.startswith(kind + ' '):
            return kind
    return None


def label(node, n, new_ops):
    """A node's graphviz label: pseudo-instructions grouped, residuals one per line, an op the
    graph before lacked highlighted."""
    rows = [f'<TR><TD ALIGN="LEFT" BGCOLOR="#dde4ee"><B>{html.escape(header(node, n))}</B></TD></TR>']
    group, kind = [], None

    def flush():
        for i in range(0, len(group), PER_LINE):
            rows.append(f'<TR><TD ALIGN="LEFT"><FONT COLOR="#59636e">{html.escape(kind)} {html.escape("  ".join(group[i:i + PER_LINE]))}</FONT></TD></TR>')
        group.clear()

    for inst in n['insts']:
        op, uses = inst['op'], inst['uses'].split()
        k = pseudo(op)
        if k:
            if k != kind:
                flush()
                kind = k
            if k == 'upsilon':
                group.append(f"{uses[0]}→{op.split()[1]}")
            else:
                group.append(inst['defs'])
            continue
        flush()
        kind = None
        shown = ' '.join(uses) if len(uses) <= MAX_USES else f"{len(uses)} values"
        text = f"{inst['defs']}{' = ' if inst['defs'] else ''}{op} ({shown})"
        colour = ' BGCOLOR="#fff1a8"' if new_ops[op] > 0 else ''
        new_ops[op] -= 1
        rows.append(f'<TR><TD ALIGN="LEFT"{colour}>{html.escape(text)}</TD></TR>')
    flush()
    return '<<TABLE BORDER="0" CELLBORDER="0" CELLSPACING="0" CELLPADDING="2">' + ''.join(rows) + '</TABLE>>'


def dot(nodes, before):
    """A graph in graphviz's language. `before` is the graph before it, or None."""
    ops_before = {key(n): collections.Counter(i['op'] for i in n['insts']) for n in before.values()} if before else {}
    lines = ['digraph ssa {', '  node [shape=box fontname="monospace" fontsize=10 margin=0.05];',
             '  edge [color="#59636e"];']
    for node, n in nodes.items():
        had = ops_before.get(key(n))
        new_ops = collections.Counter(i['op'] for i in n['insts'])
        if before is not None:
            new_ops.subtract(had or collections.Counter())
        else:
            new_ops = collections.Counter()
        border = ' color="#c8a400" penwidth=2' if before is not None and had is None else ''
        if n['bailout']:
            border = ' color="#cf222e" penwidth=2'
        lines.append(f'  n{node} [label={label(node, n, new_ops)}{border}];')
        for succ, edge in zip(n['succs'], n['labels']):
            attrs = ['style=dashed'] if n['kind'] in ('start', 'entry') else []
            if edge:
                attrs.append(f'label="{edge}" fontname="monospace" fontsize=9')
            lines.append(f'  n{node} -> n{succ} [{" ".join(attrs)}];')
    lines.append('}')
    return '\n'.join(lines)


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
    sub.add_parser('dot').add_argument('graph', type=int)
    page = sub.add_parser('html')
    page.add_argument('region', type=int)
    page.add_argument('-o', '--output')
    args = parser.parse_args()
    tp = connect(args.trace)
    if args.command == 'list':
        where = f"WHERE line = {args.line}" if args.line is not None else ''
        print(f"{'graph':>6} {'region':>6} {'pass':<10} {'line':>5} {'entry':>6} {'nodes':>6} {'insts':>6}")
        for g in graphs(tp, where):
            print(f"{g.graph:>6} {g.region:>6} {getattr(g, 'pass'):<10} {g.line:>5} {g.entry:>6} {g.nodes:>6} {g.insts:>6}")
    elif args.command == 'dump':
        print(dump(load(tp, args.graph)))
    elif args.command == 'dot':
        print(dot(load(tp, args.graph), None))
    else:
        steps, before = [], None
        for g in graphs(tp, f"WHERE region = {args.region}"):
            nodes = load(tp, g.graph)
            steps.append({'graph': g.graph, 'pass': getattr(g, 'pass'), 'line': g.line, 'entry': g.entry,
                          'nodes': g.nodes, 'insts': g.insts, 'svg': svg(dot(nodes, before))})
            before = nodes
        if not steps:
            sys.exit(f"no graphs of region {args.region}")
        output = args.output or f"working/ssa-{args.region}.html"
        with open(output, 'w') as f:
            f.write(PAGE.format(region=args.region, last=len(steps) - 1, graphs=json.dumps(steps).replace('</', '<\\/')))
        print(output)


if __name__ == '__main__':
    main()
