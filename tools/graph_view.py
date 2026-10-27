#!/usr/bin/env python3
"""Graphs of the specializer's blocks and the JIT's regions as HTML pages,
rendered with graphviz, zoomable and draggable.

`compare` puts two runs' residual graphs (feature `graph`, as `just
graph-golden` writes them) side by side: each run's last-written graph, which
holds every block the specializer made, searchable, over a table of the blocks
and the residuals whose counts differ between the runs.

    tools/graph_view.py compare --before DIR --after DIR --out DIR
        [--before-label TEXT] [--after-label TEXT] [--title TEXT] [--about TEXT]

writes DIR/index.html, DIR/before.svg and DIR/after.svg.

`traces` draws the first region the JIT traced in each of a set of runs (the
`jit_region_block` and `jit_trace` events, `just trace`), one page to flip
through: its blocks with their recent weights and the loops' headers, each
trace a box around its blocks, its edges as wide as they are heavy.

    tools/graph_view.py traces --out DIR TRACE...

writes DIR/index.html, each TRACE a Perfetto trace named for its benchmark
(`nbody.fxt`).

`futures` lists, for each benchmark traced in both of two directories of such
traces, whether its first region has the same traces in both and the blocks
whose future use, future reads or written slots differ between them, and fails
if any does.

    tools/graph_view.py futures BEFORE AFTER

They run in the devshell, which has `dot` and `trace_processor_shell`.
"""
import argparse
import collections
import html
import json
import re
import subprocess
import sys
from pathlib import Path

NODE = re.compile(r'^\s*\d+\[id=\d+,shape=record,label="(\d+) x(\d+) \| \{(.*)\}"\]\s*$')


def last_graph(directory):
    """The run's last-written graph: each holds every block made so far."""
    graphs = sorted(Path(directory).glob('*.dot'), key=lambda p: p.stat().st_mtime)
    if not graphs:
        raise SystemExit(f'graph_view: no .dot files in {directory}')
    return graphs[-1]


def counts(dot):
    """Nodes, blocks (a node draws a run of them, each after the first under a `→ block` row),
    blocks never entered, and how many of each residual the blocks have."""
    nodes, blocks, never = 0, 0, 0
    residuals = collections.Counter()
    for line in dot.read_text().splitlines():
        m = NODE.match(line)
        if not m:
            continue
        nodes += 1
        blocks += 1
        never += m.group(2) == '0'
        for field in m.group(3).split('| '):
            field = field.strip()
            # A block the node goes straight on into; a version's pc and context.
            if (run := re.match(r'→ \d+ x(\d+)', field)):
                blocks += 1
                never += run.group(1) == '0'
                continue
            if field.startswith('PC:'):
                continue
            # A residual by its name, and its first argument where that names it (a window's
            # op, an exec's name), not where it is a number (a slot, a block, an address).
            m = re.match(r'(\w+)(?:\((\w+))?', field)
            if m:
                residuals[m.group(1) + (f' {m.group(2)}' if m.group(2) and not m.group(2).isdigit() and not m.group(2).startswith('0x') else '')] += 1
    return nodes, blocks, never, residuals


def to_svg(source):
    """The DOT graph `source` as SVG, without its XML prologue and DOCTYPE, which an artifact's
    files may not carry and which can't sit inside a page."""
    text = subprocess.run(['dot', '-Tsvg'], input=source, check=True, capture_output=True, text=True).stdout
    return re.sub(r'^[\s\S]*?(<svg)', r'\1', text)


def render(dot, svg):
    """The graph in the file `dot` as SVG at `svg`."""
    svg.write_text(to_svg(dot.read_text()))


def rows(before, after):
    """The table's rows: blocks, then each residual whose count differs, most changed first."""
    (b_nodes, b_blocks, b_never, b_res), (a_nodes, a_blocks, a_never, a_res) = before, after
    out = [('Blocks drawn', b_blocks, a_blocks), ('Never entered (x0)', b_never, a_never), ('Nodes', b_nodes, a_nodes)]
    changed = [(name, b_res[name], a_res[name]) for name in set(b_res) | set(a_res) if b_res[name] != a_res[name]]
    changed.sort(key=lambda r: (-abs(r[2] - r[1]), r[0]))
    return out + changed


COMPARE_PAGE = """<title>{title}</title>
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=IBM+Plex+Sans:wght@400;500;600&family=IBM+Plex+Mono:wght@400;500&display=swap">
<style>
/* Layout: a summary strip over two graph viewports, side by side when wide, stacked when narrow. */
:root {{
  --bg: #f3f4f1; --surface: #ffffff; --paper: #ffffff; --fg: #1c1f1d; --muted: #5e6660; --rule: #d6dad5;
  --accent: #2f6b4f; --before: #8a5a1f; --after: #2f6b4f; --hit: #f2c94c; --hit-current: #e8590c;
  --sans: "IBM Plex Sans", system-ui, -apple-system, "Segoe UI", sans-serif;
  --mono: "IBM Plex Mono", ui-monospace, "SFMono-Regular", Menlo, monospace;
}}
@media (prefers-color-scheme: dark) {{
  :root:not([data-theme="light"]) {{
    --bg: #141715; --surface: #1d211f; --paper: #f4f5f2; --fg: #e5e8e4; --muted: #9aa39c; --rule: #333a35;
    --accent: #7cc4a0; --before: #e0a85c; --after: #7cc4a0; --hit: #f2c94c; --hit-current: #ff7a2e; color-scheme: dark;
  }}
}}
:root[data-theme="dark"] {{
  --bg: #141715; --surface: #1d211f; --paper: #f4f5f2; --fg: #e5e8e4; --muted: #9aa39c; --rule: #333a35;
  --accent: #7cc4a0; --before: #e0a85c; --after: #7cc4a0; --hit: #f2c94c; --hit-current: #ff7a2e; color-scheme: dark;
}}
html, body {{ height: 100%; }}
body {{ background: var(--bg); color: var(--fg); font-family: var(--sans); font-size: 14px; padding-inline: 16px; padding-block: 16px;
  box-sizing: border-box; display: flex; flex-direction: column; gap: 14px; }}
h1 {{ font-size: 20px; font-weight: 600; margin: 0; text-wrap: balance; }}
.lede {{ margin: 4px 0 0; color: var(--muted); max-width: 72ch; line-height: 1.5; }}
code, .mono {{ font-family: var(--mono); font-size: 0.92em; }}
header {{ display: flex; flex-wrap: wrap; gap: 16px 32px; align-items: flex-end; justify-content: space-between; }}
.stats {{ border-collapse: collapse; font-variant-numeric: tabular-nums; font-size: 13px; }}
.stats th, .stats td {{ padding: 3px 10px; text-align: right; border-bottom: 1px solid var(--rule); }}
.stats th:first-child, .stats td:first-child {{ text-align: left; color: var(--muted); font-weight: 400; font-family: var(--mono); font-size: 12px; }}
.stats thead th {{ font-weight: 600; font-size: 12px; letter-spacing: 0.04em; text-transform: uppercase; }}
.stats .b {{ color: var(--before); }} .stats .a {{ color: var(--after); }}
.stats-wrap {{ overflow: auto; max-height: 34vh; }}
.controls {{ display: flex; flex-wrap: wrap; gap: 8px 14px; align-items: center; }}
.controls label {{ color: var(--muted); font-size: 12px; letter-spacing: 0.04em; text-transform: uppercase; }}
button, select, input[type="search"] {{ font: inherit; color: var(--fg); background: var(--surface); border: 1px solid var(--rule); border-radius: 4px; padding: 4px 9px; }}
button {{ cursor: pointer; }}
button:hover {{ border-color: var(--accent); }}
button:focus-visible, select:focus-visible, input:focus-visible {{ outline: 2px solid var(--accent); outline-offset: 1px; }}
.panes {{ flex: 1; min-height: 420px; display: grid; grid-template-columns: 1fr 1fr; gap: 14px; }}
@media (max-width: 900px) {{ .panes {{ grid-template-columns: 1fr; }} .pane {{ min-height: 60vh; }} }}
.pane {{ display: flex; flex-direction: column; min-width: 0; min-height: 0; background: var(--surface); border: 1px solid var(--rule); border-radius: 6px; }}
.pane-head {{ display: flex; flex-wrap: wrap; gap: 8px; align-items: center; padding: 8px 10px; border-bottom: 1px solid var(--rule); }}
.pane-head h2 {{ margin: 0; font-size: 14px; font-weight: 600; flex: 1 1 auto; }}
.pane-head h2 .tag {{ font-family: var(--mono); font-weight: 400; font-size: 12px; color: var(--muted); margin-left: 6px; }}
.pane[data-side="before"] h2 {{ color: var(--before); }}
.pane[data-side="after"] h2 {{ color: var(--after); }}
.pane-head input[type="search"] {{ width: 13em; max-width: 100%; }}
.count {{ font-family: var(--mono); font-size: 12px; color: var(--muted); min-width: 6ch; font-variant-numeric: tabular-nums; }}
.viewport {{ flex: 1; min-height: 0; overflow: auto; background: var(--paper); cursor: grab; border-radius: 0 0 6px 6px; }}
.viewport.dragging {{ cursor: grabbing; }}
.viewport svg {{ display: block; }}
.loading {{ padding: 24px; color: #5e6660; font-family: var(--mono); }}
.viewport .node.hit polygon, .viewport .node.hit path {{ fill: var(--hit) !important; }}
.viewport .node.hit-current polygon, .viewport .node.hit-current path {{ fill: var(--hit-current) !important; }}
.key {{ color: var(--muted); font-size: 12.5px; line-height: 1.5; }}
</style>

<header>
  <div>
    <h1>{title}</h1>
    <p class="lede">{about} Each side is the run's last graph, which holds every block the specializer made: its id, how many times it ran (<code>x2</code>), its pc and context if it is still a version, then its residuals.</p>
  </div>
  <div class="stats-wrap">
    <table class="stats" aria-label="Blocks and the residuals whose counts differ">
      <thead><tr><th></th><th class="b">{before_label}</th><th class="a">{after_label}</th></tr></thead>
      <tbody>
{rows}
      </tbody>
    </table>
  </div>
</header>

<div class="controls">
  <label for="zoom">Zoom</label>
  <select id="zoom">
    <option value="0.08">8%</option><option value="0.15">15%</option><option value="0.25" selected>25%</option>
    <option value="0.4">40%</option><option value="0.6">60%</option><option value="1">100%</option>
  </select>
  <span class="key">Drag a graph to pan. Search either side for a residual or a block id; Enter steps through the matches.</span>
</div>

<div class="panes">
  <section class="pane" data-side="before" aria-label="{before_label}">
    <div class="pane-head">
      <h2>{before_label}</h2>
      <input type="search" id="search-before" placeholder="Search blocks" aria-label="Search blocks, {before_label}">
      <button type="button" data-step="-1" data-side="before" aria-label="Previous match">&#8593;</button>
      <button type="button" data-step="1" data-side="before" aria-label="Next match">&#8595;</button>
      <span class="count" id="count-before"></span>
    </div>
    <div class="viewport" id="view-before"><div class="loading">Loading graph…</div></div>
  </section>
  <section class="pane" data-side="after" aria-label="{after_label}">
    <div class="pane-head">
      <h2>{after_label}</h2>
      <input type="search" id="search-after" placeholder="Search blocks" aria-label="Search blocks, {after_label}">
      <button type="button" data-step="-1" data-side="after" aria-label="Previous match">&#8593;</button>
      <button type="button" data-step="1" data-side="after" aria-label="Next match">&#8595;</button>
      <span class="count" id="count-after"></span>
    </div>
    <div class="viewport" id="view-after"><div class="loading">Loading graph…</div></div>
  </section>
</div>

<script>
(() => {{
  const sides = ["before", "after"];
  const state = {{ before: {{ svg: null, w: 0, h: 0, hits: [], at: -1 }}, after: {{ svg: null, w: 0, h: 0, hits: [], at: -1 }} }};
  const zoomSel = document.getElementById("zoom");
  const scale = () => parseFloat(zoomSel.value);
  function applyZoom(side) {{
    const s = state[side];
    if (!s.svg) return;
    s.svg.setAttribute("width", Math.round(s.w * scale()));
    s.svg.setAttribute("height", Math.round(s.h * scale()));
  }}
  function search(side) {{
    const s = state[side];
    if (!s.svg) return;
    const q = document.getElementById("search-" + side).value.trim().toLowerCase();
    s.svg.querySelectorAll(".node").forEach(n => n.classList.remove("hit", "hit-current"));
    s.hits = q ? [...s.svg.querySelectorAll(".node")].filter(n => n.textContent.toLowerCase().includes(q)) : [];
    s.hits.forEach(n => n.classList.add("hit"));
    s.at = -1;
    document.getElementById("count-" + side).textContent = q ? s.hits.length + " found" : "";
  }}
  function step(side, by) {{
    const s = state[side];
    if (!s.hits.length) return;
    if (s.at >= 0) s.hits[s.at].classList.remove("hit-current");
    s.at = (s.at + by + s.hits.length) % s.hits.length;
    const node = s.hits[s.at];
    node.classList.add("hit-current");
    const view = document.getElementById("view-" + side);
    const nb = node.getBoundingClientRect(), vb = view.getBoundingClientRect();
    view.scrollLeft += nb.left - vb.left - (vb.width - nb.width) / 2;
    view.scrollTop += nb.top - vb.top - (vb.height - nb.height) / 2;
    document.getElementById("count-" + side).textContent = (s.at + 1) + " / " + s.hits.length;
  }}
  async function load(side) {{
    const view = document.getElementById("view-" + side);
    try {{
      const text = await (await fetch(side + ".svg")).text();
      view.innerHTML = text.replace(/^[\\s\\S]*?(<svg)/, "$1");
      const svg = view.querySelector("svg");
      const vb = svg.viewBox.baseVal;
      state[side] = {{ svg, w: vb.width, h: vb.height, hits: [], at: -1 }};
      applyZoom(side);
      search(side);
    }} catch (e) {{
      view.innerHTML = '<div class="loading">The graph didn\\u2019t load: ' + String(e.message || e) + '</div>';
    }}
  }}
  zoomSel.addEventListener("change", () => sides.forEach(applyZoom));
  sides.forEach(side => {{
    const input = document.getElementById("search-" + side);
    input.addEventListener("input", () => search(side));
    input.addEventListener("keydown", e => {{ if (e.key === "Enter") step(side, e.shiftKey ? -1 : 1); }});
  }});
  document.querySelectorAll("button[data-step]").forEach(b => b.addEventListener("click", () => step(b.dataset.side, parseInt(b.dataset.step, 10))));
  document.querySelectorAll(".viewport").forEach(view => {{
    let drag = null;
    view.addEventListener("pointerdown", e => {{
      if (e.button !== 0) return;
      drag = {{ x: e.clientX, y: e.clientY, l: view.scrollLeft, t: view.scrollTop }};
      view.classList.add("dragging");
      view.setPointerCapture(e.pointerId);
    }});
    view.addEventListener("pointermove", e => {{
      if (!drag) return;
      view.scrollLeft = drag.l - (e.clientX - drag.x);
      view.scrollTop = drag.t - (e.clientY - drag.y);
    }});
    const end = () => {{ drag = null; view.classList.remove("dragging"); }};
    view.addEventListener("pointerup", end);
    view.addEventListener("pointercancel", end);
  }});
  sides.forEach(load);
}})();
</script>
"""


def compare(args):
    """The `compare` page: two runs' residual graphs side by side."""
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    graphs = {side: last_graph(getattr(args, side)) for side in ('before', 'after')}
    for side, dot in graphs.items():
        render(dot, out / f'{side}.svg')
    table = '\n'.join(
        f'        <tr><td>{html.escape(name)}</td><td>{b}</td><td>{a}</td></tr>'
        for name, b, a in rows(counts(graphs['before']), counts(graphs['after'])))
    (out / 'index.html').write_text(COMPARE_PAGE.format(
        title=html.escape(args.title), about=html.escape(args.about),
        before_label=html.escape(args.before_label), after_label=html.escape(args.after_label), rows=table))
    print(out / 'index.html')


# A trace's box and its own edges, in the order the traces are built; each reads on the graph's
# light paper in either theme.
TRACE_COLORS = ['#2f6b4f', '#9a5b13', '#3b5a9c', '#8e3b6b', '#56702a', '#2c6f7d', '#7d4a2c', '#5b3f9a']


def first_region(tp):
    """The first region traced in the run `tp` holds: its entry, its function, the edge it tiered
    up on, its blocks and its traces, with their future uses."""
    entries = list(tp.query('SELECT region FROM jit_region_block ORDER BY ts LIMIT 1'))
    if not entries:
        return None
    region = entries[0].region
    blocks = [dict(block=r.block, pc=r.pc, weight=r.weight, header=bool(r.header),
                   edges=[(int(t), int(w)) for t, w in (e.split(':') for e in (r.edges or '').split())],
                   future=[int(slot) for slot in (r.future or '').split()], reads=r.reads or '', hints=r.hints or '',
                   entry=r.entry or '', plan=r.plan or '')
              for r in tp.query(f'SELECT block, pc, weight, header, edges, future, reads, hints, entry, plan FROM jit_region_block WHERE region = {region} ORDER BY ts')]
    rows = list(tp.query(f'SELECT trace, blocks, future, reads, visit FROM jit_trace WHERE region = {region} ORDER BY trace'))
    traces = [[int(b) for b in r.blocks.split()] for r in rows]
    futures = [[int(slot) for slot in (r.future or '').split()] for r in rows]
    reads = [r.reads or '' for r in rows]
    visits = [r.visit for r in rows]
    tier_up = next(iter(tp.query(f'SELECT entered_from, recent, forced FROM jit_tier_up WHERE block = {region} ORDER BY ts LIMIT 1')), None)
    compile_ = next(iter(tp.query(f'SELECT source, line FROM jit_compile WHERE block_id = {region} ORDER BY ts LIMIT 1')), None)
    return dict(region=region, blocks=blocks, traces=traces, futures=futures, reads=reads, visits=visits,
                tier_up=None if tier_up is None else dict(source=tier_up.entered_from, recent=tier_up.recent, forced=bool(tier_up.forced)),
                function=None if compile_ is None or compile_.source is None else f'{compile_.source}:{compile_.line}')


def region_dot(region):
    """`region` as a DOT graph: each trace a box around its blocks, its own edges bold in its color,
    edges into a loop's header dashed, and every edge as wide as it is heavy."""
    blocks = {b['block']: b for b in region['blocks']}
    heaviest = max([w for b in region['blocks'] for _, w in b['edges']] + [1])
    follows = {}
    for at, trace in enumerate(region['traces']):
        for a, b in zip(trace, trace[1:]):
            follows[(a, b)] = at
    lines = ['digraph region {',
             '  graph [rankdir=TB, nodesep=0.3, ranksep=0.4, bgcolor="transparent", fontname="IBM Plex Sans", fontsize=11];',
             '  node [shape=box, style="rounded,filled", fillcolor="#ffffff", color="#5e6660", fontname="IBM Plex Mono", fontsize=10, margin="0.12,0.05"];',
             '  edge [color="#8a928c", fontname="IBM Plex Mono", fontsize=9, fontcolor="#5e6660", arrowsize=0.6];']
    for at, trace in enumerate(region['traces']):
        color = TRACE_COLORS[at % len(TRACE_COLORS)]
        lines.append(f'  subgraph cluster_{at} {{')
        lines.append(f'    label="trace {at}"; labeljust=l; style="rounded"; color="{color}"; fontcolor="{color}"; penwidth=2;')
        for b in trace:
            block = blocks[b]
            label = f'{b}\\npc {block["pc"]} · {block["weight"]}' + ('\\nloop header' if block['header'] else '')
            plan = block['plan'].replace('\n', '\\n') or 'none'
            extra = (f', tooltip="future use (slot:hint): {block["hints"] or "none"}\\nfuture reads: {block["reads"] or "none"}'
                     f'\\nentry window: {block["entry"] or "none"}\\nplan:\\n{plan}"')
            extra += ', peripheries=2' if block['header'] else ''
            extra += ', penwidth=2.2' if b == region['region'] else ''
            lines.append(f'    b{b} [label="{label}"{extra}];')
        lines.append('  }')
    for b in region['blocks']:
        for to, weight in b['edges']:
            width = 0.6 + 3.4 * weight / heaviest
            attrs = [f'label="{weight}"', f'penwidth={width:.2f}']
            if (b['block'], to) in follows:
                attrs.append(f'color="{TRACE_COLORS[follows[(b["block"], to)] % len(TRACE_COLORS)]}"')
            if blocks.get(to, {}).get('header'):
                attrs.append('style=dashed')
            lines.append(f'  b{b["block"]} -> b{to} [{", ".join(attrs)}];')
    lines.append('}')
    return '\n'.join(lines)


def traces(args):
    """The `traces` page: each run's first region, to flip through."""
    sys.path.insert(0, str(Path(__file__).parent))
    import trace_sql
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    runs = []
    for path in args.traces:
        region = first_region(trace_sql.connect(path))
        name = Path(path).stem
        if region is None:
            runs.append(dict(name=name, region=None))
            continue
        runs.append(dict(name=name, **region, svg=to_svg(region_dot(region))))
    page = TRACES_PAGE.replace('__TITLE__', html.escape(args.title)).replace('__RUNS__', json.dumps(runs).replace('</', '<\\/'))
    (out / 'index.html').write_text(page)
    print(out / 'index.html')


def futures(args):
    """Each benchmark's first-region blocks whose future use differs between two `traces` runs'
    directories, by block."""
    sys.path.insert(0, str(Path(__file__).parent))
    import trace_sql
    differ = 0
    for before_path in sorted(Path(args.before).glob('*.fxt')):
        after_path = Path(args.after) / before_path.name
        if not after_path.exists():
            print(f'{before_path.stem}: no trace after')
            continue
        before, after = (first_region(trace_sql.connect(str(path))) for path in (before_path, after_path))
        if before is None or after is None or before['region'] != after['region']:
            print(f'{before_path.stem}: not the same first region')
            differ += 1
            continue
        # A block's future use, reads, and the slots its hints say come in written.
        def known(block):
            written = sorted(int(hint.split(':')[0]) for hint in block['hints'].split() if 'w' in hint.split(':')[1])
            return (block['future'], block['reads'], written)
        uses = {b['block']: known(b) for b in after['blocks']}
        changed = [(b['block'], known(b), uses.get(b['block'])) for b in before['blocks'] if uses.get(b['block']) != known(b)]
        same = 'the same traces' if before['traces'] == after['traces'] else 'other traces'
        print(f'{before_path.stem}: {len(before["traces"])} traces before, {len(after["traces"])} after ({same}), '
              f'{len(changed)} of {len(before["blocks"])} blocks\' future uses differ')
        for block, was, now in changed:
            print(f'  block {block}: {was} before, {now} after')
        differ += bool(changed)
    sys.exit(1 if differ else 0)


TRACES_PAGE = """<title>__TITLE__</title>
<meta name="claude:viewport-fit-sides" content="cover">
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=IBM+Plex+Sans:wght@400;500;600&family=IBM+Plex+Mono:wght@400;500&display=swap">
<style>
/* Layout: a run picker and the run's facts over one graph viewport filling the rest of the screen. */
:root {
  --bg: #f3f4f1; --surface: #ffffff; --paper: #ffffff; --fg: #1c1f1d; --muted: #5e6660; --rule: #d6dad5; --accent: #2f6b4f;
  --sans: "IBM Plex Sans", system-ui, -apple-system, "Segoe UI", sans-serif;
  --mono: "IBM Plex Mono", ui-monospace, "SFMono-Regular", Menlo, monospace;
}
@media (prefers-color-scheme: dark) {
  :root:not([data-theme="light"]) {
    --bg: #141715; --surface: #1d211f; --paper: #f4f5f2; --fg: #e5e8e4; --muted: #9aa39c; --rule: #333a35; --accent: #7cc4a0; color-scheme: dark;
  }
}
:root[data-theme="dark"] {
  --bg: #141715; --surface: #1d211f; --paper: #f4f5f2; --fg: #e5e8e4; --muted: #9aa39c; --rule: #333a35; --accent: #7cc4a0; color-scheme: dark;
}
html, body { height: 100%; }
body { background: var(--bg); color: var(--fg); font-family: var(--sans); font-size: 14px; box-sizing: border-box;
  padding-left: max(16px, env(safe-area-inset-left, 0px)); padding-right: max(16px, env(safe-area-inset-right, 0px)); padding-block: 16px;
  display: flex; flex-direction: column; gap: 12px; }
h1 { font-size: 20px; font-weight: 600; margin: 0; text-wrap: balance; }
.lede { margin: 4px 0 0; color: var(--muted); max-width: 72ch; line-height: 1.5; }
code, .mono { font-family: var(--mono); font-size: 0.92em; }
.bar { display: flex; flex-wrap: wrap; gap: 8px 12px; align-items: center; }
.bar label { color: var(--muted); font-size: 12px; letter-spacing: 0.04em; text-transform: uppercase; }
button, select { font: inherit; color: var(--fg); background: var(--surface); border: 1px solid var(--rule); border-radius: 4px; padding: 4px 9px; }
button { cursor: pointer; }
button:hover { border-color: var(--accent); }
button:focus-visible, select:focus-visible { outline: 2px solid var(--accent); outline-offset: 1px; }
.position { font-family: var(--mono); font-size: 12px; color: var(--muted); font-variant-numeric: tabular-nums; }
.facts { display: flex; flex-wrap: wrap; gap: 6px 24px; margin: 0; }
.facts div { display: flex; gap: 8px; align-items: baseline; min-width: 0; }
.facts dt { color: var(--muted); font-size: 12px; letter-spacing: 0.04em; text-transform: uppercase; }
.facts dd { margin: 0; font-family: var(--mono); font-size: 13px; font-variant-numeric: tabular-nums; overflow-wrap: anywhere; }
.traces { margin: 0; padding: 0; list-style: none; display: flex; flex-direction: column; gap: 2px; font-family: var(--mono); font-size: 12px; max-height: 14vh; overflow: auto; }
.traces li { display: flex; gap: 8px; min-width: 0; }
.traces .swatch { flex: none; width: 10px; height: 10px; border-radius: 2px; margin-top: 3px; }
.traces span:last-child { overflow-wrap: anywhere; }
.viewport { flex: 1; min-height: 360px; overflow: auto; background: var(--paper); border: 1px solid var(--rule); border-radius: 6px; cursor: grab; }
.viewport.dragging { cursor: grabbing; }
.viewport svg { display: block; }
.empty { padding: 24px; color: #5e6660; font-family: var(--mono); }
.key { color: var(--muted); font-size: 12.5px; line-height: 1.5; }
</style>

<header>
  <h1>__TITLE__</h1>
  <p class="lede">The first region the JIT traced in each benchmark, entered at the block an edge tiered up. Each box is a trace in the order it was built; a block shows its id, its pc and how often it ran recently. Loop headers have a double border, and edges into them are dashed. An edge is as wide as it is heavy, and a trace's own edges take its color.</p>
</header>

<div class="bar">
  <button type="button" id="prev" aria-label="Previous benchmark">&#8592;</button>
  <select id="run" aria-label="Benchmark"></select>
  <button type="button" id="next" aria-label="Next benchmark">&#8594;</button>
  <span class="position" id="position"></span>
  <label for="zoom">Zoom</label>
  <select id="zoom">
    <option value="0.4">40%</option><option value="0.6">60%</option><option value="0.8" selected>80%</option>
    <option value="1">100%</option><option value="1.4">140%</option>
  </select>
  <span class="key">Arrow keys flip benchmarks. Drag the graph to pan.</span>
</div>

<dl class="facts" id="facts"></dl>
<ul class="traces" id="traces" aria-label="Traces"></ul>
<div class="viewport" id="view"></div>

<script>
(() => {
  const runs = __RUNS__;
  const colors = %COLORS%;
  const pick = document.getElementById("run"), zoom = document.getElementById("zoom"), view = document.getElementById("view");
  runs.forEach((run, i) => pick.add(new Option(run.name, String(i))));
  let size = null;
  function scaleTo() {
    const svg = view.querySelector("svg");
    if (!svg || !size) return;
    svg.setAttribute("width", Math.round(size.w * parseFloat(zoom.value)));
    svg.setAttribute("height", Math.round(size.h * parseFloat(zoom.value)));
  }
  function fact(name, value) {
    const div = document.createElement("div"), dt = document.createElement("dt"), dd = document.createElement("dd");
    dt.textContent = name; dd.textContent = value; div.append(dt, dd); return div;
  }
  function show(i) {
    const run = runs[i];
    pick.value = String(i);
    document.getElementById("position").textContent = (i + 1) + " / " + runs.length;
    const facts = document.getElementById("facts"), list = document.getElementById("traces");
    facts.replaceChildren(); list.replaceChildren();
    if (!run.region && run.region !== 0) {
      view.innerHTML = '<div class="empty">No region was traced in this run.</div>';
      size = null;
      return;
    }
    const headers = run.blocks.filter(b => b.header).map(b => b.block);
    facts.append(
      fact("function", run.function || "unknown"),
      fact("entry", "block " + run.region),
      fact("tiered up from", run.tier_up ? (run.tier_up.forced ? "forced" : "block " + run.tier_up.source + ", " + run.tier_up.recent + " recent") : "unknown"),
      fact("blocks", String(run.blocks.length)),
      fact("traces", String(run.traces.length)),
      fact("loop headers", headers.length ? headers.join(" ") : "none"));
    run.traces.forEach((trace, at) => {
      const li = document.createElement("li"), sw = document.createElement("span"), text = document.createElement("span");
      sw.className = "swatch"; sw.style.background = colors[at % colors.length];
      const future = run.futures[at].length ? run.futures[at].join(" ") : "none";
      text.textContent = "trace " + at + " (visit " + run.visits[at] + "): " + trace.join(" ") + "  \u00b7  future use: " + future + "  \u00b7  reads: " + (run.reads[at] || "none");
      li.append(sw, text); list.append(li);
    });
    view.innerHTML = run.svg;
    const svg = view.querySelector("svg");
    const vb = svg.viewBox.baseVal;
    size = { w: vb.width, h: vb.height };
    scaleTo();
    view.scrollTo(0, 0);
    try { localStorage.setItem("graph-view-run", run.name); } catch (e) {}
  }
  let at = 0;
  try { const saved = localStorage.getItem("graph-view-run"); const found = runs.findIndex(r => r.name === saved); if (found >= 0) at = found; } catch (e) {}
  const flip = by => { at = (at + by + runs.length) % runs.length; show(at); };
  document.getElementById("prev").addEventListener("click", () => flip(-1));
  document.getElementById("next").addEventListener("click", () => flip(1));
  pick.addEventListener("change", () => { at = parseInt(pick.value, 10); show(at); });
  zoom.addEventListener("change", scaleTo);
  document.addEventListener("keydown", e => {
    if (e.target.closest("select")) return;
    if (e.key === "ArrowLeft") flip(-1);
    if (e.key === "ArrowRight") flip(1);
  });
  let drag = null;
  view.addEventListener("pointerdown", e => {
    if (e.button !== 0) return;
    drag = { x: e.clientX, y: e.clientY, l: view.scrollLeft, t: view.scrollTop };
    view.classList.add("dragging");
    view.setPointerCapture(e.pointerId);
  });
  view.addEventListener("pointermove", e => {
    if (!drag) return;
    view.scrollLeft = drag.l - (e.clientX - drag.x);
    view.scrollTop = drag.t - (e.clientY - drag.y);
  });
  const end = () => { drag = null; view.classList.remove("dragging"); };
  view.addEventListener("pointerup", end);
  view.addEventListener("pointercancel", end);
  if (runs.length) show(at);
})();
</script>
""".replace('%COLORS%', json.dumps(TRACE_COLORS))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    modes = ap.add_subparsers(dest='mode', required=True)
    c = modes.add_parser('compare', help='two runs’ residual graphs side by side')
    c.add_argument('--before', required=True)
    c.add_argument('--after', required=True)
    c.add_argument('--out', required=True)
    c.add_argument('--before-label', default='Before')
    c.add_argument('--after-label', default='After')
    c.add_argument('--title', default='Residual Graphs')
    c.add_argument('--about', default='Two runs’ residual graphs.')
    t = modes.add_parser('traces', help='each run’s first region, its traces boxed')
    t.add_argument('--out', required=True)
    t.add_argument('--title', default='Region Traces')
    t.add_argument('traces', nargs='+', help='Perfetto traces, each named for its benchmark')
    f = modes.add_parser('futures', help='the blocks whose future use differs between two traces runs')
    f.add_argument('before', help='a directory of Perfetto traces, each named for its benchmark')
    f.add_argument('after')
    args = ap.parse_args()
    {'compare': compare, 'traces': traces, 'futures': futures}[args.mode](args)


if __name__ == '__main__':
    main()
