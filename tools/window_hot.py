#!/usr/bin/env python3
"""The allocator code a run executed most, from its `window_dump.txt` (`just
window-dump`): how many loads, stores and moves ran in all, and the counted
pieces of allocator code that moved values, hottest first, each with its block,
the block's pc and entry window, and the residual (or jump, exit, entry) it
belongs to. With `--blocks`, the loads, stores and moves each block ran
instead (its own code and its jumps out), hottest first. With `--by load`, `store` or
`move`, pieces and blocks are ranked by how many of those they ran instead. With
`--blocks --against BASE`, each block's counts in BASE and in the dump, by the block's
id, ranked by how much they changed.

    window_hot.py [working/window_dump.txt] [--top N] [--blocks [--against BASE]] [--by load|store|move]
"""
import argparse
import re
from collections import Counter

REGION = re.compile(r'^== region entered at block (\d+)$')
BLOCK = re.compile(r'^block (\d+) hotness (\d+)(?: pc (\d+))? entered with (.*)$')
RESIDUAL = re.compile(r'^  [ \d]{2}\d (.*)$')
COUNTED = re.compile(r'^\s*(.*?) #(\d+)$')
COUNT = re.compile(r'^count #(\d+) (\d+)$')
EMIT = re.compile(r'(\w+|\[\d+\]) <- (\w+|\[\d+\])')


def kind(dst, src):
    if dst.startswith('['):
        return 'store'
    return 'load' if src.startswith('[') else 'move'


def read(dump):
    """The counted pieces of allocator code in `dump`, by their count's id, each as its region's
    entry block, its block (id, pc, entry window) and residual, or none outside a block, its text
    and its emits (destination, source); and how often each count ran."""
    pieces, counts = {}, {}
    region = block = residual = None
    for line in open(dump):
        line = line.rstrip('\n')
        if m := COUNT.match(line):
            counts[int(m.group(1))] = int(m.group(2))
            continue
        if m := REGION.match(line):
            region, block, residual = m.group(1), None, None
            continue
        if m := BLOCK.match(line):
            block, residual = (m.group(1), m.group(3), m.group(4)), None
            continue
        if m := RESIDUAL.match(line):
            residual = m.group(1)
            continue
        if m := COUNTED.match(line):
            text, id = m.group(1), int(m.group(2))
            emits = EMIT.findall(text)
            if emits:
                # A line outside a block (a region entry, a linked thunk) is its own place.
                inside = line.startswith(' ')
                pieces[id] = (region, block if inside else None, residual if inside else None, text, emits)
    return pieces, counts


def by_block(pieces, counts):
    """The loads, stores and moves each block ran, by its region's entry and its block."""
    ran = {}
    for id, (region, block, _, _, emits) in pieces.items():
        if block is None:
            continue
        of = ran.setdefault((region, block), Counter())
        for dst, src in emits:
            of[kind(dst, src)] += counts.get(id, 0)
    return ran


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('dump', nargs='?', default='working/window_dump.txt')
    ap.add_argument('--top', type=int, default=30)
    ap.add_argument('--blocks', action='store_true', help="each block's executed loads, stores and moves instead")
    ap.add_argument('--by', choices=['load', 'store', 'move'], help='rank by how many of these ran')
    ap.add_argument('--against', help="with --blocks, the dump whose blocks' counts to compare with")
    args = ap.parse_args()

    pieces, counts = read(args.dump)

    totals = Counter()
    for id, (_, _, _, _, emits) in pieces.items():
        for dst, src in emits:
            totals[kind(dst, src)] += counts.get(id, 0)
    print(f"executed: {totals['load']} loads, {totals['store']} stores, {totals['move']} moves")
    print()
    rank = (lambda ran: ran[args.by]) if args.by else (lambda ran: sum(ran.values()))
    if args.blocks and args.against:
        def by_id(pieces, counts):
            ran = {}
            for (_, block), of in by_block(pieces, counts).items():
                ran.setdefault((block[0], block[1]), Counter()).update(of)
            return ran
        base, head = by_id(*read(args.against)), by_id(pieces, counts)
        change = lambda b: abs(rank(head.get(b, Counter())) - rank(base.get(b, Counter())))
        print(f"{'loads':>21} {'stores':>21} {'moves':>21}  block (base -> dump)")
        for b in sorted(set(base) | set(head), key=lambda b: -change(b))[:args.top]:
            was, now = base.get(b, Counter()), head.get(b, Counter())
            print(''.join(f"{f'{was[kind]} -> {now[kind]}':>22}" for kind in ('load', 'store', 'move')) + f"  block {b[0]} pc {b[1]}")
        return
    if args.blocks:
        print(f"{'loads':>10} {'stores':>10} {'moves':>10}  block")
        merged = {}
        for (_, block), ran in by_block(pieces, counts).items():
            merged.setdefault(block, Counter()).update(ran)
        for block, ran in sorted(merged.items(), key=lambda b: -rank(b[1]))[:args.top]:
            print(f"{ran['load']:>10} {ran['store']:>10} {ran['move']:>10}  block {block[0]} pc {block[1]} {block[2]}")
        return
    def ran(id):
        emits = pieces[id][4]
        return counts.get(id, 0) * (sum(kind(dst, src) == args.by for dst, src in emits) if args.by else 1)
    hottest = sorted(pieces, key=lambda id: -ran(id))[:args.top]
    for id in hottest:
        _, block, residual, text, _ = pieces[id]
        where = f'block {block[0]} pc {block[1]} {block[2]}' if block else 'outside a block'
        print(f'{ran(id):>10}  {where}')
        if residual:
            print(f'{"":>10}    at {residual[:110]}')
        print(f'{"":>10}    {text[:160]}')


if __name__ == '__main__':
    main()
