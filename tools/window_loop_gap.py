#!/usr/bin/env python3
"""Where the loads, stores and moves one revision's window allocation runs differ from
another's, from their saved window dumps (`just window-dumps-save`): in the blocks of
the base's loops whose headers the head's dump does not list as loop headers, in the
other blocks, outside blocks, and in regions only one dump has. Each base loop missing in the head is listed with
the difference in its blocks; nested loops share blocks, so those lines overlap.

The base's dumps list each region's loops as `loops <header>: <blocks> | ...` and the
head's its loop headers as `loop headers <headers>`. Regions are matched by their
entry block.

    window_loop_gap.py <base dir> <head dir> [benchmark ...]
"""
import argparse
import os
import re
from collections import Counter

from window_hot import by_block, kind, read

REGION = re.compile(r'^== region entered at block (\d+)$')
KINDS = ('load', 'store', 'move')


def loops(dump):
    """Each region's `loops` line, as its headers' blocks, and its `loop headers` line."""
    of, headers = {}, {}
    region = None
    for line in open(dump):
        if m := REGION.match(line):
            region = m.group(1)
        elif line.startswith('loops '):
            of[region] = {h: set(blocks.split()) for h, blocks in (part.split(':') for part in line[6:].split(' | ') if part.strip())}
        elif line.startswith('loop headers'):
            headers[region] = set(line[12:].split())
    return of, headers


def ran(dump):
    """What each block ran, by region and block id, each block's pc, and what ran outside a block."""
    pieces, counts = read(dump)
    blocks = {(region, block[0]): of for (region, block), of in by_block(pieces, counts).items()}
    pcs = {(region, block[0]): block[1] for region, block, _, _, _ in pieces.values() if block is not None}
    outside = Counter()
    for id, (_, block, _, _, emits) in pieces.items():
        if block is None:
            for dst, src in emits:
                outside[kind(dst, src)] += counts.get(id, 0)
    return blocks, pcs, outside


def show(name, diff):
    return f"{name:<34}" + ''.join(f"{diff[kind]:>+12}" for kind in KINDS)


def compare(base, head):
    base_loops, _ = loops(base)
    _, head_headers = loops(head)
    base_ran, base_pcs, base_outside = ran(base)
    head_ran, head_pcs, head_outside = ran(head)
    moved = sum(1 for key in set(base_pcs) & set(head_pcs) if base_pcs[key] != head_pcs[key])
    missed = {}
    for region, of in base_loops.items():
        if region not in head_headers:
            continue
        for header, blocks in of.items():
            if header not in head_headers[region]:
                missed[(region, header)] = blocks
    in_missed = {(region, b) for (region, _), blocks in missed.items() for b in blocks}
    groups = {'in missed loops': Counter(), 'other blocks': Counter(), 'outside blocks': head_outside.copy(), 'in unmatched regions': Counter()}
    groups['outside blocks'].subtract(base_outside)
    per_loop = {key: Counter() for key in missed}
    for key in set(base_ran) | set(head_ran):
        diff = Counter(head_ran.get(key, {}))
        diff.subtract(base_ran.get(key, {}))
        region, block = key
        if region not in head_headers or region not in base_loops:
            groups['in unmatched regions'].update(diff)
            continue
        groups['in missed loops' if key in in_missed else 'other blocks'].update(diff)
        for (r, header), blocks in missed.items():
            if r == region and block in blocks:
                per_loop[(r, header)].update(diff)
    matched = len(set(base_loops) & set(head_headers))
    return groups, per_loop, missed, (matched, len(base_loops), len(head_headers), moved)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('base')
    ap.add_argument('head')
    ap.add_argument('benchmarks', nargs='*')
    args = ap.parse_args()
    names = args.benchmarks or sorted(f[:-4] for f in os.listdir(args.base) if f.endswith('.txt'))
    print(f"{'head - base':<34}" + ''.join(f"{kind + 's':>12}" for kind in KINDS))
    for name in names:
        groups, per_loop, missed, regions = compare(os.path.join(args.base, name + '.txt'), os.path.join(args.head, name + '.txt'))
        total = Counter()
        for diff in groups.values():
            total.update(diff)
        print(f'{name}: {regions[0]} regions matched, of {regions[1]} in base and {regions[2]} in head; {regions[3]} blocks at other pcs')
        print(show('  all', total))
        for group, diff in groups.items():
            print(show(f'  {group}', diff))
        for (region, header), diff in sorted(per_loop.items(), key=lambda item: -sum(abs(v) for v in item[1].values()))[:5]:
            print(show(f'    loop {header} ({len(missed[(region, header)])} blocks)', diff))


if __name__ == '__main__':
    main()
