#!/usr/bin/env python3
"""Whether two window dumps (`just window-dump`) hold the same window allocation, addresses aside:
the code a run's JIT emitted for the window, per region and block, and how often each piece ran.
Prints that they match, or how many lines differ and the first hunks that do, each with the
region and block it is in (`just window-dumps-diff`).

    window_dump_diff.py NAME BEFORE AFTER [--hunks N]
"""
import argparse
import difflib
import re

ADDRESS = re.compile(r'0x[0-9a-f]{6,}')


def lines(path):
    with open(path) as f:
        return [ADDRESS.sub('0x…', line.rstrip('\n')) for line in f]


def place(text, at):
    """The region and block line `at` of `text` is in."""
    region = block = '(before any region)'
    for line in text[:at + 1]:
        if line.startswith('== region'):
            region, block = line, '(region entry)'
        elif line.startswith('block '):
            block = line.split(' entered with')[0]
    return region, block


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('name')
    ap.add_argument('before')
    ap.add_argument('after')
    ap.add_argument('--hunks', type=int, default=3)
    args = ap.parse_args()
    before, after = lines(args.before), lines(args.after)
    matcher = difflib.SequenceMatcher(None, before, after, autojunk=False)
    hunks = [op for op in matcher.get_opcodes() if op[0] != 'equal']
    if not hunks:
        print(f'{args.name}: the same')
        return
    changed = sum(max(i2 - i1, j2 - j1) for _, i1, i2, j1, j2 in hunks)
    print(f'{args.name}: {changed} lines differ in {len(hunks)} places')
    for tag, i1, i2, j1, j2 in hunks[:args.hunks]:
        region, block = place(before, i1)
        print(f'  {region} / {block}')
        for line in before[i1:i2][:6]:
            print(f'    - {line[:200]}')
        for line in after[j1:j2][:6]:
            print(f'    + {line[:200]}')


if __name__ == '__main__':
    main()
