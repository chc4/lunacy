#!/usr/bin/env python3
"""The time ascent spent in each rule of the trace builder's dataflow, summed over every region a
run compiled: from the `scc_times_summary` reports an `ascent_profiling` build writes to stderr
after each evaluation (`just ascent-rule-times`). Prints the evaluations' total time, then the
slowest rules first with their share of it, then the slowest SCCs with their iterations and the
time their rules took, the rest being ascent's between them, then the largest relations by their
rows summed over the evaluations, with their rows in the largest evaluation.

    ascent_rule_times.py STDERR [--top N]
"""
import argparse
import re
from collections import Counter

UNITS = {'ns': 1e-9, 'µs': 1e-6, 'us': 1e-6, 'ms': 1e-3, 's': 1.0}


def seconds(duration):
    m = re.fullmatch(r'([0-9.]+)(ns|µs|us|ms|s)', duration.strip())
    return float(m.group(1)) * UNITS[m.group(2)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('stderr')
    ap.add_argument('--top', type=int, default=25)
    args = ap.parse_args()
    rules, sccs, rows, most = Counter(), Counter(), Counter(), Counter()
    iterations, in_rules, members = Counter(), Counter(), {}
    evaluations = 0
    rule = scc = None
    with open(args.stderr) as f:
        for line in f:
            line = line.rstrip('\n')
            if line == 'ascent rule times':
                evaluations += 1
            elif m := re.match(r'scc (\d+): iterations: (\d+), time: (\S+)', line):
                scc = m.group(1)
                iterations[scc] += int(m.group(2))
                sccs[scc] += seconds(m.group(3))
            elif m := re.match(r'  sum of rule times: (\S+)', line):
                in_rules[scc] += seconds(m.group(1))
            elif m := re.fullmatch(r'(\w+) size: (\d+)', line):
                rows[m.group(1)] += int(m.group(2))
                most[m.group(1)] = max(most[m.group(1)], int(m.group(2)))
            elif line.startswith('  rule '):
                rule = line[len('  rule '):]
            elif rule is not None and (m := re.match(r'    time: (\S+)', line)):
                rules[rule] += seconds(m.group(1))
                members.setdefault(scc, set()).add(rule.split(' <--')[0])
                rule = None
    total = sum(sccs.values())
    print(f'{evaluations} evaluations, {total * 1e3:.1f} ms in all')
    for rule, time in rules.most_common(args.top):
        print(f'{time * 1e3:9.2f} ms {100 * time / total:5.1f}%  {rule}')
    print(f'{"scc":>9} {"rules":>9} {"iterations":>10}  relations it derives')
    for scc, time in sccs.most_common(args.top):
        print(f'{time * 1e3:6.2f} ms {in_rules[scc] * 1e3:6.2f} ms {iterations[scc]:10}  {" ".join(sorted(members.get(scc, ())))}')
    print(f'{"rows":>10} {"largest":>9}  relation')
    for relation, count in rows.most_common(args.top):
        print(f'{count:10} {most[relation]:9}  {relation}')


if __name__ == '__main__':
    main()
