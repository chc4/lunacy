#!/usr/bin/env python3
"""Where a profile's time goes, by tier: from each profile recorded with call
graphs through frame pointers (as `just flamegraph` records them), the share of
samples in

  jit          JIT code (`jit_block_*` and a region's other code, `jit_region_*`,
               thunk stubs and the snapshot code, named by the `perf` feature's
               map), or anything it called: helpers, natives, window ops it calls
  jit (unnamed) a sample in code with no symbol, with no JIT block under it:
               JIT code the map doesn't name (its entry and exit)
  interpreter  the specializer running residuals (`Specializer::run`), and
               anything it called, but for the tiers below
  specialize   the specializer compiling blocks: its generators, versions,
               subblocks and thunks, and measuring calls for inlining
  contract     the contraction: finding a version's duplicates, rebuilding
               origins and trimming what they replaced, evicting versions
  jit compile  compiling blocks to machine code (`Specializer::jit_compile`)
  gc           the collector, and `collectgarbage` running a full collection
  other        anything else: startup, loading the chunk, teardown

A sample goes to the first of gc, jit compile, specialize or contract, jit,
interpreter whose frames are in its call chain, so compiling or collecting
from JIT code counts as compiling or collecting. Of specialize and contract,
the one whose frame is nearer the sample's leaf: code a rebuild compiles is
specializing, a version's search for duplicates is contracting. A sample in the kernel goes to the tier of
the user code that entered it; `kernel` is the share of samples in the kernel,
across the tiers.

A sample whose chain returns to the interpreter where JIT code does is JIT
time, though no frame of it names the JIT code (one on the `ret` of a function
it called). `perf script -F ip,sym` shows where a tier's samples are.

    tools/tiers.py [--freq HZ] [--top TIER] perf-a.data [perf-b.data ...]

With `--freq`, the frequency the profiles were recorded at (`perf record -F`),
each tier's time too: its samples over the frequency, as the program runs on
one thread. With `--top`, each profile's hottest functions in that tier, by
their own samples and by the samples of everything they called.

(`perf` must be on PATH, as in `nix develop`.)
"""
import re
import subprocess
import sys
from collections import Counter

TIERS = ['jit', 'jit (unnamed)', 'interpreter', 'specialize', 'contract', 'jit compile', 'gc', 'other']
GC = re.compile(r'lunacy::gc::|lunacy::vm::collectgarbage\b')
JIT_COMPILE = re.compile(r'Specializer>::jit_compile\b')
SPECIALIZE = re.compile(
    r'Specializer>::(compile|compile_one|subblock|version|block|new_block|make_\w+|inline_cost)\b'
    # A generator's own body (it runs while compiling); a residual it made is a
    # closure inside it, `emit_*::{closure#0}::{closure#N}`, which runs later.
    r'|lunacy::generators::emit_\w+::\{closure#0\}(\s|$)')
CONTRACT = re.compile(r'Specializer>::(contract|contractible|contract_joined|rebuild_queued|trim|evict)\b')
JIT = re.compile(r'\bjit_(block|region)_\d+|\bjit_thunk_stub\b|\bjit_snapshot_code\b')
INTERPRETER = re.compile(r'Specializer>::run\b')


# The kernel's half of the address space.
KERNEL = 1 << 63


def samples(path):
    """Each sample's frames, leaf first, as `perf script` prints them: (ip,
    symbol) pairs."""
    # Without the frames of inlined calls, which perf finds from debuginfo
    # about a thousand times slower than it reads the samples: a function
    # inlined into its caller is its caller's frame.
    out = subprocess.run(['perf', 'script', '--no-inline', '-i', path, '-F', 'ip,sym'],
                         capture_output=True, text=True, check=True).stdout
    frames = []
    for line in out.splitlines():
        line = line.strip()
        if not line:
            if frames:
                yield frames
            frames = []
            continue
        # `ip symbol`; the symbol may be absent.
        parts = line.split(None, 1)
        frames.append((int(parts[0], 16), parts[1] if len(parts) > 1 else '[unknown]'))
    if frames:
        yield frames


def jit_returns(path):
    """Where JIT code returns to in the interpreter."""
    returns = set()
    for frames in samples(path):
        jit = [i for i, (ip, sym) in enumerate(frames) if ip < KERNEL and JIT.search(sym)]
        if jit and jit[-1] + 1 < len(frames):
            returns.add(frames[jit[-1] + 1][0])
    return returns


def tier(frames, returns=frozenset()):
    """The sample's tier, by its user-space frames."""
    user = [sym for ip, sym in frames if ip < KERNEL]
    if not user:
        return 'other'
    for name, pattern in (('gc', GC), ('jit compile', JIT_COMPILE)):
        if any(pattern.search(f) for f in user):
            return name
    # The nearer the leaf of specializing and contracting.
    for f in user:
        if CONTRACT.search(f):
            return 'contract'
        if SPECIALIZE.search(f):
            return 'specialize'
    if any(JIT.search(f) for f in user) or any(ip in returns for ip, _ in frames[1:]):
        return 'jit'
    if user[0].startswith('[unknown]'):
        return 'jit (unnamed)'
    if any(INTERPRETER.search(f) for f in user):
        return 'interpreter'
    return 'other'


def top(path, name, count=25):
    """The hottest functions of the samples in tier `name`."""
    returns = jit_returns(path)
    own, within, total = Counter(), Counter(), 0
    for frames in samples(path):
        if tier(frames, returns) != name:
            continue
        total += 1
        user = [sym for ip, sym in frames if ip < KERNEL]
        own[user[0]] += 1
        within.update(set(user))
    print(f'== {path}: {total} samples in {name}')
    for title, counts in (('own', own), ('with callees', within)):
        print(f'  {title}')
        for sym, n in counts.most_common(count):
            print(f'  {100 * n / total:>6.1f}%  {sym[:150]}')


def main():
    args = sys.argv[1:]
    freq, only = None, None
    while args[:1] in (['--freq'], ['--top']):
        if args[0] == '--freq':
            freq = float(args[1])
        else:
            only = args[1]
        args = args[2:]
    if not args:
        sys.exit(__doc__)
    if only:
        for path in args:
            top(path, only)
        return
    width = max(len(p) for p in args)
    print(f"{'profile':<{width}}  {'samples':>7}  " + '  '.join(f'{t:>13}' for t in TIERS + ['kernel']))
    times = []
    for path in args:
        counts, kernel = Counter(), 0
        returns = jit_returns(path)
        for frames in samples(path):
            counts[tier(frames, returns)] += 1
            kernel += frames[0][0] >= KERNEL
        total = sum(counts.values())
        row = '  '.join(f'{100 * n / total:>12.1f}%' for n in [counts[t] for t in TIERS] + [kernel])
        print(f'{path:<{width}}  {total:>7}  {row}', flush=True)
        times.append((path, total, counts, kernel))
    if freq:
        print()
        print(f"{'profile':<{width}}  {'seconds':>7}  " + '  '.join(f'{t:>13}' for t in TIERS + ['kernel']))
        for path, total, counts, kernel in times:
            row = '  '.join(f'{n / freq:>12.3f}s' for n in [counts[t] for t in TIERS] + [kernel])
            print(f'{path:<{width}}  {total / freq:>6.3f}s  {row}')


if __name__ == '__main__':
    main()
