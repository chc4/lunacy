"""Print the stencils of `tools/fn_asm.py`'s output whose names contain every word of a pattern,
with their paths shortened and their instructions numbered.

    python3 tools/print_stencils.py <fn_asm output> <pattern>...
"""
import re
import sys

dump, patterns = sys.argv[1], sys.argv[2:]
blocks, current = {}, None
for line in open(dump):
    if line.startswith("====="):
        current = line.strip()
        blocks[current] = []
    elif current:
        blocks[current].append(line.rstrip("\n"))


def short(name):
    name = re.sub(r"lunacy::(specialize|generators|vm)::", "", name)
    name = name.replace("<Specializer>::make_href_thunk::{closure#0}::", "").replace("<Context>::recheck::", "")
    return name


for pattern in patterns:
    for name, lines in blocks.items():
        if pattern not in short(name):
            continue
        print(short(name))
        for n, line in enumerate(lines, 1):
            asm = re.sub(r"^ +[0-9a-f]+:\s+", "", line)
            asm = re.sub(r"<[^>]*(__stencil|__next|__exit1|__to_cold)[^>]*>+", lambda m: "<" + m.group(1) + ">", short(asm))
            print(f"{n:3}  {asm}")
        print()
