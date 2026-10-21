"""Disassemble the functions of a binary whose demangled names contain a pattern, demangled by
the `demangle` bin (objdump's -C leaves v0 symbols with enum const generics mangled).

    python3 tools/fn_asm.py <binary> <pattern> [--demangle target/jit_disasm/release/demangle]
"""
import argparse
import subprocess


def demangle(tool, text):
    return subprocess.run([tool], input=text, capture_output=True, text=True, check=True).stdout


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("binary")
    parser.add_argument("pattern")
    parser.add_argument("--demangle", default="target/jit_disasm/release/demangle")
    args = parser.parse_args()
    symbols = demangle(args.demangle, subprocess.run(["objdump", "-t", args.binary], capture_output=True, text=True, check=True).stdout)
    found = []
    for line in symbols.splitlines():
        fields = line.split(None, 5)
        # address, flags, section, size, name; text symbols only.
        if len(fields) < 6 or ".text" not in line or args.pattern not in fields[-1]:
            continue
        parts = line.split()
        try:
            at = int(parts[0], 16)
            size = int(next(p for p in parts[2:] if len(p) == 16 and all(c in "0123456789abcdef" for c in p)), 16)
        except (ValueError, StopIteration):
            continue
        if size:
            found.append((at, size, fields[-1]))
    for at, size, name in found:
        print(f"===== {name} ({size} bytes)")
        dump = subprocess.run(["objdump", "-d", "--no-show-raw-insn", f"--start-address={at:#x}", f"--stop-address={at + size:#x}", args.binary], capture_output=True, text=True, check=True).stdout
        for asm in demangle(args.demangle, dump).splitlines():
            if asm.startswith(" ") and ":" in asm:
                print(asm)


if __name__ == "__main__":
    main()
