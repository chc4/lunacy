#!/usr/bin/env python3
"""Summarize a trace the `tracing` feature writes (lunacy.fxt), read with
Perfetto's trace processor as Perfetto's UI reads it: its tracks, slices and
events, and its JIT bailouts by reason and by where they are.

    tools/perfetto_summary.py working/lunacy.fxt

(in the devshell, whose `trace_processor_shell` it runs; `just trace` runs it)
"""
import os
import shutil
import sys
from perfetto.trace_processor import TraceProcessor, TraceProcessorConfig

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import trace_sql

def verify_trace(filename):
    try:
        # TraceProcessor can take a while to load large traces
        tp = TraceProcessor(trace=filename, config=TraceProcessorConfig(bin_path=shutil.which('trace_processor_shell')))
        print(f"Successfully loaded trace: {filename}")

        # Check for tracks
        qr = tp.query("SELECT count(*) as cnt FROM track")
        track_count = next(qr).cnt
        print(f"Number of tracks: {track_count}")

        # Check for slices
        qr = tp.query("SELECT count(*) as cnt FROM slice")
        slice_count = next(qr).cnt
        print(f"Number of slices: {slice_count}")

        # Check for threads
        qr = tp.query("SELECT count(*) as cnt FROM thread")
        thread_count = next(qr).cnt
        print(f"Number of threads: {thread_count}")

        # Check for process
        qr = tp.query("SELECT count(*) as cnt FROM process")
        process_count = next(qr).cnt
        print(f"Number of processes: {process_count}")

        if slice_count > 0 or track_count > 0:
            print("Trace seems valid and contains data.")

            # Print a summary
            print("\n--- Trace Summary ---")
            qr = tp.query("SELECT category, name, count(*) as cnt FROM slice GROUP BY category, name ORDER BY cnt DESC")
            print(f"{'Category':<15} | {'Name':<20} | {'Count':<10}")
            print("-" * 50)
            for row in qr:
                print(f"{row.category:<15} | {row.name:<20} | {row.cnt:<10}")

            print("\n--- Time ---")
            run = next(iter(tp.query("SELECT COALESCE(SUM(dur), 0) AS ns FROM slice WHERE category = 'interpreter' AND name = 'run'"))).ns
            compile = next(iter(tp.query("SELECT COALESCE(SUM(dur), 0) AS ns, COUNT(*) AS n FROM slice WHERE category = 'jit' AND name = 'compile'")))
            print(f"run {run / 1e6:.1f} ms, JIT compiling {compile.ns / 1e6:.1f} ms in {compile.n} regions, "
                  f"run less compiling {(run - compile.ns) / 1e6:.1f} ms")

            print("\n--- JIT Bailout Reasons ---")
            qr = tp.query("""
                SELECT
                    args.display_value as reason,
                    count(*) as cnt
                FROM slice
                JOIN args ON slice.arg_set_id = args.arg_set_id
                WHERE slice.category = 'jit' AND slice.name = 'bailout' AND args.key = 'reason'
                GROUP BY reason
                ORDER BY cnt DESC
            """)
            print(f"{'Reason':<25} | {'Count':<10}")
            print("-" * 40)
            for row in qr:
                print(f"{row.reason:<25} | {row.cnt:<10}")

            print("\n--- JIT Bailouts by Reason, Function and Block ---")
            qr = tp.query("""
                SELECT
                    extract_arg(slice.arg_set_id, 'reason') as reason,
                    extract_arg(slice.arg_set_id, 'source') as source,
                    extract_arg(slice.arg_set_id, 'line') as line,
                    extract_arg(slice.arg_set_id, 'block_id') as block,
                    extract_arg(slice.arg_set_id, 'off') as off,
                    count(*) as cnt
                FROM slice
                WHERE slice.category = 'jit' AND slice.name = 'bailout'
                GROUP BY reason, source, line, block, off
                ORDER BY cnt DESC
                LIMIT 20
            """)
            for row in qr:
                print(f"{row.cnt:>10} | {str(row.reason):<30} | {row.source}:{row.line} block {row.block} at {row.off}")
            inlined(filename)
        else:
            print("Trace loaded but seems empty of slices/tracks.")

    except Exception as e:
        print(f"Failed to load trace with perfetto TraceProcessor: {e}")
        # Try to read the first few bytes to see if it's even FXT
        try:
            with open(filename, 'rb') as f:
                header = f.read(8)
                print(f"First 8 bytes of file: {header.hex()}")
        except:
            pass
        sys.exit(1)

def inlined(filename):
    """The calls inlined: how many, in how many copies, and how many made their frames, and why."""
    tp = trace_sql.connect(filename)
    print("\n--- Inlined Calls ---")
    totals = next(iter(tp.query("SELECT COUNT(*) AS calls, COALESCE(SUM(copies), 0) AS copies, "
                                "COALESCE(SUM(made), 0) AS made, COALESCE(SUM(made > 0), 0) AS calls_made FROM inline_calls")))
    print(f"{totals.calls} calls inlined in {totals.copies} copies; "
          f"{totals.calls_made} calls made their frame, in {totals.made} copies")
    print("\nPlaces code makes frames, by what observes them:")
    for row in tp.query("SELECT by, COUNT(*) AS n FROM frames_made GROUP BY by ORDER BY n DESC LIMIT 10"):
        print(f"{row.n:>10} | {row.by}")
    print("\nThe calls with the most copies (caller line:pc -> callee line):")
    for row in tp.query("SELECT line, pc, callee, copies, made FROM inline_calls ORDER BY copies DESC, line, pc LIMIT 10"):
        print(f"{row.copies:>10} copies, {row.made:>4} made | {row.line}:{row.pc} -> {row.callee}")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        print("Usage: python3 verify_perfetto.py <filename>")
    else:
        verify_trace(sys.argv[1])
