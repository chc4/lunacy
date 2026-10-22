# JIT region SSA rewriter: requirements

Rewriting a region's SSA form (docs/jit-ssa.md) by accumulated, deferred rewrites, after Pizlo's
insertion sets and in-place replacement
(<https://gist.github.com/pizlonator/cf1e72b8600b1437dda8153ea3fdb963>, "Arrays" and "Absence of
Use Lists"). This document is the spec to check the code against, as docs/jit-ssa.md is.

## W1. Accumulating rewrites

- W1.1 A `Rewriter` accumulates rewrites against the instructions of one SSA graph, by
  instruction id. Nothing changes until a rebuild. Iterating the graph while rewriting it is safe.
- W1.2 Insertion: a residual inserted before an instruction. Several insertions before the same
  instruction keep the order they were made in. They all come before the instruction, and before
  its replacement if it has one.
- W1.3 Replacement: an instruction replaced in place by a residual, or by `Nop`.
- W1.4 `Nop` is a `JitResidual`. An instruction replaced by `Nop` is removed by the rebuild.
- W1.5 Rewrites name residual instructions only. Phis, Upsilons and Incomings are derived by each
  build, so a rewrite of one is refused.

## W2. Guards and their side exits

A guard's side exit is exactly the residual after it, which a passing guard skips.

- W2.1 Nothing is inserted before a guard's side exit.
- W2.2 A guard is inserted together with its side exit, both before the same instruction. The
  rewriter has a helper that does this.
- W2.3 A guard replaced by anything other than a guard has its side exit removed in the same
  rewrite. The rewriter has a helper that removes both. A residual that isn't a guard is never
  replaced by one.
- W2.4 A rebuilt block never ends in a guard.

The rebuild asserts each of these.

## W3. Rebuilding

- W3.1 A rebuild is one forward walk over the region's blocks, from the region entry. Each block
  is rewritten once, when the walk first reaches it. Its residuals are the residual instructions of
  its segments in order, with the insertions before each, each replaced if it was, and `Nop`s
  dropped.
- W3.2 A rewritten block is cut after its first jump or exit that no guard can skip, as a region's
  blocks are. The walk follows the jumps of what is left. A jump to one of the region's blocks
  continues the walk, with the frame offset at the jump. Any other jump leaves the region.
- W3.3 Dead code elimination falls out of the walk. A block no rewritten jump reaches is never
  visited and isn't in the rebuilt region.
- W3.4 The rebuilt blocks go through the same build as the first: segments, exposed blocks,
  virtual entries, Phis, Upsilons and value numbers are all derived anew. So an insertion lengthens
  its segment and moves the ones after it, an inserted guard splits its segment, and a removal
  shortens it.
- W3.5 The walk starts only at the region entry. The loop headers are found again, since no label
  has been published before code is generated.
- W3.6 A rebuild doesn't trace. A pass that rebuilds traces the new graph under its own name, as
  the first build is traced as `build`, so a region's graphs in the trace are its passes in order.

## W4. Tests

Unit tests cover: an insertion lengthening its segment and moving the later ones; an inserted
guard and side exit adding segments; a `Nop` removing an instruction; a removed guard making a
block unreachable, and the rebuild dropping it; a redirected jump dropping the block it used to
reach; insertion order before one instruction; and the guard rules of W2 refused.
