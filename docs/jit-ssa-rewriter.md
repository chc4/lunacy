# JIT region SSA rewriter: requirements

Rewriting a region's SSA form (docs/jit-ssa.md) by accumulated, deferred rewrites, after Pizlo's
insertion sets and in-place replacement
(<https://gist.github.com/pizlonator/cf1e72b8600b1437dda8153ea3fdb963>, "Arrays" and "Absence of
Use Lists"). This document is the spec to check the code against, as docs/jit-ssa.md is.

## W1. Accumulating rewrites

- W1.1 A `Rewriter` accumulates rewrites against the instructions of one SSA graph, by
  instruction id. Nothing changes until a rebuild. Iterating the graph while rewriting it is safe.
- W1.2 Insertion: an instruction inserted at a place: before an instruction, at a node's start (a
  Phi among its Phis), at its end before the residual ending it, or on an edge. An edge's
  insertions go at the end of its source if it is the source's only edge, else in a block on the
  edge. Several insertions at one place keep the order they were made in, and come before the
  instruction they are inserted before, and its replacement if it has one. An insertion's values
  are numbered past the graph's, so later insertions can use them. A residual inserted before an
  instruction may be lifted, reading what reaches it.
- W1.3 Replacement: an instruction replaced in place by an op using given values, or by `Nop`.
  An identity: an instruction's one definition is a given value, which dominates its uses. The
  instruction is gone and its uses use the value, through chains of identities; a Phi's Upsilons
  go with it.
- W1.4 `Nop` is a `JitResidual`. An instruction replaced by `Nop` is removed by the rebuild.
- W1.5 Phis, Upsilons and Incomings are instructions like any other: passes rewrite them as they
  rewrite residuals, and a rebuild copies them as it copies the rest.
- W1.6 A rewrite keeps each use dominated by its definition. An insertion's definitions replace
  the values it shadows in the uses it dominates. A residual names only slots that are variables
  already.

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

- W3.1 A rebuild is one forward walk over the graph's nodes from its start, which copies each node
  into a new graph when the walk first reaches it, the new graph's nodes and instructions in the
  order visited. A node's instructions are copied in order, with the insertions before each, each
  replaced if it was, and `Nop`s dropped. Node, instruction and value numbers are not stable
  across a rebuild.
- W3.2 A copied node is cut after its first jump or exit that no guard can skip. The walk follows
  the edges of what is left: a node's own, or a rewritten jump's, which stores into the Phis of the
  nodes it newly reaches.
- W3.3 Dead code elimination falls out of the walk. A node it doesn't reach isn't in the rebuilt
  graph, and an Upsilon into a node its own no longer goes on to is dropped.
- W3.4 Only segments are found again: an inserted guard splits its node, and each block's segments
  are renumbered by the residuals they hold, so an insertion lengthens its segment and moves the
  ones after it, and a removal shortens it.
- W3.5 The exposed blocks and the variables are the graph's own, kept across rebuilds.
- W3.6 A rebuild doesn't trace. A pass that rebuilds traces the new graph under its own name, as
  the first build is traced as `build`, so a region's graphs in the trace are its passes in order.

## W4. Tests

Unit tests cover: an insertion lengthening its segment and moving the later ones; an inserted
guard and side exit adding segments; a `Nop` removing an instruction; a removed guard making a
block unreachable, and the rebuild dropping it; a redirected jump dropping the block it used to
reach; insertion order before one instruction; and the guard rules of W2 refused.
