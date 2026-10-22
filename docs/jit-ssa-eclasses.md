# JIT region SSA e-classes: requirements

Naming a region's SSA values by e-class (docs/jit-ssa.md). An e-class is a set of SSA values
that are one value on every path through the region. It is the stable name a value has, which
exits and rewrites will name values by. This document is the spec to check the code against, as
docs/jit-ssa.md is.

## E1. What an e-class is

- E1.1 Each SSA value is in exactly one e-class. E-classes are numbered densely, in the order of
  the first value of each.
- E1.2 Two values are in one e-class only if they are equal on every path on which both are
  defined.
- E1.3 Values that arrive at a merge from different predecessors are never put in one e-class
  for that reason. A Phi is never unioned with its arguments.
- E1.4 Trivial Phis, those all of whose Upsilons store one e-class, are left as they are. Merging
  them is a later pass.

## E2. Construction

- E2.1 Every definition starts an e-class of its own: each residual's outputs, each Phi, and each
  Incoming.
- E2.2 A `Move` renames. Its destination's value is unioned with its source's.
- E2.3 A version's context knows which of its frame's slots hold one value (Note [Value classes]).
  At the entry of a block that is a version, the values its context's equal slots hold there are
  unioned. A block's frame starts `offset` slots into the region's frame, so its context's slot
  `i` is the region's slot `offset + i`. A subblock has no context and unions nothing.
- E2.4 An exposed block's virtual entry has an Incoming for every variable. Its Incomings for
  slots its context makes equal are unioned by E2.3, at the exposed block's entry.
- E2.5 The state is a variable like any other. Each definition of it starts an e-class of its
  own.
- E2.6 Unions are of a union-find over the region's values. Their order doesn't matter.

## E3. Why the unions are sound

- E3.1 A context knows places equal only through copies. A load or a move makes its destination
  hold its source's value. A write moves a place to a class of its own. A guard learns facts about
  a class's value, never an equality between two classes. So two slots a context makes equal hold
  copies of one value on every path into the block, and unioning them can't merge values that
  differ on some path.
- E3.2 If value classes ever learn an equality another way, such as from a comparison a guard
  tested, E2.3 becomes unsound for it. Such an equality holds only past the guard, and would need
  a fresh name there.

## E4. Rebuilds

- E4.1 A region's blocks carry their context's equal slots, so a rebuild constructs the
  e-classes again from the rewritten blocks. E-class numbers are not kept across rebuilds.

## E5. Dumps and tests

- E5.1 Dumps and the trace show each definition's e-class next to its value.
- E5.2 Unit tests cover: a `Move` sharing its source's e-class; an output starting its own; a
  version's equal slots unioned at its entry, at its frame's offset; a merge's Phi kept apart from
  its arguments, which are kept apart from each other; two Phis unioned by their block's context;
  and a subblock unioning nothing.
