# JIT region SSA: requirements

The first step toward SSA in the JIT: build an SSA form of a region's residuals before it is
compiled. Nothing consumes it yet. Code generation, region selection and linking are unchanged by
this step. This document is the spec to check the code against; when they disagree, the code is
wrong or the disagreement is raised, and the document is not edited to match.

Reference: Filip Pizlo's notes on SSA in Phi/Upsilon ("Pizlo") form,
<https://gist.github.com/pizlonator/cf1e72b8600b1437dda8153ea3fdb963>, and its shorter companion
<https://gist.github.com/pizlonator/79b0aa601912ff1a0eb1cb9253f5e98d>.

## R1. Phi/Upsilon form

- R1.1 SSA values are defined by instructions. A residual that writes several slots defines one
  value per slot.
- R1.2 A Phi has a shadow variable. `Upsilon(v, ^phi)` sets phi's shadow variable to `v`. `phi =
  Phi()` reads it. The Upsilon's phi is a field of the instruction, not one of its uses: it is not
  a data-flow edge.
- R1.3 Phi and Upsilon have effects on one abstract heap, SSAState: an Upsilon writes it and a Phi
  reads it. A helper on the instruction type reports this.
- R1.4 Blocks and edges carry no SSA information: no block arguments, and a Phi may appear
  anywhere in its node's instructions. The builder puts Phis first in their node, and each
  Upsilon at the end of a predecessor, before that node's control residual.
- R1.5 A utility gives each Phi's Upsilons (Pizlo's "Phi arguments") in one walk.

## R2. The instruction type: `JitResidual`

- R2.1 `JitResidual` extends the specializer's `Residual` with the pseudo-instructions `Phi` and
  `Upsilon`. A region residual is carried as itself, unchanged.
- R2.2 **Added beyond the brief:** an `Incoming(var)` pseudo-instruction. It is the value a
  variable has when a virtual entry is entered: what the stack, or the interpreter's state,
  holds there. A virtual entry's Upsilons need a value to store, and this is it.
- R2.3 Each instruction lists the values it uses and the values it defines, with the variable each
  definition is of. These lists are the SSA. The residual itself is not rewritten.
- R2.4 An `Exit(block)` pseudo-instruction is a bailout along an edge leaving the region (R8.4).

## R3. Variables

- R3.1 A stack variable is a slot of the region's frame, numbered from the region entry's base, as
  the window allocator numbers them: a slot an inlined callee names is shifted by its frame's
  offset. The region's stack variables are the slots any of its residuals read or write. A slot
  no residual names stays in its stack home and isn't a variable.
- R3.2 **State** is one more variable, from the mid-task addition: cells, and every other side
  effect beyond the stack variables, are one state variable. A residual that may observe a side
  effect takes it as a use. A residual that may cause one also defines a new state. Ordering
  between effectful residuals, and between them and bailouts, then follows from data flow alone.
  State is linear. A residual defining state also uses the state before it, and at most one state
  value is current at any point.
- R3.3 What counts as a side effect is declared, never guessed from code. A window op's
  declaration (`reads`, `writes`, `upvalues`, `sets_upvalues`, `cells`, `frame`) says whether it
  uses or defines state. **Added beyond the brief:** the declaration is exposed on `Window`. Two
  ops whose bodies touch state without declaring it, `GetTableHref` reading table memory through a
  witness and `SetTop` writing the frame's top, are declared `reads` and `writes`. Emitted ops
  touch only their operands' registers.
- R3.4 **Decision:** a cell may be open onto a stack slot below the frame (Note [Window memory]).
  So an op touching cells also uses those slots, and one setting an upvalue also defines them. It
  uses and defines state as well. Treating the cells as state alone would make SSA say a slot was
  unchanged across a store into it through a cell.
- R3.5 Residuals the region cannot see inside (`Exec`, frame ops, `GC`, calls other than a Lua call,
  and any residual the window allocator treats as a flush) use every stack variable and state, and
  define every stack variable and state.
- R3.6 A Lua call of R(A) uses its closure and arguments, or every slot from R(A) on when it passes
  up to the top. It defines every slot from R(A) on, which its callee's frame overlays. Below R(A)
  its callee can write only a slot a cell is open onto, so it uses and defines every slot below
  except those the call says no cell is open onto (its `apart`). It uses and defines state. An
  `Arrive` after it uses and defines only the results it pads, and the state for the top.
- R3.7 What a residual may touch through a range or a cell (every slot from R(A) on, a cell's
  homes) touches only slots that are variables. It never makes another slot one.

## R4. Residual reads and writes

- R4.1 Slot uses and definitions come from what residuals declare: a window or emitted op's
  operands and their accesses, an inline guard's tested slot, an inlined call's callee slot and
  the frame slots it nils, and a table guard's table slot. An `Update` access is a use and a
  definition.
- R4.2 A possible write, such as a store through a cell, is a use and a definition of the slot.
- R4.3 A liveness hint is not a write. The temporaries that die past an inlined call's results
  keep their values.
- R4.4 The frame offset across `Enter`, `Leave`, `Inline`, `InlineReturn` and `Uninline` follows the
  window allocator's rule. Moving the base is a side effect: those residuals use and define state.

## R5. Extended basic blocks

- R5.1 Dominance is computed over EBB segments, each a `(block, start, end)` triple of residual
  offsets, not over whole blocks.
- R5.2 A guard ends its segment. It passes to the residual two after it and fails to the one
  right after it. The failing residual is a segment of its own, `(block, i+1, i+2)`, and the
  passing code starts a new one at `i+2`. So a value defined after a guard never dominates that
  guard's side exit, and isn't live into the whole block.
- R5.3 A control residual (jump, select, branch, thunk, trip, return, tail call) ends its segment.
  A segment that ends without one falls through to the segment after it.
- R5.4 Only residuals the block's code runs are segmented: up to its first jump or thunk that no
  guard can skip.

## R6. Exposed blocks and the region's blocks

- R6.1 Only loop headers are exposed: blocks that other JIT regions may jump into, which will get
  JIT label entries. A loop header is the target of a retreating edge of the depth-first walk from
  the region root (Note [Region root]). The region's entry block is exposed too, since the
  interpreter enters it. **Assumption:** the brief named only loop headers.
- R6.2 Every other block is entered only from inside its region. Another region reaching it
  duplicates it into itself, and merges back only at exposed blocks.
- R6.3 The SSA region's blocks are the blocks reachable from the entry through:
  - a block selected for the region and not compiled yet, or
  - a block compiled already by another region that is not exposed there. It is duplicated.
- R6.4 An edge to an exposed block of another region, or to a block neither selected nor
  compiled (a cold edge), leaves the region and is a bailout (R8).
- R6.5 Every cycle of a region's graph has a retreating edge, so every cycle passes through an
  exposed block. That makes duplication finite.
- R6.6 Each region records its exposed blocks, which later regions read when they classify edges.

## R7. Virtual entries

- R7.1 Each exposed block has a virtual entry block as an extra predecessor. It holds one
  `Incoming` and one Upsilon for each variable the block carries in, and continues into the
  exposed block.
- R7.2 An exposed block carries in every stack variable of the region and state. **Decision:**
  every bailout uses every variable (R8), so all of them are live into every exposed block anyway.
- R7.3 Each exposed block has a Phi for every variable, whatever its number of predecessors.
  Simplifying trivial Phis is a later pass.
- R7.4 A start node, with no instructions, precedes every virtual entry, so dominance has one
  root. **Added beyond the brief.**

## R8. Bailouts

- R8.1 A bailout uses every stack variable and state, so the interpreter it resumes in sees a
  coherent stack and state.
- R8.2 Bailouts are: thunks, trips, cold edges, edges to another region's exposed blocks, patchable
  jumps (a trip can unlink them into exits), returns, and tail calls.
- R8.4 Every bailout is in the graph, never elided, since code motion must respect each one. An
  edge from a jump, select or branch that leaves the region goes to an exit node of its own. The
  node holds one `Exit` instruction, which uses every variable, and the edge keeps its label. The
  jump itself uses only what it reads.
- R8.3 A guard is not itself a bailout. Its side exit is the residual after it, which is.

## R9. Construction

- R9.1 Phis are placed at the iterated dominance frontier of each variable's definitions (Cytron
  et al.), on top of R7.3's Phis at exposed blocks. Values are renamed along the dominator tree.
- R9.2 Dominators are computed with Cooper, Harvey and Kennedy's iterative algorithm. Pizlo
  suggests Lengauer–Tarjan. Regions are small and the result is the same. **Decision.**
- R9.3 An Upsilon goes at the end of each predecessor of a node with Phis, before that
  predecessor's control residual. A control residual that defines a value would put the
  Upsilon before that definition. No guard defines one, and the builder asserts it.

## R10. Integration and checking

- R10.1 Every region compiled builds its SSA, by default, before its window is planned. Nothing
  reads it apart from the exposed-block record (R6.6) and the check.
- R10.2 Debug builds check the result: each value has one definition; each use is dominated by
  its definition (earlier in the same node, or in a dominating node); each Phi has at least one
  Upsilon; each Upsilon names a Phi; each instruction that defines state also uses it.
- R10.3 Unit tests cover: a guard's side exit not seeing values defined past the guard, a loop
  header's Phis and back-edge Upsilons, a virtual entry's Incoming/Upsilon pairs, state threaded
  through effectful ops and used by bailouts, and duplication of another region's unexposed
  blocks.

## Out of scope for this step

Consuming the SSA in code generation; emitting label entries at exposed blocks; duplicating
blocks in generated code; Phi simplification and dead code elimination; finer abstract heaps
than one state variable.
