//! Lowering a region's SSA through the template JIT's machinery: each block of the region as
//! residuals again, made from its SSA. See Note [SSA lowering].

use super::*;
#[cfg(feature = "unreachable")]
use crate::unreachable;
use crate::ssa::{InstId, JitResidual, NodeId, NodeKind, Ssa, Value, Var};
use crate::window_alloc::Values;

// Note [SSA lowering]
// ~~~~~~~~~~~~~~~~~~~
// A region's SSA is lowered by making each of its blocks residuals again, which the template JIT
// plans and lays out as it does its own blocks'. The window allocator's keys name the values: a
// slot's key is the slot, holding its memory, and a vreg's is past the frame's slots. A load is a
// `Move` from the slot's key to the vreg's, a store one back, so the window carries a value from
// one to the other as it carries one slot's to another's. A window op runs on its vregs' keys,
// and an op updating an operand in place copies its input's key to its output's first. Memory
// Phis need no code: a slot is its own key on every path.
//
// The window drops a vreg once it is dead: after its last use in a block, and where code starts
// that it isn't live into. A residual whose code hands over to the interpreter records the
// location it was lifted from, and only there is the stack up to date. A thunk's stores, and those
// on an edge leaving the region, are made as the code leaves, from wherever the window has the
// values, so the code staying in the region keeps the window it had.
//
// Only an exposed block's code is entered from outside its region: no vreg is live into it, its
// window holding slots alone. Another block's is a copy of it for this region, which only the
// region's own jumps go to.
//
// A region is lowered only if its SSA has no block on an edge, and no code in a virtual entry,
// which its code would need stubs for, no vreg Phi, which its edges would need a parallel move
// for, and no vreg live past a residual that flushes the window, where the collector would not
// see it and a call could run code reusing its spill slot.

/// Each value's position among the vregs, which their keys and liveness are by.
struct Vregs {
    of: Vec<u32>,
    count: usize,
}

impl Vregs {
    fn new(ssa: &Ssa) -> Vregs {
        let mut count = 0;
        let of = ssa
            .values
            .iter()
            .map(|&(_, var)| match var {
                Var::Reg => {
                    count += 1;
                    count as u32 - 1
                }
                _ => u32::MAX,
            })
            .collect();
        Vregs { of, count: count as usize }
    }

    fn get(&self, value: Value) -> Option<usize> {
        Some(self.of[value.0 as usize]).filter(|&at| at != u32::MAX).map(|at| at as usize)
    }

    /// The key the window names a value by: a slot's memory its slot's, a vreg's past the frame's.
    fn key(&self, ssa: &Ssa, value: Value) -> usize {
        match ssa.values[value.0 as usize].1 {
            Var::Slot(slot) => slot,
            Var::Reg => SLOT_KEYS + self.of[value.0 as usize] as usize,
            Var::State => unreachable!("the state has no key"),
        }
    }
}

/// The vregs live into each node, a bit each.
struct Liveness {
    words: usize,
    live_in: Vec<u64>,
}

impl Liveness {
    fn new(ssa: &Ssa, vregs: &Vregs) -> Liveness {
        let words = vregs.count.div_ceil(64);
        let n = ssa.nodes.len();
        let mut liveness = Liveness { words, live_in: vec![0; n * words] };
        let mut live = vec![0; words];
        let mut changed = true;
        while changed {
            changed = false;
            for node in (0..n).rev() {
                liveness.live_out(ssa, node, &mut live);
                for inst in ssa.insts_of(node).rev() {
                    step(ssa, vregs, inst, &mut live);
                }
                let into = &mut liveness.live_in[node * words..(node + 1) * words];
                if into != &live[..] {
                    into.copy_from_slice(&live);
                    changed = true;
                }
            }
        }
        liveness
    }

    fn live_in(&self, node: NodeId) -> &[u64] {
        &self.live_in[node * self.words..(node + 1) * self.words]
    }

    /// The vregs live out of `node`, into `live`.
    fn live_out(&self, ssa: &Ssa, node: NodeId, live: &mut [u64]) {
        live.fill(0);
        for edge in ssa.succs(node) {
            live.iter_mut().zip(self.live_in(edge.to)).for_each(|(word, &bits)| *word |= bits);
        }
    }
}

fn has(bits: &[u64], at: usize) -> bool {
    bits[at / 64] & (1 << (at % 64)) != 0
}

/// Liveness back across `inst`: its definitions dead before it, its uses live.
fn step(ssa: &Ssa, vregs: &Vregs, inst: InstId, live: &mut [u64]) {
    for (_, value) in ssa.defs(inst) {
        if let Some(at) = vregs.get(value) {
            live[at / 64] &= !(1 << (at % 64));
        }
    }
    for &value in ssa.uses(inst) {
        if let Some(at) = vregs.get(value) {
            live[at / 64] |= 1 << (at % 64);
        }
    }
}

/// A `Move` of key `from`'s value to key `to`'s, at frame offset `offset`.
fn moved(from: usize, to: usize, offset: usize) -> Residual {
    Residual::ExecWindow(Rc::new(crate::generators::Move::new(&[from.wrapping_sub(offset), to.wrapping_sub(offset)])))
}

/// An inline guard testing key `key`'s value, at frame offset `offset`.
fn guarding(res: &Residual, key: usize, offset: usize) -> Residual {
    let idx = key.wrapping_sub(offset);
    match res {
        Residual::Guard { expected, .. } => Residual::Guard { idx, expected: *expected },
        Residual::NumericGuard { expected, .. } => Residual::NumericGuard { idx, expected: *expected },
        Residual::LuaGuard { ptr, .. } => Residual::LuaGuard { idx, ptr: *ptr },
        Residual::NativeGuard { ptr, .. } => Residual::NativeGuard { idx, ptr: *ptr },
        res => unreachable!("not an inline guard: {res}"),
    }
}

/// Why `ssa` can't be lowered, if it can't.
fn unlowerable(ssa: &Ssa, vregs: &Vregs, liveness: &Liveness) -> Option<&'static str> {
    let mut live = vec![0; liveness.words];
    for (node, n) in ssa.nodes.iter().enumerate() {
        match n.kind {
            NodeKind::Edge { .. } => return Some("a block on an edge"),
            NodeKind::Exit(_) if ssa.insts_of(node).any(|inst| !matches!(ssa.insts[inst].op, JitResidual::Store(_) | JitResidual::Exit { .. })) => {
                return Some("code on an edge leaving the region");
            }
            // Code entering from outside the region would need a stub of its own.
            NodeKind::Entry(_) if ssa.insts_of(node).any(|inst| !matches!(ssa.insts[inst].op, JitResidual::Incoming(_) | JitResidual::Phi(_) | JitResidual::Upsilon { .. } | JitResidual::Nop)) => {
                return Some("code in a virtual entry");
            }
            _ => {}
        }
        liveness.live_out(ssa, node, &mut live);
        for inst in ssa.insts_of(node).rev() {
            let op = &ssa.insts[inst].op;
            if matches!(op, JitResidual::Phi(_)) && ssa.defs(inst).any(|(_, value)| vregs.get(value).is_some()) {
                return Some("a vreg Phi");
            }
            if op.residual().is_some_and(|res| !keeps_window(res)) && live.iter().any(|&word| word != 0) {
                return Some("a vreg live past a flush");
            }
            step(ssa, vregs, inst, &mut live);
        }
    }
    None
}

impl<'src, 'intern> Specializer<'src, 'intern> {
    /// The region's blocks, `blocks` with their frames' offsets, as SSA lowers them, if it can.
    /// See Note [SSA lowering].
    pub(super) fn lower(&self, blocks: &[(BlockId, usize)], ssa: &Ssa) -> Result<Lowered, &'static str> {
        let vregs = Vregs::new(ssa);
        let liveness = Liveness::new(ssa, &vregs);
        if let Some(why) = unlowerable(ssa, &vregs, &liveness) {
            return Err(why);
        }
        let mut units: Vec<Unit> = blocks
            .iter()
            .map(|&(id, offset)| Unit { id, offset, residuals: Vec::new(), located: Vec::new(), kills: Vec::new(), exits: Vec::new(), passes: Vec::new(), live: None, live_before: Vec::new() })
            .collect();
        let index: HashMap<BlockId, usize, FxBuildHasher> = blocks.iter().enumerate().map(|(i, &(id, _))| (id, i)).collect();
        // Each block's segments in order, and each guard's failure edge.
        let mut segments: Vec<(usize, usize, NodeId)> = ssa
            .nodes
            .iter()
            .enumerate()
            .filter_map(|(node, n)| match n.kind {
                NodeKind::Ebb(ebb) => Some((index[&ebb.block], ebb.start, node)),
                _ => None,
            })
            .collect();
        segments.sort_unstable();
        let mut fails = vec![false; ssa.nodes.len()];
        for (node, _) in ssa.nodes.iter().enumerate() {
            if ssa.insts_of(node).next_back().is_some_and(|inst| ssa.insts[inst].op.is_guard()) {
                ssa.succs(node).iter().filter(|edge| edge.label == "fail").for_each(|edge| fails[edge.to] = true);
            }
        }
        // Each node's first residual, and the guards whose pass edges go to one.
        let mut first = vec![usize::MAX; ssa.nodes.len()];
        let mut passing: Vec<(usize, usize, NodeId)> = Vec::new();
        // The kills each residual pushed takes, and the vregs live out of the code before it.
        let mut pending = Keys::default();
        let mut before: Option<(usize, NodeId)> = None;
        let mut live = vec![0; liveness.words];
        let mut kills: Vec<Keys> = Vec::new();
        // Each instruction's live vregs before it.
        let mut befores: Vec<Keys> = Vec::new();
        let push = |unit: &mut Unit, pending: &mut Keys, res: Residual, located: Option<Location>| {
            unit.residuals.push(res);
            unit.located.push(located);
            unit.kills.push(std::mem::take(pending));
        };
        let key = |value: Value| vregs.key(ssa, value);
        // Each unit's frame offset where its code is, which a value's key is named from there:
        // an instruction a pass moved keeps the offset it had.
        let mut running: Vec<usize> = blocks.iter().map(|&(_, offset)| offset).collect();
        for (u, _, node) in segments {
            let unit = &mut units[u];
            first[node] = unit.residuals.len();
            // A block's first segment starts it: what is live into that is live into the block.
            if unit.live.is_none() {
                let mut live = Keys::default();
                (0..vregs.count).filter(|&at| has(liveness.live_in(node), at)).for_each(|at| live.insert(SLOT_KEYS + at));
                unit.live = Some(live);
            }
            // Where code starts that a vreg the code before it had isn't live into, it dies.
            if before.is_some_and(|(at, _)| at != u) {
                before = None;
                pending = Keys::default();
            }
            if let Some((_, prev)) = before.filter(|_| !fails[node]) {
                liveness.live_out(ssa, prev, &mut live);
                for at in 0..vregs.count {
                    if has(&live, at) && !has(liveness.live_in(node), at) {
                        pending.insert(SLOT_KEYS + at);
                    }
                }
            }
            // Each instruction's dying vregs, back from what is live out.
            liveness.live_out(ssa, node, &mut live);
            kills.clear();
            befores.clear();
            for inst in ssa.insts_of(node).rev() {
                let mut dying = Keys::default();
                for value in ssa.defs(inst).map(|(_, value)| value).chain(ssa.uses(inst).iter().copied()) {
                    if let Some(at) = vregs.get(value).filter(|&at| !has(&live, at)) {
                        dying.insert(SLOT_KEYS + at);
                    }
                }
                kills.push(dying);
                step(ssa, &vregs, inst, &mut live);
                let mut before = Keys::default();
                (0..vregs.count).filter(|&at| has(&live, at)).for_each(|at| before.insert(SLOT_KEYS + at));
                befores.push(before);
            }
            kills.reverse();
            befores.reverse();
            let start = unit.residuals.len();
            // Stores not yet made, which a thunk after them makes as it leaves, and their kills.
            let mut held: Vec<(usize, usize, usize)> = Vec::new();
            let mut held_kills = Keys::default();
            for ((inst, killed), before) in ssa.insts_of(node).zip(&kills).zip(&befores) {
                let pushed = unit.residuals.len();
                let offset = running[u];
                debug_assert!(
                    !matches!(ssa.insts[inst].op, JitResidual::Residual(_) | JitResidual::Bailing { .. }) || ssa.insts[inst].offset == offset,
                    "a residual's frame offset where its unit has another"
                );
                match &ssa.insts[inst].op {
                    JitResidual::Store(slot) => {
                        held.push((key(ssa.uses(inst)[0]), *slot, offset));
                        held_kills.union(killed);
                        continue;
                    }
                    JitResidual::Exit { at, .. } => {
                        unit.exits.push((unit.residuals.len(), None, held.drain(..).map(|(key, slot, _)| (key, slot)).collect()));
                        let res = self.blocks[at.0.0].instructions[at.1].clone();
                        running[u] = offset_past(&res, offset);
                        push(unit, &mut pending, res, Some(*at));
                        pending.union(&held_kills);
                        pending.union(killed);
                        held_kills = Keys::default();
                        unit.live_before.resize(unit.residuals.len(), before.clone());
                        continue;
                    }
                    _ => {}
                }
                for (from, slot, offset) in held.drain(..) {
                    push(unit, &mut pending, moved(from, slot, offset), None);
                }
                pending.union(&held_kills);
                held_kills = Keys::default();
                match &ssa.insts[inst].op {
                    JitResidual::Phi(_) | JitResidual::Incoming(_) | JitResidual::Upsilon { .. } | JitResidual::Nop => {}
                    JitResidual::Load(slot) => {
                        let (_, value) = ssa.defs(inst).next().expect("a load's vreg");
                        push(unit, &mut pending, moved(*slot, key(value), offset), None);
                    }
                    JitResidual::Bailing { res, at } => {
                        running[u] = offset_past(res, offset);
                        push(unit, &mut pending, res.clone(), Some(*at));
                    }
                    JitResidual::Residual(res) => {
                        // An operand it updates in place is its output's key, its input moved there.
                        let operands = |accesses: &[Access], unit: &mut Unit, pending: &mut Keys| -> Vec<usize> {
                            let (mut reads, mut writes) = (ssa.uses(inst).iter(), ssa.defs(inst));
                            accesses
                                .iter()
                                .map(|access| {
                                    let at = match access {
                                        Access::Read => key(*reads.next().expect("a use for each operand read")),
                                        Access::Write => key(writes.next().expect("a definition for each operand written").1),
                                        Access::Update => {
                                            let from = key(*reads.next().expect("a use for each operand read"));
                                            let to = key(writes.next().expect("a definition for each operand written").1);
                                            push(unit, pending, moved(from, to, offset), None);
                                            to
                                        }
                                    };
                                    at.wrapping_sub(offset)
                                })
                                .collect()
                        };
                        let res = match res {
                            Residual::ExecWindow(w) if w.memory() != crate::window::Memory::Frame => {
                                let keys = operands(w.accesses(), unit, &mut pending);
                                Residual::ExecWindow(w.with_operands(&keys))
                            }
                            Residual::Emit(e) => {
                                let keys = operands(e.accesses(), unit, &mut pending);
                                Residual::Emit(e.with_operands(&keys))
                            }
                            res if inline_guard(res) => guarding(res, key(ssa.uses(inst)[0]), offset),
                            res => res.clone(),
                        };
                        let at = unit.residuals.len();
                        // A jump leaving the region makes its edge's stores as it leaves.
                        for edge in ssa.succs(node) {
                            if let NodeKind::Exit(target) = ssa.nodes[edge.to].kind
                                && jump_targets(&res).contains(&target)
                            {
                                let stores = ssa
                                    .insts_of(edge.to)
                                    .filter_map(|store| match ssa.insts[store].op {
                                        JitResidual::Store(slot) => Some((key(ssa.uses(store)[0]), slot)),
                                        _ => None,
                                    })
                                    .collect();
                                unit.exits.push((at, Some(target), stores));
                            }
                        }
                        if ssa.insts[inst].op.is_guard() {
                            let pass = ssa.succs(node).iter().find(|edge| edge.label == "pass").expect("a guard's pass edge");
                            passing.push((u, at, pass.to));
                        }
                        running[u] = offset_past(&res, offset);
                        push(unit, &mut pending, res, None);
                    }
                    JitResidual::Store(_) | JitResidual::Exit { .. } => unreachable!(),
                }
                pending.union(killed);
                unit.live_before.resize(unit.residuals.len().max(pushed), before.clone());
            }
            for (from, slot, offset) in held.drain(..) {
                push(unit, &mut pending, moved(from, slot, offset), None);
            }
            unit.live_before.resize(unit.residuals.len(), Keys::default());
            pending.union(&held_kills);
            if fails[node] {
                if unit.residuals.len() - start != 1 {
                    return Err("code on a guard's failure edge besides its exit");
                }
                // What dies on the failure edge may live on past it.
                pending = Keys::default();
            } else {
                before = Some((u, node));
            }
        }
        for (u, at, pass) in passing {
            let unit = &mut units[u];
            unit.passes.resize(unit.residuals.len(), None);
            unit.passes[at] = Some(first[pass]);
        }
        let exposed = blocks.iter().map(|(id, _)| ssa.exposed.contains(id)).collect();
        Ok(Lowered { entered: vec![None; units.len()], compiled: vec![false; units.len()], queue: Vec::new(), units, index, exposed })
    }

    /// Lay out the code of `lowered`'s units its entry's reaches, the entry's entered with
    /// `window` at `depth` and `offset`, as `plans` placed their window ops. Only an exposed
    /// block's code is then the block's.
    pub(super) fn jit_lowered(
        &mut self,
        lowered: &mut Lowered,
        window: Cache,
        depth: usize,
        offset: usize,
        ops: &mut Assembler,
        pool: &mut Pool,
        owner: &mut Owner,
        plans: &Plans,
        compiled: &mut Vec<(BlockId, usize, usize)>,
    ) {
        lowered.entered[0] = Some((ops.new_dynamic_label(), window, depth, offset));
        let mut successor = Some(0);
        loop {
            let next = successor.filter(|&u| !lowered.compiled[u] && lowered.entered[u].is_some());
            let Some(u) = next.or_else(|| lowered.queue.iter().position(|&u| !lowered.compiled[u]).map(|at| lowered.queue.remove(at))) else { break };
            let (label, window, depth, offset) = lowered.entered[u].clone().expect("a unit jumped to");
            lowered.compiled[u] = true;
            let id = lowered.units[u].id;
            #[cfg(feature = "align_loops")]
            if self.jctx.region_headers.contains(&id) {
                jit_note!(self.jctx, ops, "loop header padding, to {LOOP_ALIGN} bytes");
                pad(ops, self.jctx.region_base, LOOP_ALIGN);
            }
            let start = ops.offset();
            if lowered.exposed[u] {
                let ptr = JitPtr(unsafe { (self.jctx.region_base as *const u8).add(start.0) });
                self.jctx.blocks.insert(id, JitBlock { ptr, window: window.clone(), depth, offset });
            }
            dynasm!(ops ; =>label);
            let labels = lowered.units[u].residuals.iter().map(|_| ops.new_dynamic_label()).collect();
            let mut site = SsaSite { lowered: &mut *lowered, plans, unit: u, labels, at: 0, window };
            let (_, next) = self.jit_code(&mut site, depth, offset, ops, pool, owner);
            successor = next.and_then(|id| lowered.index.get(&id).copied());
            compiled.push((id, start.0, ops.offset().0));
        }
    }
}

/// A region's blocks as SSA lowers them, and where jumps into them go.
pub(super) struct Lowered {
    pub units: Vec<Unit>,
    index: HashMap<BlockId, usize, FxBuildHasher>,
    /// Per unit, whether its block is exposed.
    exposed: Vec<bool>,
    /// Per unit once a jump to it is laid out, its label, the window it is entered with, and the
    /// depth and frame offset of its code.
    entered: Vec<Option<(DynamicLabel, Cache, usize, usize)>>,
    compiled: Vec<bool>,
    /// The units jumped to, to lay out.
    queue: Vec<usize>,
}

/// A unit's residuals as SSA lowering lays them out: jumps within its region to the region's own
/// code, out of it after their stores. See Note [SSA lowering].
struct SsaSite<'r> {
    lowered: &'r mut Lowered,
    plans: &'r Plans,
    unit: usize,
    labels: Vec<DynamicLabel>,
    /// The next residual's offset.
    at: usize,
    window: Cache,
}

impl Site for SsaSite<'_> {
    fn block(&self) -> BlockId {
        self.lowered.units[self.unit].id
    }

    fn entry(&self, _: &JitContext) -> Cache {
        self.window.clone()
    }

    fn next(&mut self, _ops: &mut Assembler) -> Option<Here> {
        let unit = &self.lowered.units[self.unit];
        let off = self.at;
        if off >= unit.residuals.len() {
            return None;
        }
        self.at += 1;
        let window = |r: &Residual| matches!(r, Residual::ExecWindow(_) | Residual::GuardDynamic(_) | Residual::Emit(_));
        let res = &unit.residuals[off];
        let located = unit.located[off];
        let Location(id, at) = located.unwrap_or(Location(unit.id, off));
        Some(Here {
            in_run: window(res) && off.checked_sub(1).is_some_and(|prev| window(&unit.residuals[prev])),
            label: self.labels[off],
            pass: self.labels.get(unit.passes.get(off).copied().flatten().unwrap_or(off + 2)).copied(),
            next: unit.residuals.get(off + 1).cloned(),
            last: off == unit.residuals.len() - 1,
            placed: self.plans.get(&unit.id).map(|plan| plan.placed[off]),
            dies: None,
            run: unit.residuals[off..].iter().take_while(|r| window(r)).count().max(1),
            res: res.clone(),
            id,
            off: at,
            kills: Some(unit.kills[off].clone()).filter(|kills| !kills.is_empty()),
            live: unit.live_before.get(off).cloned(),
            saves: self.plans.get(&unit.id).and_then(|plan| plan.saves.get(off).cloned()).unwrap_or_default(),
            // A jump out of the region makes its stores as it leaves, after where it starts.
            resumes: located.is_some() && jump_targets(res).is_empty(),
            leaves: unit.leaves(off, None).to_vec(),
        })
    }

    fn jump(&mut self, jctx: &mut JitContext, ops: &mut Assembler, alloc: &WindowAlloc, target: &BlockId, skip: bool, defer: bool, depth: usize, offset: usize) -> Option<Deferred> {
        let off = self.at - 1;
        let Some(&to) = self.lowered.index.get(target) else {
            let (first, rest) = leaving(alloc, self.lowered.units[self.unit].leaves(off, Some(*target)));
            return jump_to(self.plans, jctx, ops, &rest, target, skip, defer, depth, offset, first);
        };
        let lowered = &mut *self.lowered;
        let (label, window, ..) = lowered.entered[to]
            .get_or_insert_with(|| {
                let mut window = WindowAlloc::entering(match self.plans.get(target) {
                    Some(plan) => plan.entry_window(alloc.cache()),
                    None => alloc.cache().clone(),
                });
                // Entered from outside the region too, with no vreg.
                if lowered.exposed[to] {
                    window.forget(&Values);
                }
                (ops.new_dynamic_label(), window.cache().clone(), depth, offset)
            })
            .clone();
        if !lowered.compiled[to] && !lowered.queue.contains(&to) {
            lowered.queue.push(to);
        }
        // A value live into the target that the window doesn't have is lost on this edge.
        if let Some(plan) = self.plans.get(target) {
            let lost: Vec<usize> = plan.live.iter().filter(|&key| key >= SLOT_KEYS && !alloc.cache().has_value(key)).collect();
            assert!(lost.is_empty(), "SSA values {lost:?} live into block {} lost on the jump from block {}, with {}", target.0, self.lowered.units[self.unit].id.0, alloc.cache());
        }
        let transfer = alloc.transfer(&window);
        let (counted, count) = if defer { window_deferred!(jctx, transfer) } else { (window_count!(jctx, ops, transfer), None) };
        window_dump!(jctx, "      to block {} (in the region, entered with {}): {}{counted}", target.0, window, emits_line(&transfer));
        if defer {
            return Some((transfer, JumpTo::Label(label), count, window));
        }
        for emit in transfer {
            emit_window_move(ops, emit, offset);
        }
        if !skip {
            dynasm!(ops ; jmp =>label);
        }
        None
    }

    fn falls_into(&self, _: &JitContext, target: &BlockId) -> bool {
        self.lowered.index.get(target).is_some_and(|&to| !self.lowered.compiled[to])
    }
}
