//! Iterated register coalescing (George and Appel, "Iterated Register Coalescing", 1996), as Appel
//! gives it in "Modern Compiler Implementation", over a graph of nodes the caller builds: the first
//! `K` nodes are the registers, precolored, and the rest are to be colored.

use std::collections::HashSet;

use rustc_hash::FxBuildHasher;

/// Where a node is in the algorithm.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Node {
    Precolored,
    Initial,
    Simplify,
    Freeze,
    Spill,
    Spilled,
    Coalesced,
    Colored,
    Selected,
}

/// Where a move is in the algorithm.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Move {
    Worklist,
    Active,
    Coalesced,
    Constrained,
    Frozen,
}

/// An interference graph with moves, colored with `k` colors.
pub struct Graph {
    k: usize,
    adj_set: HashSet<(usize, usize), FxBuildHasher>,
    adj_list: Vec<Vec<usize>>,
    degree: Vec<usize>,
    move_list: Vec<Vec<usize>>,
    moves: Vec<(usize, usize)>,
    move_state: Vec<Move>,
    state: Vec<Node>,
    alias: Vec<usize>,
    color: Vec<Option<usize>>,
    select_stack: Vec<usize>,
    /// What spilling each node costs, for choosing one to spill: no other node is spilled before
    /// one whose cost is `None`.
    cost: Vec<Option<u64>>,
}

/// The coloring of a graph: each node's color, the nodes spilled, which have none, and the moves
/// coalesced, whose ends share a color.
pub struct Coloring {
    pub colors: Vec<Option<usize>>,
    pub spilled: Vec<usize>,
    pub coalesced: Vec<usize>,
}

impl Graph {
    /// A graph of `k` registers, nodes `0..k`, and `nodes - k` more, each costing `cost` to spill.
    pub fn new(k: usize, cost: Vec<Option<u64>>) -> Graph {
        let nodes = cost.len();
        assert!(nodes >= k, "the registers are nodes");
        let state = (0..nodes).map(|n| if n < k { Node::Precolored } else { Node::Initial }).collect();
        let color = (0..nodes).map(|n| (n < k).then_some(n)).collect();
        let degree = (0..nodes).map(|n| if n < k { usize::MAX / 2 } else { 0 }).collect();
        Graph {
            k,
            adj_set: HashSet::default(),
            adj_list: vec![Vec::new(); nodes],
            degree,
            move_list: vec![Vec::new(); nodes],
            moves: Vec::new(),
            move_state: Vec::new(),
            state,
            alias: (0..nodes).collect(),
            color,
            select_stack: Vec::new(),
            cost,
        }
    }

    pub fn add_edge(&mut self, u: usize, v: usize) {
        if u != v && !self.adj_set.contains(&(u, v)) {
            self.adj_set.insert((u, v));
            self.adj_set.insert((v, u));
            if self.state[u] != Node::Precolored {
                self.adj_list[u].push(v);
                self.degree[u] += 1;
            }
            if self.state[v] != Node::Precolored {
                self.adj_list[v].push(u);
                self.degree[v] += 1;
            }
        }
    }

    /// A move between `u` and `v`, which coalescing them removes. Moves added first are tried
    /// first.
    pub fn add_move(&mut self, u: usize, v: usize) {
        let m = self.moves.len();
        self.moves.push((u, v));
        self.move_state.push(Move::Worklist);
        self.move_list[u].push(m);
        if v != u {
            self.move_list[v].push(m);
        }
    }

    /// Whether `u` and `v` interfere.
    pub fn interferes(&self, u: usize, v: usize) -> bool {
        self.adj_set.contains(&(u, v))
    }

    pub fn color(mut self) -> Coloring {
        self.make_worklist();
        loop {
            if let Some(n) = self.first(Node::Simplify) {
                self.simplify(n);
            } else if let Some(m) = (0..self.moves.len()).find(|&m| self.move_state[m] == Move::Worklist) {
                self.coalesce(m);
            } else if let Some(n) = self.first(Node::Freeze) {
                self.freeze(n);
            } else if self.first(Node::Spill).is_some() {
                self.select_spill();
            } else {
                break;
            }
        }
        self.assign_colors();
        // A node coalesced into a spilled one is spilled too.
        let spilled = (0..self.state.len()).filter(|&n| self.state[n] != Node::Precolored && self.color[n].is_none()).collect();
        let coalesced = (0..self.moves.len()).filter(|&m| self.move_state[m] == Move::Coalesced).collect();
        Coloring { colors: self.color, spilled, coalesced }
    }

    fn first(&self, state: Node) -> Option<usize> {
        (0..self.state.len()).find(|&n| self.state[n] == state)
    }

    fn make_worklist(&mut self) {
        for n in 0..self.state.len() {
            if self.state[n] != Node::Initial {
                continue;
            }
            self.state[n] = if self.degree[n] >= self.k {
                Node::Spill
            } else if self.move_related(n) {
                Node::Freeze
            } else {
                Node::Simplify
            };
        }
    }

    fn adjacent(&self, n: usize) -> Vec<usize> {
        self.adj_list[n].iter().copied().filter(|&m| !matches!(self.state[m], Node::Selected | Node::Coalesced)).collect()
    }

    fn node_moves(&self, n: usize) -> Vec<usize> {
        self.move_list[n].iter().copied().filter(|&m| matches!(self.move_state[m], Move::Active | Move::Worklist)).collect()
    }

    fn move_related(&self, n: usize) -> bool {
        !self.node_moves(n).is_empty()
    }

    fn simplify(&mut self, n: usize) {
        self.state[n] = Node::Selected;
        self.select_stack.push(n);
        for m in self.adjacent(n) {
            self.decrement_degree(m);
        }
    }

    fn decrement_degree(&mut self, m: usize) {
        if self.state[m] == Node::Precolored {
            return;
        }
        let d = self.degree[m];
        self.degree[m] = d - 1;
        if d == self.k {
            let mut nodes = self.adjacent(m);
            nodes.push(m);
            self.enable_moves(&nodes);
            if self.state[m] == Node::Spill {
                self.state[m] = if self.move_related(m) { Node::Freeze } else { Node::Simplify };
            }
        }
    }

    fn enable_moves(&mut self, nodes: &[usize]) {
        for &n in nodes {
            for m in self.node_moves(n) {
                if self.move_state[m] == Move::Active {
                    self.move_state[m] = Move::Worklist;
                }
            }
        }
    }

    fn coalesce(&mut self, m: usize) {
        let (x, y) = self.moves[m];
        let (x, y) = (self.alias(x), self.alias(y));
        let (u, v) = if self.state[y] == Node::Precolored { (y, x) } else { (x, y) };
        if u == v {
            self.move_state[m] = Move::Coalesced;
            self.add_work_list(u);
        } else if self.state[v] == Node::Precolored || self.adj_set.contains(&(u, v)) {
            self.move_state[m] = Move::Constrained;
            self.add_work_list(u);
            self.add_work_list(v);
        } else if (self.state[u] == Node::Precolored && self.adjacent(v).iter().all(|&t| self.ok(t, u)))
            || (self.state[u] != Node::Precolored && self.conservative(&[self.adjacent(u), self.adjacent(v)].concat()))
        {
            self.move_state[m] = Move::Coalesced;
            self.combine(u, v);
            self.add_work_list(u);
        } else {
            self.move_state[m] = Move::Active;
        }
    }

    fn add_work_list(&mut self, u: usize) {
        if self.state[u] != Node::Precolored && !self.move_related(u) && self.degree[u] < self.k && self.state[u] == Node::Freeze {
            self.state[u] = Node::Simplify;
        }
    }

    fn ok(&self, t: usize, r: usize) -> bool {
        self.degree[t] < self.k || self.state[t] == Node::Precolored || self.adj_set.contains(&(t, r))
    }

    fn conservative(&self, nodes: &[usize]) -> bool {
        let mut seen: Vec<usize> = nodes.to_vec();
        seen.sort_unstable();
        seen.dedup();
        seen.iter().filter(|&&n| self.degree[n] >= self.k).count() < self.k
    }

    fn alias(&self, n: usize) -> usize {
        if self.state[n] == Node::Coalesced { self.alias(self.alias[n]) } else { n }
    }

    fn combine(&mut self, u: usize, v: usize) {
        self.state[v] = Node::Coalesced;
        self.alias[v] = u;
        let moves = self.move_list[v].clone();
        self.move_list[u].extend(moves);
        self.enable_moves(&[v]);
        for t in self.adjacent(v) {
            self.add_edge(t, u);
            self.decrement_degree(t);
        }
        if self.degree[u] >= self.k && self.state[u] == Node::Freeze {
            self.state[u] = Node::Spill;
        }
    }

    fn freeze(&mut self, u: usize) {
        self.state[u] = Node::Simplify;
        self.freeze_moves(u);
    }

    fn freeze_moves(&mut self, u: usize) {
        for m in self.node_moves(u) {
            let (x, y) = self.moves[m];
            let v = if self.alias(y) == self.alias(u) { self.alias(x) } else { self.alias(y) };
            self.move_state[m] = Move::Frozen;
            if self.state[v] == Node::Freeze && !self.move_related(v) && self.degree[v] < self.k {
                self.state[v] = Node::Simplify;
            }
        }
    }

    /// Spill the node it costs least to spill for each node it interferes with, of those that may
    /// be.
    fn select_spill(&mut self) {
        let candidates = (0..self.state.len()).filter(|&n| self.state[n] == Node::Spill);
        let m = candidates
            .min_by_key(|&n| match self.cost[n] {
                Some(cost) => (0, cost / self.degree[n].max(1) as u64),
                None => (1, 0),
            })
            .expect("a node to spill");
        self.state[m] = Node::Simplify;
        self.freeze_moves(m);
    }

    fn assign_colors(&mut self) {
        while let Some(n) = self.select_stack.pop() {
            let mut ok: Vec<bool> = vec![true; self.k];
            for &w in &self.adj_list[n] {
                let w = self.alias(w);
                if matches!(self.state[w], Node::Colored | Node::Precolored) && let Some(c) = self.color[w] {
                    ok[c] = false;
                }
            }
            match (0..self.k).find(|&c| ok[c]) {
                Some(c) => {
                    self.state[n] = Node::Colored;
                    self.color[n] = Some(c);
                }
                None => self.state[n] = Node::Spilled,
            }
        }
        for n in 0..self.state.len() {
            if self.state[n] == Node::Coalesced {
                self.color[n] = self.color[self.alias(n)];
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::trace::tests::Rng;

    /// Random graphs over 3 registers, with random interference and moves, some between nodes
    /// and registers: no two interfering nodes share a color, each register keeps its own, and
    /// the two ends of a coalesced move share one.
    #[test]
    fn random_graphs_color() {
        let mut rng = Rng(0x9e3779b97f4a7c15);
        for _ in 0..3000 {
            let k = 3;
            let nodes = k + 1 + rng.below(12);
            let cost: Vec<Option<u64>> = (0..nodes).map(|_| Some(rng.below(100) as u64)).collect();
            let mut graph = Graph::new(k, cost);
            let mut edges = Vec::new();
            for _ in 0..rng.below(nodes * 2) {
                let (u, v) = (rng.below(nodes), rng.below(nodes));
                if u >= k || v >= k {
                    graph.add_edge(u, v);
                    edges.push((u, v));
                }
            }
            let mut moves = Vec::new();
            for _ in 0..rng.below(nodes) {
                let (u, v) = (rng.below(nodes), k + rng.below(nodes - k));
                graph.add_move(u, v);
                moves.push((u, v));
            }
            let coloring = graph.color();
            for r in 0..k {
                assert_eq!(coloring.colors[r], Some(r), "a register keeps its color");
            }
            for &(u, v) in &edges {
                if u != v && let (Some(a), Some(b)) = (coloring.colors[u], coloring.colors[v]) {
                    assert_ne!(a, b, "{u} and {v} interfere");
                }
            }
            for n in k..nodes {
                assert_eq!(coloring.colors[n].is_none(), coloring.spilled.contains(&n), "node {n} is colored or spilled");
            }
            for &m in &coloring.coalesced {
                let (u, v) = moves[m];
                assert_eq!(coloring.colors[u], coloring.colors[v], "the ends of coalesced move {m}");
            }
        }
    }
}
