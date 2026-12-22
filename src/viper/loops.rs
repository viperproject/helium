//! Natural-loop detection over a block CFG.
//!
//! A loop is *any* back edge — an edge `n → h` where `h` dominates `n`. Source
//! `while` is only a special case: Prusti emits goto CFGs with no `while` at
//! all, carrying invariants on the loop head's `label`, so back-edge detection
//! is the primary path rather than a fallback. This mirrors Silver's
//! `LoopDetector`, which likewise runs dominator-based detection over the goto
//! CFG and only then classifies edges.
//!
//! The analysis is generic over the node type so it can be unit-tested against
//! a bare `DiGraphMap` without building a whole method body.
//!
//! # What the caller gets
//!
//! - [`Loops::back_edges`] — the edges to cut. Removing them leaves a DAG.
//! - [`Loops::order`] — a topological order of that DAG, in which the VMIR
//!   lowering and the verifier take the blocks.
//! - [`Loops::loops`] — one [`Loop`] per head, with its natural-loop body.
//! - [`Loops::classify`] — per edge: which loops it leaves and which it enters,
//!   innermost-first and outermost-first respectively. An edge leaving two loops
//!   at once (a `break` out of a nested loop) must have each loop's frame
//!   restored in order, so the order is part of the contract, not incidental.

use crate::dhash::{HashMap, HashSet};
use std::hash::Hash;

use petgraph::algo::{dominators, toposort};
use petgraph::prelude::DiGraphMap;

/// A natural loop: a header plus every block that can reach one of the header's
/// back-edge tails without passing through the header.
#[derive(Debug, Clone)]
pub struct Loop<N> {
    /// The single entry point. Natural loops are single-entry by construction —
    /// a multi-entry cycle is irreducible and rejected by [`Loops::detect`].
    pub head: N,
    /// Tails of the back edges targeting `head`. A `continue` inside a
    /// conditional gives more than one; each becomes its own exhale leaf.
    pub back_edge_tails: Vec<N>,
    /// Every block in the loop, including `head`.
    pub body: HashSet<N>,
}

/// How an edge relates to the loop nesting structure.
///
/// An edge can both leave and enter loops (a `goto` from inside one loop into
/// another). Both are recorded; [`EdgeClass::is_exit`] follows Silver's
/// precedence, where leaving takes priority over entering.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct EdgeClass {
    /// Loop indices this edge leaves, **innermost first**. Frames must be
    /// unioned back in this order.
    pub exits: Vec<usize>,
    /// Loop indices this edge enters, **outermost first**.
    pub entries: Vec<usize>,
    /// This edge is a back edge to `loops[head_of].head`.
    pub back: Option<usize>,
}

impl EdgeClass {
    /// A normal intra-block edge: neither a back edge nor crossing any loop
    /// boundary.
    pub fn is_normal(&self) -> bool {
        self.exits.is_empty() && self.entries.is_empty() && self.back.is_none()
    }

    /// Leaving at least one loop. Silver gives this precedence over entering.
    pub fn is_exit(&self) -> bool {
        !self.exits.is_empty()
    }
}

/// The loop structure of a CFG.
#[derive(Debug, Clone)]
pub struct Loops<N> {
    /// One entry per loop header, ordered **outermost first** (by body size
    /// descending), so a prefix of the list is always a valid nesting order.
    pub loops: Vec<Loop<N>>,
    /// Every back edge, as `(tail, head)`.
    pub back_edges: HashSet<(N, N)>,
    /// Every node, each before its successors when the back edges are cut: a
    /// loop head precedes its body.
    pub order: Vec<N>,
    /// Index into `loops` for each header, for O(1) lookup.
    head_index: HashMap<N, usize>,
}

impl<N> Loops<N>
where
    N: Copy + Ord + Hash,
{
    /// Detect every natural loop of `graph`, all of whose nodes are reachable
    /// from `entry`. `None` if it is irreducible: a cycle is entered at more than
    /// one point.
    pub fn detect(graph: &DiGraphMap<N, ()>, entry: N) -> Option<Self> {
        let doms = dominators::simple_fast(graph, entry);

        // A back edge is `n → h` with `h` dominating `n`.
        let mut back_edges: HashSet<(N, N)> = HashSet::default();
        let mut tails_of: HashMap<N, Vec<N>> = HashMap::default();
        for (u, v, _) in graph.all_edges() {
            let mut ds = doms
                .dominators(u)
                .expect("every node is reachable from the entry");
            if ds.any(|d| d == v) {
                back_edges.insert((u, v));
                tails_of.entry(v).or_default().push(u);
            }
        }

        // A cycle without a back edge has no node that dominates the others: it
        // is entered at more than one point.
        let mut forward = graph.clone();
        for &(u, v) in &back_edges {
            forward.remove_edge(u, v);
        }
        let order = toposort(&forward, None).ok()?;

        let mut loops: Vec<Loop<N>> = tails_of
            .into_iter()
            .map(|(head, mut tails)| {
                tails.sort();
                let body = natural_loop_body(graph, head, &tails);
                Loop {
                    head,
                    back_edge_tails: tails,
                    body,
                }
            })
            .collect();

        // Outermost first: an enclosing loop's body strictly contains a nested
        // one's, so descending size is a valid nesting order. Tie-break on the
        // head to keep the result deterministic.
        loops.sort_by(|a, b| {
            b.body
                .len()
                .cmp(&a.body.len())
                .then_with(|| a.head.cmp(&b.head))
        });

        let head_index = loops.iter().enumerate().map(|(i, l)| (l.head, i)).collect();

        Some(Self {
            loops,
            back_edges,
            order,
            head_index,
        })
    }

    /// No loops at all — the common case, and the one where every downstream
    /// stage must behave exactly as it did before loops existed.
    pub fn is_empty(&self) -> bool {
        self.loops.is_empty()
    }

    /// The loop headed by `head`, if any.
    pub fn at_head(&self, head: N) -> Option<&Loop<N>> {
        self.head_index.get(&head).map(|&i| &self.loops[i])
    }

    /// Whether `(tail, head)` is a back edge, i.e. an edge to cut.
    pub fn is_back_edge(&self, tail: N, head: N) -> bool {
        self.back_edges.contains(&(tail, head))
    }

    /// Classify an edge against the loop nesting structure.
    ///
    /// `exits` is innermost-first and `entries` outermost-first, so a caller
    /// restoring frames on an out edge can simply iterate `exits` in order.
    pub fn classify(&self, from: N, to: N) -> EdgeClass {
        let mut exits: Vec<usize> = Vec::new();
        let mut entries: Vec<usize> = Vec::new();
        for (i, l) in self.loops.iter().enumerate() {
            let inside_from = l.body.contains(&from);
            let inside_to = l.body.contains(&to);
            // A back edge stays within its own loop, so it never counts as an
            // exit of that loop — `to` is the head, which is in the body.
            if inside_from && !inside_to {
                exits.push(i);
            }
            if !inside_from && inside_to {
                entries.push(i);
            }
        }
        // `loops` is outermost-first, so `entries` already is; reverse for
        // innermost-first exits.
        exits.reverse();
        EdgeClass {
            exits,
            entries,
            back: self
                .back_edges
                .contains(&(from, to))
                .then(|| self.head_index[&to]),
        }
    }
}

/// The natural loop of `head`: every node that reaches one of `tails` without
/// passing through `head`, plus `head` itself.
///
/// Standard backward worklist from the tails. `head` is seeded as visited so the
/// walk stops there, which is exactly what makes the result single-entry.
fn natural_loop_body<N>(graph: &DiGraphMap<N, ()>, head: N, tails: &[N]) -> HashSet<N>
where
    N: Copy + Ord + Hash,
{
    let mut body: HashSet<N> = HashSet::default();
    body.insert(head);
    let mut stack: Vec<N> = Vec::new();
    for &t in tails {
        if body.insert(t) {
            stack.push(t);
        }
    }
    while let Some(n) = stack.pop() {
        for p in graph.neighbors_directed(n, petgraph::Direction::Incoming) {
            if body.insert(p) {
                stack.push(p);
            }
        }
    }
    body
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Build a `DiGraphMap` from an edge list over `usize` nodes.
    fn g(edges: &[(usize, usize)]) -> DiGraphMap<usize, ()> {
        let mut graph = DiGraphMap::new();
        for &(a, b) in edges {
            graph.add_edge(a, b, ());
        }
        graph
    }

    fn body(l: &Loop<usize>) -> Vec<usize> {
        let mut v: Vec<usize> = l.body.iter().copied().collect();
        v.sort();
        v
    }

    #[test]
    fn straight_line_has_no_loops() {
        let ls = Loops::detect(&g(&[(0, 1), (1, 2)]), 0).unwrap();
        assert!(ls.is_empty());
        assert!(ls.back_edges.is_empty());
    }

    #[test]
    fn diamond_has_no_loops() {
        let ls = Loops::detect(&g(&[(0, 1), (0, 2), (1, 3), (2, 3)]), 0).unwrap();
        assert!(ls.is_empty());
    }

    /// `0 → 1 ⇄ 2`, exit `1 → 3`. The classic while loop.
    #[test]
    fn simple_loop() {
        let ls = Loops::detect(&g(&[(0, 1), (1, 2), (2, 1), (1, 3)]), 0).unwrap();
        assert_eq!(ls.loops.len(), 1);
        let l = &ls.loops[0];
        assert_eq!(l.head, 1);
        assert_eq!(l.back_edge_tails, vec![2]);
        assert_eq!(body(l), vec![1, 2]);
        assert!(ls.is_back_edge(2, 1));
        assert!(!ls.is_back_edge(1, 2));
    }

    /// A loop head comes before its body and before what follows the loop.
    #[test]
    fn order_is_topological_without_the_back_edges() {
        let ls = Loops::detect(&g(&[(0, 1), (1, 2), (2, 1), (1, 3), (3, 4), (4, 3)]), 0).unwrap();
        let at = |n| ls.order.iter().position(|&m| m == n).unwrap();
        assert_eq!(ls.order.len(), 5);
        assert!(at(0) < at(1) && at(1) < at(2) && at(1) < at(3) && at(3) < at(4));
    }

    #[test]
    fn self_loop() {
        let ls = Loops::detect(&g(&[(0, 1), (1, 1), (1, 2)]), 0).unwrap();
        assert_eq!(ls.loops.len(), 1);
        assert_eq!(ls.loops[0].head, 1);
        assert_eq!(body(&ls.loops[0]), vec![1]);
    }

    /// A `continue` inside a conditional: two back edges, one head, one loop.
    #[test]
    fn multiple_back_edges_to_one_head() {
        let ls = Loops::detect(&g(&[(0, 1), (1, 2), (2, 1), (2, 3), (3, 1), (1, 4)]), 0).unwrap();
        assert_eq!(ls.loops.len(), 1);
        assert_eq!(ls.loops[0].back_edge_tails, vec![2, 3]);
        assert_eq!(body(&ls.loops[0]), vec![1, 2, 3]);
    }

    /// Outer `1 ⇄ 4`, inner `2 ⇄ 3`. Must be ordered outermost-first.
    #[test]
    fn nested_loops_are_outermost_first() {
        let ls = Loops::detect(
            &g(&[(0, 1), (1, 2), (2, 3), (3, 2), (2, 4), (4, 1), (1, 5)]),
            0,
        )
        .unwrap();
        assert_eq!(ls.loops.len(), 2);
        assert_eq!(ls.loops[0].head, 1, "outer loop first");
        assert_eq!(ls.loops[1].head, 2, "inner loop second");
        assert_eq!(body(&ls.loops[0]), vec![1, 2, 3, 4]);
        assert_eq!(body(&ls.loops[1]), vec![2, 3]);
    }

    /// A `break` out of the inner loop only leaves the inner loop.
    #[test]
    fn break_out_of_inner_loop() {
        let ls = Loops::detect(
            &g(&[
                (0, 1),
                (1, 2),
                (2, 3),
                (3, 2),
                (3, 4),
                (2, 4),
                (4, 1),
                (1, 5),
            ]),
            0,
        )
        .unwrap();
        let c = ls.classify(3, 4);
        assert_eq!(c.exits.len(), 1);
        assert_eq!(ls.loops[c.exits[0]].head, 2);
        assert!(c.is_exit());
    }

    /// A `break` escaping BOTH loops must report them innermost-first, because
    /// frames are restored in that order.
    #[test]
    fn break_out_of_both_loops_is_innermost_first() {
        let ls = Loops::detect(
            &g(&[
                (0, 1),
                (1, 2),
                (2, 3),
                (3, 2),
                (3, 9),
                (2, 4),
                (4, 1),
                (1, 5),
            ]),
            0,
        )
        .unwrap();
        let c = ls.classify(3, 9);
        assert_eq!(c.exits.len(), 2, "leaves both loops");
        assert_eq!(ls.loops[c.exits[0]].head, 2, "inner first");
        assert_eq!(ls.loops[c.exits[1]].head, 1, "outer second");
    }

    #[test]
    fn entering_a_loop_is_classified() {
        let ls = Loops::detect(&g(&[(0, 1), (1, 2), (2, 1), (1, 3)]), 0).unwrap();
        let c = ls.classify(0, 1);
        assert_eq!(c.entries.len(), 1);
        assert!(c.exits.is_empty());
        assert!(c.back.is_none());
    }

    #[test]
    fn back_edge_is_not_an_exit_of_its_own_loop() {
        let ls = Loops::detect(&g(&[(0, 1), (1, 2), (2, 1), (1, 3)]), 0).unwrap();
        let c = ls.classify(2, 1);
        assert_eq!(c.back, Some(0));
        assert!(c.exits.is_empty(), "the head is inside the body");
    }

    #[test]
    fn normal_edge_is_normal() {
        let ls = Loops::detect(&g(&[(0, 1), (1, 2), (2, 1), (1, 3), (3, 4)]), 0).unwrap();
        assert!(ls.classify(3, 4).is_normal());
    }

    /// Two entries into the same cycle: `1 → 2 → 1` reachable at both 1 and 2.
    #[test]
    fn irreducible_is_rejected() {
        let r = Loops::detect(&g(&[(0, 1), (0, 2), (1, 2), (2, 1)]), 0);
        assert!(r.is_none());
    }

    /// The inner cycle `2 ⇄ 3` is entered at both of its nodes, although the
    /// loop around it has the single entry `1`.
    #[test]
    fn irreducible_inside_a_loop_is_rejected() {
        let r = Loops::detect(&g(&[(0, 1), (1, 2), (1, 3), (2, 3), (3, 2), (3, 1)]), 0);
        assert!(r.is_none());
    }
}
