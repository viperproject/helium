//! The `relation-closure` rule: the consequences of the recognized relation
//! axioms, derived from a reachability graph instead of by instantiating the
//! axioms.
//!
//! Each saturation iteration the searcher reads, per relation `R`, the `R`-
//! (and generating `E`-) atoms the graph holds, builds the graph of the ones
//! known `true`, closes it (transitivity, symmetry, reflexivity, top), and
//! decides the atoms that are present — it never creates an atom, so only what
//! a goal or another rule looks at gets an answer:
//!
//! | derivation | from the shapes |
//! |---|---|
//! | `R(a,b)` true | `b` reachable from `a` |
//! | `R(a,b)` false | assuming it true contradicts: a known `¬R(u,v)` with `u →* a`, `b →* v`; an antisymmetric cycle through distinct nodes; a propagated exclusion (`R(x,m) ∧ N(m,c) ∧ R(x,c)`) |
//! | `E(a,b)` false | `R(a,b)` would be false, or `E(c,b) ∧ a ≠ c ∧ ¬N(a,c)` |
//! | `N(m,c)` true | distinct `E`-siblings (`Exclusive`) |
//! | `N(m,c)` false | some `x` reaches both `m` and `c` (`Propagates`) |
//! | `x = y` | antisymmetric cycle `x →* y →* x`; `E`-siblings with `¬N` |
//!
//! Every row is a consequence of the recognized axioms (each "false" row is
//! the contrapositive of an instance chain), so the rule is sound; it is the
//! decision for these shapes that e-matching approximates by instances. The
//! searcher only reads; the applier performs the unions.

use std::sync::Arc;

use egg::{Applier, EGraph, Id, PatternAst, Rewrite, SearchMatches, Searcher, Subst, Symbol, Var};

use std::collections::BTreeMap;

use crate::dhash::{HashMap, HashSet};
use crate::verify::analysis::ConstFold;
use crate::verify::func_registry::func_id_for_member;
use crate::verify::lang::{Discriminant, FuncId, Symbolic};
use crate::vmir::{BinOp, Literal};

use super::Shape;

type Graph = EGraph<Symbolic, ConstFold>;
type Rule = Rewrite<Symbolic, ConstFold>;

/// What the recognized axioms say about one relation, by e-graph function id.
///
/// Each field records one [`Shape`](super::Shape) recognized for `rel`; a
/// `false` flag or empty list means no such axiom was recognized, so the rule
/// does not assume that property. The edges of the reachability graph are the
/// `R(a, b)` and generator atoms known true; the fields decide how that graph
/// is closed and what may be derived from it.
#[derive(Debug, Clone)]
struct RelTheory {
    /// The relation `R` itself: a binary `Bool` function over one type.
    rel: FuncId,
    /// `R(a,b) ∧ R(b,c) ⟹ R(a,c)`. Reachability is the transitive closure of
    /// the edges (Warshall), not just the edges themselves. Without it only
    /// direct edges count, and negative facts do not travel along paths.
    transitive: bool,
    /// `R(a,a)`: every node reaches itself.
    reflexive: bool,
    /// `R(a,b) ⟹ R(b,a)`: every edge is added in both directions, and a
    /// negative fact rules out both orientations.
    symmetric: bool,
    /// `R(a,b) ∧ a ≠ b ⟹ ¬R(b,a)`: a cycle through two provably distinct
    /// nodes is a contradiction. So an `R` atom that would close such a cycle
    /// is false, and the nodes of a cycle already in the graph are merged as
    /// equal.
    antisymmetric: bool,
    /// Nullary functions `top` with `R(a, top())`: every node has an edge to
    /// `top()` (Nagini's `object`). Only a `top()` already in the e-graph is
    /// used.
    tops: Vec<FuncId>,
    /// Relations `E` with `E(a,b) ⟹ R(a,b)`: an `E` atom known true is an
    /// edge of `R` (Nagini's `extends_` generating `issubtype`). `E` itself
    /// is not closed: only `R` is transitive.
    generators: Vec<FuncId>,
    /// Relations `N` with `R(a,b) ∧ N(b,c) ⟹ ¬R(a,c)`: a known `N(b,c)`
    /// makes `R(a,c)` false for every `a` that reaches `b` (Nagini's
    /// `isnotsubtype` propagating down `issubtype`).
    excluded_by: Vec<FuncId>,
}

/// The recognized axioms of a program, as the rule uses them.
#[derive(Debug, Clone, Default)]
pub(crate) struct Theory {
    rels: Vec<RelTheory>,
    /// `(E, N)`: distinct `E`-siblings are `N`-related both ways.
    exclusions: Vec<(FuncId, FuncId)>,
}

impl Theory {
    /// The theory of the given recognized shapes.
    pub(crate) fn from_shapes(shapes: impl IntoIterator<Item = Shape>) -> Self {
        let f = func_id_for_member;
        let mut rels: Vec<RelTheory> = Vec::new();
        let mut entry = |rel: FuncId| -> usize {
            if let Some(i) = rels.iter().position(|r| r.rel == rel) {
                return i;
            }
            rels.push(RelTheory {
                rel,
                transitive: false,
                reflexive: false,
                symmetric: false,
                antisymmetric: false,
                tops: Vec::new(),
                generators: Vec::new(),
                excluded_by: Vec::new(),
            });
            rels.len() - 1
        };
        let mut exclusions = Vec::new();
        let mut idx = Vec::new();
        for shape in shapes {
            match shape {
                Shape::Transitive { rel } => idx.push((entry(f(rel)), shape)),
                Shape::Reflexive { rel }
                | Shape::Symmetric { rel }
                | Shape::Antisymmetric { rel }
                | Shape::Top { rel, .. }
                | Shape::Generates { rel, .. }
                | Shape::Propagates { rel, .. } => idx.push((entry(f(rel)), shape)),
                Shape::Exclusive { base, neg } => exclusions.push((f(base), f(neg))),
            }
        }
        for (i, shape) in idx {
            let r = &mut rels[i];
            match shape {
                Shape::Transitive { .. } => r.transitive = true,
                Shape::Reflexive { .. } => r.reflexive = true,
                Shape::Symmetric { .. } => r.symmetric = true,
                Shape::Antisymmetric { .. } => r.antisymmetric = true,
                Shape::Top { top, .. } => r.tops.push(f(top)),
                Shape::Generates { base, .. } => r.generators.push(f(base)),
                Shape::Propagates { neg, .. } => r.excluded_by.push(f(neg)),
                Shape::Exclusive { .. } => unreachable!(),
            }
        }
        Theory { rels, exclusions }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.rels.is_empty() && self.exclusions.is_empty()
    }
}

/// The `relation-closure` rule for `theory`.
pub(crate) fn relation_closure_rule(theory: Theory) -> Rule {
    crate::verify::rewrite::timed(
        Rewrite::new(
            "relation-closure",
            ClosureSearcher {
                theory: Arc::new(theory),
            },
            UnionApplier,
        )
        .expect("relation-closure rule"),
    )
}

// ---------------------------------------------------------------------------
// Derivations
// ---------------------------------------------------------------------------

/// A binary atom present in the graph: its class, canonical arguments and
/// known value.
#[derive(Clone, Copy)]
struct Atom {
    class: Id,
    a: Id,
    b: Id,
    value: Option<bool>,
}

fn known_bool(g: &Graph, c: Id) -> Option<bool> {
    match g[c].data.known() {
        Some(Literal::Bool(b)) => Some(*b),
        _ => None,
    }
}

/// Every application `f(a, b)` in the graph, once per canonical `(a, b)`.
fn atoms(g: &Graph, f: FuncId) -> Vec<Atom> {
    let Some(classes) = g.classes_for_op(&Discriminant::FuncApp(f)) else {
        return Vec::new();
    };
    let mut seen = HashSet::default();
    let mut out = Vec::new();
    for class in classes {
        let class = g.find(class);
        for node in &g[class].nodes {
            if let Symbolic::FuncApp(h, _, args) = node
                && *h == f
                && let [a, b] = **args
            {
                let (a, b) = (g.find(a), g.find(b));
                if seen.insert((a, b)) {
                    out.push(Atom {
                        class,
                        a,
                        b,
                        value: known_bool(g, class),
                    });
                }
            }
        }
    }
    out
}

/// Whether `a` and `b` are provably different values.
fn distinct(g: &Graph, a: Id, b: Id) -> bool {
    let (a, b) = (g.find(a), g.find(b));
    if a == b {
        return false;
    }
    if let (Some(fa), Some(fb)) = (g[a].data.fingerprint(), g[b].data.fingerprint())
        && fa.differs_from(&fb)
    {
        return true;
    }
    [[a, b], [b, a]].into_iter().any(|pair| {
        g.lookup(Symbolic::Binary(BinOp::Eq, pair))
            .is_some_and(|c| known_bool(g, c) == Some(false))
    })
}

/// A square bit matrix over node indices.
#[derive(Clone)]
struct Bits {
    n: usize,
    words: usize,
    rows: Vec<u64>,
}

impl Bits {
    fn new(n: usize) -> Self {
        let words = n.div_ceil(64).max(1);
        Bits {
            n,
            words,
            rows: vec![0; n * words],
        }
    }
    fn row(&self, i: usize) -> &[u64] {
        &self.rows[i * self.words..(i + 1) * self.words]
    }
    fn get(&self, i: usize, j: usize) -> bool {
        self.rows[i * self.words + j / 64] >> (j % 64) & 1 == 1
    }
    fn set(&mut self, i: usize, j: usize) {
        self.rows[i * self.words + j / 64] |= 1 << (j % 64);
    }
    /// Transitive closure (Warshall), row-wise.
    fn close(&mut self) {
        for k in 0..self.n {
            let rk: Vec<u64> = self.row(k).to_vec();
            for i in 0..self.n {
                if self.get(i, k) {
                    let w = self.words;
                    for (dst, src) in self.rows[i * w..(i + 1) * w].iter_mut().zip(&rk) {
                        *dst |= *src;
                    }
                }
            }
        }
    }
}

fn row_set(row: &[u64]) -> impl Iterator<Item = usize> + '_ {
    row.iter().enumerate().flat_map(|(w, &bits)| {
        (0..64)
            .filter(move |b| bits >> b & 1 == 1)
            .map(move |b| w * 64 + b)
    })
}

fn intersects(a: &[u64], b: &[u64]) -> bool {
    a.iter().zip(b).any(|(x, y)| x & y != 0)
}

/// Node indexing shared by one relation's derivations.
#[derive(Default)]
struct Nodes {
    ids: Vec<Id>,
    index: HashMap<Id, usize>,
}

impl Nodes {
    fn add(&mut self, id: Id) -> usize {
        *self.index.entry(id).or_insert_with(|| {
            self.ids.push(id);
            self.ids.len() - 1
        })
    }
}

/// What one iteration derives, as unions.
#[derive(Default)]
struct Out {
    to_true: Vec<Id>,
    to_false: Vec<Id>,
    merge: Vec<(Id, Id)>,
    /// `(u, g)`: assert the clause `u ⟹ g` (two atoms still unknown).
    implies: Vec<(Id, Id)>,
}

/// `N`-related pairs known or derived true (`Exclusive`), as a bit matrix over
/// `nodes` (adding the nodes they mention).
fn n_true(
    g: &Graph,
    theory: &Theory,
    n: FuncId,
    nodes: &mut Nodes,
    atom_cache: &mut HashMap<FuncId, Vec<Atom>>,
) -> Vec<(usize, usize)> {
    let mut pairs = Vec::new();
    for at in cached(g, n, atom_cache) {
        if at.value == Some(true) {
            pairs.push((nodes.add(at.a), nodes.add(at.b)));
        }
    }
    for &(e, n2) in &theory.exclusions {
        if n2 != n {
            continue;
        }
        let es: Vec<Atom> = cached(g, e, atom_cache)
            .into_iter()
            .filter(|a| a.value == Some(true))
            .collect();
        for (i, x) in es.iter().enumerate() {
            for y in &es[i + 1..] {
                if x.b == y.b && distinct(g, x.a, y.a) {
                    let (xa, ya) = (nodes.add(x.a), nodes.add(y.a));
                    pairs.push((xa, ya));
                    pairs.push((ya, xa));
                }
            }
        }
    }
    pairs
}

fn cached(g: &Graph, f: FuncId, cache: &mut HashMap<FuncId, Vec<Atom>>) -> Vec<Atom> {
    cache.entry(f).or_insert_with(|| atoms(g, f)).clone()
}

/// The class of `true`, if the graph has one yet.
fn true_id(g: &Graph) -> Option<Id> {
    g.lookup(Symbolic::Lit(Literal::Bool(true)))
}

fn derive(g: &Graph, theory: &Theory) -> Out {
    derive_inner(g, theory).unwrap_or_default()
}

fn derive_inner(g: &Graph, theory: &Theory) -> Option<Out> {
    let mut out = Out::default();
    let mut cache: HashMap<FuncId, Vec<Atom>> = HashMap::default();

    // `N` atoms decided false by some relation's reachability, collected
    // across relations before the exclusion pass reads them.
    let mut n_false: HashSet<(FuncId, Id, Id)> = HashSet::default();

    for r in &theory.rels {
        let r_atoms = cached(g, r.rel, &mut cache);
        let gen_atoms: Vec<(FuncId, Atom)> = r
            .generators
            .iter()
            .flat_map(|&e| cached(g, e, &mut cache).into_iter().map(move |a| (e, a)))
            .collect();
        if r_atoms.is_empty() && gen_atoms.is_empty() {
            continue;
        }
        let mut nodes = Nodes::default();
        let mut edges: Vec<(usize, usize)> = Vec::new();
        let mut falses: Vec<(usize, usize)> = Vec::new();
        for at in &r_atoms {
            let (a, b) = (nodes.add(at.a), nodes.add(at.b));
            match at.value {
                Some(true) => edges.push((a, b)),
                Some(false) => falses.push((a, b)),
                None => {}
            }
        }
        for (_, at) in &gen_atoms {
            let (a, b) = (nodes.add(at.a), nodes.add(at.b));
            if at.value == Some(true) {
                edges.push((a, b));
            }
        }
        let tops: Vec<usize> = r
            .tops
            .iter()
            .filter_map(|&t| g.lookup(Symbolic::FuncApp(t, Box::new([]), Box::new([]))))
            .map(|c| nodes.add(g.find(c)))
            .collect();
        // `N` pairs of each excluding relation, over the same nodes.
        let ns: Vec<(FuncId, Vec<(usize, usize)>)> = r
            .excluded_by
            .iter()
            .map(|&n| (n, n_true(g, theory, n, &mut nodes, &mut cache)))
            .collect();
        for &n in &r.excluded_by {
            for at in cached(g, n, &mut cache) {
                nodes.add(at.a);
                nodes.add(at.b);
            }
        }

        let size = nodes.ids.len();
        let mut reach = Bits::new(size);
        for &(a, b) in &edges {
            reach.set(a, b);
            if r.symmetric {
                reach.set(b, a);
            }
        }
        for &t in &tops {
            for x in 0..size {
                reach.set(x, t);
            }
        }
        if r.transitive {
            reach.close();
        }
        if r.reflexive {
            for x in 0..size {
                reach.set(x, x);
            }
        }
        // Who reaches whom, transposed: `pred.row(m)` = the `x` with `x → m`.
        let mut pred = Bits::new(size);
        for x in 0..size {
            for y in row_set(reach.row(x)).filter(|&y| y < size) {
                pred.set(y, x);
            }
        }
        let mut n_mat: Vec<Bits> = Vec::new();
        for (_, pairs) in &ns {
            let mut m = Bits::new(size);
            for &(x, y) in pairs {
                m.set(x, y);
            }
            n_mat.push(m);
        }

        // Would `R(a, b)` true contradict what is known?
        let contradicts =
            |a: usize, b: usize| -> bool {
                // Sources whose reach grows: `a` and (transitively) its predecessors.
                let mut sources = vec![a];
                if r.transitive {
                    sources.extend(row_set(pred.row(a)).filter(|&x| x < size && x != a));
                }
                // What the new edge adds to their reach.
                let mut added = vec![0u64; reach.words];
                added[b / 64] |= 1 << (b % 64);
                if r.transitive {
                    for (dst, src) in added.iter_mut().zip(reach.row(b)) {
                        *dst |= *src;
                    }
                }
                let in_added = |v: usize| added[v / 64] >> (v % 64) & 1 == 1;
                // A known `¬R(u, v)` the new edge makes reachable.
                if falses
                    .iter()
                    .any(|&(u, v)| sources.contains(&u) && in_added(v))
                {
                    return true;
                }
                // An antisymmetric cycle through distinct nodes.
                if r.antisymmetric && a != b {
                    let back = reach.get(b, a);
                    if back {
                        let mut cycle = vec![a, b];
                        if r.transitive {
                            cycle.extend((0..size).filter(|&y| {
                                reach.get(b, y) && reach.get(y, a) && y != a && y != b
                            }));
                        }
                        for (i, &x) in cycle.iter().enumerate() {
                            for &y in &cycle[i + 1..] {
                                if distinct(g, nodes.ids[x], nodes.ids[y]) {
                                    return true;
                                }
                            }
                        }
                    }
                }
                // A propagated exclusion: `R(x, m) ∧ N(m, c) ∧ R(x, c)`.
                for m in &n_mat {
                    for &x in &sources {
                        let new: Vec<u64> = reach
                            .row(x)
                            .iter()
                            .zip(&added)
                            .map(|(p, q)| p | q)
                            .collect();
                        if row_set(&new)
                            .filter(|&v| v < size)
                            .any(|v| intersects(m.row(v), &new))
                        {
                            return true;
                        }
                    }
                }
                false
            };

        for at in &r_atoms {
            let (a, b) = (nodes.index[&at.a], nodes.index[&at.b]);
            if at.value != Some(true) && reach.get(a, b) {
                out.to_true.push(at.class);
            } else if at.value.is_none()
                && (contradicts(a, b) || (r.symmetric && contradicts(b, a)))
            {
                out.to_false.push(at.class);
            }
        }
        for (_, at) in &gen_atoms {
            if at.value.is_none() {
                let (a, b) = (nodes.index[&at.a], nodes.index[&at.b]);
                if contradicts(a, b) || (r.symmetric && contradicts(b, a)) {
                    out.to_false.push(at.class);
                }
            }
        }
        // One-literal case split: relation facts asserted under a single guard
        // (`c ⟹ U`, `¬c ⟹ U`, as an `ite` in the `true` class, which is how a
        // branch's `assume` reaches a join). A goal reachable both with the
        // `c`-edges and with the `¬c`-edges holds (`c ∨ ¬c`).
        if r.transitive
            && let Some(t) = true_id(g)
        {
            let atom_of: HashMap<Id, (usize, usize)> = r_atoms
                .iter()
                .chain(gen_atoms.iter().map(|(_, a)| a))
                .filter(|a| a.value.is_none())
                .map(|a| (a.class, (nodes.index[&a.a], nodes.index[&a.b])))
                .collect();
            // guard class -> (edges under c, edges under ¬c)
            let mut guarded: BTreeMap<Id, (Vec<(usize, usize)>, Vec<(usize, usize)>)> =
                BTreeMap::new();
            for node in &g[t].nodes {
                let Symbolic::Ite([c, x, y]) = node else {
                    continue;
                };
                let (c, x, y) = (g.find(*c), g.find(*x), g.find(*y));
                if known_bool(g, c).is_some() {
                    continue;
                }
                if known_bool(g, y) == Some(true)
                    && let Some(&e) = atom_of.get(&x)
                {
                    guarded.entry(c).or_default().0.push(e);
                } else if known_bool(g, x) == Some(true)
                    && let Some(&e) = atom_of.get(&y)
                {
                    guarded.entry(c).or_default().1.push(e);
                }
            }
            let reaches = |extra: &[(usize, usize)], from: usize, to: usize| -> bool {
                // BFS over the closed base reach plus the extra edges.
                let mut seen = vec![false; size];
                let mut stack = vec![from];
                seen[from] = true;
                while let Some(v) = stack.pop() {
                    if reach.get(v, to) {
                        return true;
                    }
                    let mut next: Vec<usize> =
                        row_set(reach.row(v)).filter(|&w| w < size).collect();
                    for &(p, q) in extra {
                        if p == v {
                            next.push(q);
                        }
                        if r.symmetric && q == v {
                            next.push(p);
                        }
                    }
                    for w in next {
                        if w == to {
                            return true;
                        }
                        if !seen[w] {
                            seen[w] = true;
                            stack.push(w);
                        }
                    }
                }
                false
            };
            for (pos, neg) in guarded.values() {
                if pos.is_empty() || neg.is_empty() {
                    continue;
                }
                for at in &r_atoms {
                    if at.value.is_some() {
                        continue;
                    }
                    let (a, b) = (nodes.index[&at.a], nodes.index[&at.b]);
                    if !reach.get(a, b) && reaches(pos, a, b) && reaches(neg, a, b) {
                        out.to_true.push(at.class);
                    }
                }
            }
        }
        // Conditional reachability: an unknown `U = R(a,b)` with `x →* a` and
        // `b →* y` known makes an unknown `G = R(x,y)` follow from it. Asserted
        // as the clause `U ⟹ G` (the transitivity instances with their known
        // links collapsed), so a premise that only holds under a path
        // condition still reaches the goal — case splits read this structure.
        if r.transitive {
            let unknown: Vec<(usize, usize, Id)> = r_atoms
                .iter()
                .filter(|at| at.value.is_none())
                .map(|at| (nodes.index[&at.a], nodes.index[&at.b], at.class))
                .collect();
            let mut by_source: HashMap<usize, Vec<(usize, Id)>> = HashMap::default();
            for &(x, y, c) in &unknown {
                by_source.entry(x).or_default().push((y, c));
            }
            for &(a, b, u) in &unknown {
                let sources = std::iter::once(a).chain(row_set(pred.row(a)).filter(|&x| x < size));
                for x in sources {
                    for &(y, gcl) in by_source.get(&x).into_iter().flatten() {
                        if gcl != u && (y == b || reach.get(b, y)) {
                            let known = g
                                .lookup(Symbolic::Ite([u, gcl, true_id(g)?]))
                                .is_some_and(|c| known_bool(g, c) == Some(true));
                            if !known {
                                out.implies.push((u, gcl));
                            }
                        }
                    }
                }
            }
        }
        // `N(m, c)` false when some `x` reaches both (`Propagates`).
        for &n in &r.excluded_by {
            for at in cached(g, n, &mut cache) {
                let (m, c) = (nodes.index[&at.a], nodes.index[&at.b]);
                if intersects(pred.row(m), pred.row(c)) {
                    n_false.insert((n, at.a, at.b));
                    if at.value != Some(false) {
                        out.to_false.push(at.class);
                    }
                }
            }
        }
        // Antisymmetric cycles collapse: `R(x,y) ∧ R(y,x) ⟹ x = y`.
        if r.antisymmetric {
            for x in 0..size {
                for y in (x + 1)..size {
                    if reach.get(x, y) && reach.get(y, x) {
                        out.merge.push((nodes.ids[x], nodes.ids[y]));
                    }
                }
            }
        }
    }

    // `Exclusive`: `N` true for distinct `E`-siblings; `E(a,p)` false, or
    // `a = c`, when a sibling `c` is known not `N`-related to `a`.
    for &(e, n) in &theory.exclusions {
        let es = cached(g, e, &mut cache);
        let n_atoms = cached(g, n, &mut cache);
        let n_value = |x: Id, y: Id| -> Option<bool> {
            if n_false.contains(&(n, x, y)) {
                return Some(false);
            }
            n_atoms
                .iter()
                .find(|at| at.a == x && at.b == y)
                .and_then(|at| at.value)
        };
        let n_is_false =
            |x: Id, y: Id| n_value(x, y) == Some(false) || n_value(y, x) == Some(false);
        let trues: Vec<&Atom> = es.iter().filter(|a| a.value == Some(true)).collect();
        for at in &n_atoms {
            if at.value != Some(true)
                && trues
                    .iter()
                    .any(|x| x.a == at.a && trues.iter().any(|y| y.a == at.b && y.b == x.b))
                && distinct(g, at.a, at.b)
            {
                out.to_true.push(at.class);
            }
        }
        for at in &es {
            if at.value.is_none()
                && trues
                    .iter()
                    .any(|c| c.b == at.b && distinct(g, c.a, at.a) && n_is_false(at.a, c.a))
            {
                out.to_false.push(at.class);
            }
        }
        for (i, x) in trues.iter().enumerate() {
            for y in &trues[i + 1..] {
                if x.b == y.b && x.a != y.a && n_is_false(x.a, y.a) {
                    out.merge.push((x.a, y.a));
                }
            }
        }
    }
    Some(out)
}

// ---------------------------------------------------------------------------
// The rule
// ---------------------------------------------------------------------------

fn var(name: &str) -> Var {
    name.parse().expect("pattern var")
}

/// Computes the derivations; one match per union, the target in the subst:
/// `?t` / `?f` mark a union with `true` / `false`, `?o` a class.
#[derive(Clone)]
struct ClosureSearcher {
    theory: Arc<Theory>,
}

impl Searcher<Symbolic, ConstFold> for ClosureSearcher {
    fn search_with_limit(&self, g: &Graph, limit: usize) -> Vec<SearchMatches<'_, Symbolic>> {
        let out = derive(g, &self.theory);
        let mut matches = Vec::new();
        let mut push = |eclass: Id, v: &str, target: Id| {
            let mut s = Subst::default();
            s.insert(var(v), target);
            matches.push(SearchMatches {
                eclass,
                substs: vec![s],
                ast: None,
            });
        };
        for c in out.to_true {
            push(c, "?t", c);
        }
        for c in out.to_false {
            push(c, "?f", c);
        }
        for (x, y) in out.merge {
            if g.find(x) != g.find(y) {
                push(x, "?o", y);
            }
        }
        for (u, goal) in out.implies {
            push(u, "?i", goal);
        }
        matches.truncate(limit);
        matches
    }

    fn search_eclass_with_limit(
        &self,
        _g: &Graph,
        _eclass: Id,
        _limit: usize,
    ) -> Option<SearchMatches<'_, Symbolic>> {
        // A whole-graph computation: only `search_with_limit` derives.
        None
    }

    fn vars(&self) -> Vec<Var> {
        vec![var("?t"), var("?f"), var("?o"), var("?i")]
    }
}

struct UnionApplier;

impl Applier<Symbolic, ConstFold> for UnionApplier {
    fn apply_one(
        &self,
        g: &mut Graph,
        eclass: Id,
        subst: &Subst,
        _ast: Option<&PatternAst<Symbolic>>,
        _rule: Symbol,
    ) -> Vec<Id> {
        let target = if subst.get(var("?t")).is_some() {
            g.add(Symbolic::Lit(Literal::Bool(true)))
        } else if subst.get(var("?f")).is_some() {
            g.add(Symbolic::Lit(Literal::Bool(false)))
        } else if let Some(&o) = subst.get(var("?o")) {
            o
        } else if let Some(&goal) = subst.get(var("?i")) {
            // The clause `eclass ⟹ goal`, asserted true.
            let t = g.add(Symbolic::Lit(Literal::Bool(true)));
            let clause = g.add(Symbolic::Ite([eclass, goal, t]));
            return if g.union(clause, t) {
                vec![g.find(clause)]
            } else {
                Vec::new()
            };
        } else {
            return Vec::new();
        };
        if g.union(eclass, target) {
            vec![g.find(eclass)]
        } else {
            Vec::new()
        }
    }
}
