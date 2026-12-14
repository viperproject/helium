//! The `relation-closure` rule: the consequences of the program's relation
//! declarations (`vmir::RelationProps`, `vmir::Extremum`, `vmir::Rule`),
//! decided on a cell matrix instead of by instantiating axioms.
//!
//! Each saturation iteration the searcher rebuilds, per sort, one matrix per
//! relation over the sort's **nodes**: the canonical classes that are an
//! argument of a relation atom present in the e-graph, plus the extremum
//! constants present. A cell `(a, b)` of relation `R` is `Edge` (`R(a,b)`
//! holds), `NoEdge` (`¬R(a,b)` holds), unknown (neither), or both — a
//! conflict, which makes the current path infeasible.
//!
//! | step | derives |
//! |---|---|
//! | atoms | a present atom known `true` / `false` sets its cell |
//! | reflexive / irreflexive | the diagonal |
//! | symmetric | the mirrored cell |
//! | transitive | `Edge` closed under paths; `NoEdge(u,v)` spreads to `(a,b)` with `u →* a`, `b →* v` |
//! | antisymmetric | `Edge(a,b) ∧ a ≠ b ⟹ NoEdge(b,a)`; a cycle merges its nodes |
//! | total | `NoEdge(a,b) ∧ a ≠ b ⟹ Edge(b,a)`; `NoEdge` both ways merges |
//! | `top(R)` = t | `Edge(a,t)` for `a ≠ t` (or every `a`, once `R(t,t)` holds); `bottom` dually |
//! | rules | unit propagation: all literals of the clause but one are false ⟹ the last is true |
//!
//! `a ≠ b` is read from the e-graph (distinct literals or unique constants, a
//! known-false equality). Equal nodes are one class, so equality needs no
//! extra input.
//!
//! The matrix never adds a node or an atom: a rule is grounded over the
//! present nodes only. A rule's *conclusion* is derived for every grounding;
//! one of its *premises* (the contrapositive direction) only for cells that are
//! present atoms, which keeps the rule joins linear in the facts. Every
//! derivation is a consequence of the declarations, so the rule is sound.
//!
//! The outputs are unions: a present atom with `true` / `false`, two nodes
//! (antisymmetry, totality), a guard with `true` / `false`, `true` with `false`
//! (a conflict), and for a transitive relation the clauses `U ⟹ G` between two
//! unknown atoms that a path connects (case splits elsewhere read them).

use std::cell::RefCell;
use std::sync::Arc;

use egg::{Applier, EGraph, Id, PatternAst, Rewrite, SearchMatches, Searcher, Subst, Symbol, Var};

use crate::dhash::{HashMap, HashSet};
use crate::verify::analysis::ConstFold;
use crate::verify::func_registry::func_id_for_member;
use crate::verify::lang::{Discriminant, FuncId, Symbolic};
use crate::vmir::{
    BinOp, Declaration, Extremum, Literal, MemberId, Premise, Program, RelArg, RelationProps, Type,
};

type Graph = EGraph<Symbolic, ConstFold>;
type RwRule = Rewrite<Symbolic, ConstFold>;

/// Sort states kept per rule instance (one per verification unit) before the
/// cache is cleared.
const MAX_CACHED_STATES: usize = 256;

/// The exact input of one sort's derivation, apart from `≠`: the sort, its
/// nodes, its present atoms with their values, and the constants' nodes. The
/// key is compared in full, never by hash.
type StateKey = (
    usize,
    Vec<Id>,
    Vec<(usize, usize, usize, Option<bool>)>,
    Vec<Option<usize>>,
);

/// A propagated state, with every `≠` answer it read: the entry
/// is reused only if each answer still holds, since a graph rolled back to
/// the same class ids may know fewer disequalities.
type CachedState = (State, Vec<(usize, usize, bool)>);

/// The searcher runs every saturation iteration, mostly on unchanged
/// relation atoms: the propagated state is cached by its exact input
/// (`exact`). When the input changed, the sort's latest state (`last`) is
/// extended instead of rebuilt, if the new input only adds to it.
#[derive(Default)]
struct StateCache {
    exact: std::sync::Mutex<HashMap<StateKey, CachedState>>,
    last: std::sync::Mutex<HashMap<usize, (StateKey, CachedState)>>,
}

// ---------------------------------------------------------------------------
// The theory: the declarations, by e-graph function id
// ---------------------------------------------------------------------------

/// The relation declarations of a program, grouped by sort.
#[derive(Debug, Clone, Default)]
pub(crate) struct Theory {
    sorts: Vec<SortTheory>,
}

/// The declarations over one sort. Relations over the same sort share nodes,
/// so a rule may mention several of them.
#[derive(Debug, Clone, Default)]
struct SortTheory {
    rels: Vec<Rel>,
    consts: Vec<Const>,
    clauses: Vec<Clause>,
    /// `falsified_by[2 * rel + v]`: the clause literals `(clause, index)`
    /// over `rel` that a cell of value `v` makes false (polarity `!v`).
    falsified_by: Vec<Vec<(usize, usize)>>,
}

impl SortTheory {
    /// Fill [`Self::falsified_by`] once the clauses are known.
    fn index(&mut self) {
        self.falsified_by = vec![Vec::new(); 2 * self.rels.len()];
        for (c, cl) in self.clauses.iter().enumerate() {
            for (j, lit) in cl.lits.iter().enumerate() {
                if let CLit::Rel { rel, pos, .. } = *lit {
                    self.falsified_by[2 * rel + usize::from(!pos)].push((c, j));
                }
            }
        }
    }
}

#[derive(Debug, Clone)]
struct Rel {
    f: FuncId,
    props: RelationProps,
}

/// An extremum constant: `top` or `bottom` of `rels[rel]`.
#[derive(Debug, Clone, Copy)]
struct Const {
    f: FuncId,
    rel: usize,
    top: bool,
}

/// A rule as a clause: a disjunction of literals, `head` the conclusion's.
#[derive(Debug, Clone)]
struct Clause {
    vars: usize,
    lits: Vec<CLit>,
    head: usize,
}

#[derive(Debug, Clone, Copy)]
enum CLit {
    /// `rels[rel](args)`, or its negation when `!pos`.
    Rel {
        rel: usize,
        args: [CArg; 2],
        pos: bool,
    },
    /// `a = b` (a `≠` premise, negated into the clause).
    Eq(CArg, CArg),
}

#[derive(Debug, Clone, Copy)]
enum CArg {
    Var(usize),
    Const(usize),
}

impl Theory {
    /// The theory of `program`'s relation declarations (fragment-checked by
    /// `vmir::check_relations`).
    pub(crate) fn from_program(program: &Program) -> Theory {
        let mut sorts: Vec<(Type, SortTheory)> = Vec::new();
        let fn_of = |m: MemberId| match &program.decls[m] {
            Declaration::Function(f) => f,
            _ => unreachable!("fragment-checked: {m:?} is a function"),
        };
        let sort_of = |rel: MemberId| fn_of(rel).params.iter().next().expect("binary").clone();
        fn sort_index(sorts: &mut Vec<(Type, SortTheory)>, ty: Type) -> usize {
            if let Some(i) = sorts.iter().position(|(t, _)| *t == ty) {
                return i;
            }
            sorts.push((ty, SortTheory::default()));
            sorts.len() - 1
        }
        let rel_index = |st: &mut SortTheory, rel: MemberId| -> usize {
            let f = func_id_for_member(rel);
            if let Some(i) = st.rels.iter().position(|r| r.f == f) {
                return i;
            }
            st.rels.push(Rel {
                f,
                props: fn_of(rel).relation.unwrap_or_default(),
            });
            st.rels.len() - 1
        };
        for (id, decl) in program.decls.iter_enumerated() {
            if let Declaration::Function(f) = decl
                && f.relation.is_some()
            {
                let s = sort_index(&mut sorts, sort_of(id));
                rel_index(&mut sorts[s].1, id);
            }
        }
        for (id, decl) in program.decls.iter_enumerated() {
            if let Declaration::Function(f) = decl
                && let Some(ext) = f.extremum
            {
                let s = sort_index(&mut sorts, sort_of(ext.relation()));
                let st = &mut sorts[s].1;
                let rel = rel_index(st, ext.relation());
                st.consts.push(Const {
                    f: func_id_for_member(id),
                    rel,
                    top: matches!(ext, Extremum::Top(_)),
                });
            }
        }
        for decl in &program.decls {
            let Declaration::Rule(rule) = decl else {
                continue;
            };
            let s = sort_index(&mut sorts, sort_of(rule.conclusion.rel));
            let st = &mut sorts[s].1;
            let arg = |st: &SortTheory, a: &RelArg| match *a {
                RelArg::Var(i) => CArg::Var(usize::from(i)),
                RelArg::Const(c) => {
                    let f = func_id_for_member(c);
                    CArg::Const(
                        st.consts
                            .iter()
                            .position(|k| k.f == f)
                            .expect("fragment-checked: a rule constant is an extremum"),
                    )
                }
            };
            let lit = |st: &mut SortTheory, l: &crate::vmir::RelLit, pos: bool| {
                let rel = rel_index(st, l.rel);
                CLit::Rel {
                    rel,
                    args: [arg(st, &l.args[0]), arg(st, &l.args[1])],
                    pos,
                }
            };
            let mut lits = Vec::new();
            for p in &rule.premises {
                lits.push(match p {
                    Premise::Rel(l) => lit(st, l, !l.pos),
                    Premise::Ne(a, b) => CLit::Eq(arg(st, a), arg(st, b)),
                });
            }
            lits.push(lit(st, &rule.conclusion, rule.conclusion.pos));
            st.clauses.push(Clause {
                vars: rule.vars.len(),
                head: lits.len() - 1,
                lits,
            });
        }
        Theory {
            sorts: sorts
                .into_iter()
                .map(|(_, mut st)| {
                    st.index();
                    st
                })
                .collect(),
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.sorts.is_empty()
    }
}

/// The `relation-closure` rule for `theory`.
pub(crate) fn relation_closure_rule(theory: Theory) -> RwRule {
    crate::verify::rewrite::timed(
        Rewrite::new(
            "relation-closure",
            ClosureSearcher {
                theory: Arc::new(theory),
                cache: Arc::default(),
            },
            UnionApplier,
        )
        .expect("relation-closure rule"),
    )
}

// ---------------------------------------------------------------------------
// Reading the e-graph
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

/// The class of `true`, if the graph has one yet.
fn true_id(g: &Graph) -> Option<Id> {
    g.lookup(Symbolic::Lit(Literal::Bool(true)))
}

// ---------------------------------------------------------------------------
// Bit matrices
// ---------------------------------------------------------------------------

/// A square bit matrix over node indices.
#[derive(Clone)]
struct Mat {
    words: usize,
    bits: Vec<u64>,
}

impl Mat {
    fn new(n: usize) -> Self {
        let words = n.div_ceil(64).max(1);
        Mat {
            words,
            bits: vec![0; n * words],
        }
    }
    fn get(&self, i: usize, j: usize) -> bool {
        self.bits[i * self.words + j / 64] >> (j % 64) & 1 == 1
    }
    fn set(&mut self, i: usize, j: usize) {
        self.bits[i * self.words + j / 64] |= 1 << (j % 64);
    }
    fn row(&self, i: usize) -> &[u64] {
        &self.bits[i * self.words..(i + 1) * self.words]
    }
    /// `row(i) |= src`; returns the bits that were new.
    fn or_row(&mut self, i: usize, src: &[u64]) -> Vec<u64> {
        let w = self.words;
        self.bits[i * w..(i + 1) * w]
            .iter_mut()
            .zip(src)
            .map(|(dst, s)| {
                let new = s & !*dst;
                *dst |= s;
                new
            })
            .collect()
    }
}

fn ones(row: &[u64]) -> impl Iterator<Item = usize> + '_ {
    row.iter().enumerate().flat_map(|(w, &bits)| {
        let mut bits = bits;
        std::iter::from_fn(move || {
            (bits != 0).then(|| {
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                w * 64 + b
            })
        })
    })
}

fn intersects(a: &[u64], b: &[u64]) -> bool {
    a.iter().zip(b).any(|(x, y)| x & y != 0)
}

/// `row` with bit `i` set.
fn with_bit(row: &[u64], i: usize) -> Vec<u64> {
    let mut r = row.to_vec();
    r[i / 64] |= 1 << (i % 64);
    r
}

// ---------------------------------------------------------------------------
// The matrix state of one sort
// ---------------------------------------------------------------------------

/// One relation's cells. `edge` and `no` are kept with their transposes, so a
/// column is a row too. For a transitive relation `edge` is always closed
/// and `no` always spread along it (see [`State::set_edge`]).
#[derive(Clone)]
struct Cells {
    edge: Mat,
    edge_t: Mat,
    no: Mat,
    no_t: Mat,
}

/// The read-only context of one sort's derivation.
struct Sort<'a> {
    g: &'a Graph,
    th: &'a SortTheory,
    n: usize,
    /// Node index -> canonical class.
    ids: Vec<Id>,
    /// Constant index -> node, if the constant is in the graph.
    consts: Vec<Option<usize>>,
    /// Per relation: the present atoms, as `(atom, a, b)` node indices.
    atoms: Vec<Vec<(Atom, usize, usize)>>,
    /// Per relation: the present atoms' cells, and transposed.
    present: Vec<(Mat, Mat)>,
    /// `≠` between nodes, computed on demand: `(asked, answer)`.
    ne: RefCell<(Mat, Mat)>,
}

impl Sort<'_> {
    fn distinct(&self, a: usize, b: usize) -> bool {
        if a == b {
            return false;
        }
        let mut ne = self.ne.borrow_mut();
        if !ne.0.get(a, b) {
            let d = distinct(self.g, self.ids[a], self.ids[b]);
            for (x, y) in [(a, b), (b, a)] {
                ne.0.set(x, y);
                if d {
                    ne.1.set(x, y);
                }
            }
        }
        ne.1.get(a, b)
    }

    fn props(&self, r: usize) -> RelationProps {
        self.th.rels[r].props
    }
}

/// A cell newly decided: `(rel, a, b, value)`.
type Cell = (usize, usize, usize, bool);

#[derive(Clone)]
struct State {
    rels: Vec<Cells>,
    /// Some cell is both `Edge` and `NoEdge`, or two distinct nodes must be
    /// equal: the path is infeasible.
    conflict: bool,
    /// Node pairs the declarations force equal.
    merges: Vec<(usize, usize)>,
    /// The cells decided since the last propagation round. Every round
    /// after the first reads only these (semi-naive), so a case-split arm
    /// costs about as much as its own consequences.
    delta: Vec<Cell>,
    /// The first, full round has run: the rules and extrema that need no
    /// new cell to fire have fired.
    primed: bool,
}

impl State {
    fn new(s: &Sort) -> Self {
        let cells = Cells {
            edge: Mat::new(s.n),
            edge_t: Mat::new(s.n),
            no: Mat::new(s.n),
            no_t: Mat::new(s.n),
        };
        State {
            rels: vec![cells; s.th.rels.len()],
            conflict: false,
            merges: Vec::new(),
            delta: Vec::new(),
            primed: false,
        }
    }

    fn is(&self, r: usize, a: usize, b: usize, pos: bool) -> bool {
        let c = &self.rels[r];
        if pos {
            c.edge.get(a, b)
        } else {
            c.no.get(a, b)
        }
    }

    fn set(&mut self, s: &Sort, r: usize, a: usize, b: usize, pos: bool) {
        if pos {
            self.set_edge(s, r, a, b);
        } else {
            self.set_no(s, r, a, b);
        }
    }

    /// `R(a,b)`. For a transitive `R` this keeps both invariants: `edge` is
    /// closed, and `no` is spread along it — `NoEdge(u,v)` with `u →* x`
    /// and `y →* v` has `NoEdge(x,y)`. Every newly set cell joins `delta`.
    fn set_edge(&mut self, s: &Sort, r: usize, a: usize, b: usize) {
        if self.rels[r].edge.get(a, b) {
            return;
        }
        let p = s.props(r);
        let c = &mut self.rels[r];
        let delta = &mut self.delta;
        if p.transitive {
            // The new pairs are exactly `P × T`.
            let pre = with_bit(c.edge_t.row(a), a);
            let post = with_bit(c.edge.row(b), b);
            for x in ones(&pre) {
                let new = c.edge.or_row(x, &post);
                delta.extend(ones(&new).map(|y| (r, x, y, true)));
            }
            for y in ones(&post) {
                c.edge_t.or_row(y, &pre);
            }
            // Spread `no` over the new paths: every `y ∈ T` is now reached
            // from every `x ∈ P` ...
            let mut from_pre = vec![0u64; c.no.words];
            for x in ones(&pre) {
                for (d, w) in from_pre.iter_mut().zip(c.no.row(x)) {
                    *d |= w;
                }
            }
            for y in ones(&post) {
                let new = c.no.or_row(y, &from_pre);
                for v in ones(&new) {
                    c.no_t.set(v, y);
                    delta.push((r, y, v, false));
                }
            }
            // ... and every `x ∈ P` now reaches every `y ∈ T`.
            for u in 0..s.n {
                if intersects(c.no.row(u), &post) {
                    let new = c.no.or_row(u, &pre);
                    for v in ones(&new) {
                        c.no_t.set(v, u);
                        delta.push((r, u, v, false));
                    }
                }
            }
        } else {
            c.edge.set(a, b);
            c.edge_t.set(b, a);
            delta.push((r, a, b, true));
        }
        if p.symmetric {
            self.set_edge(s, r, b, a);
        }
    }

    /// `¬R(u,v)`, spread along the closure for a transitive `R`.
    fn set_no(&mut self, s: &Sort, r: usize, u: usize, v: usize) {
        if self.rels[r].no.get(u, v) {
            return;
        }
        let p = s.props(r);
        let c = &mut self.rels[r];
        if p.transitive {
            let from = with_bit(c.edge.row(u), u);
            let to = with_bit(c.edge_t.row(v), v);
            for x in ones(&from) {
                let new = c.no.or_row(x, &to);
                for y in ones(&new) {
                    c.no_t.set(y, x);
                    self.delta.push((r, x, y, false));
                }
            }
        } else {
            c.no.set(u, v);
            c.no_t.set(v, u);
            self.delta.push((r, u, v, false));
        }
        if p.symmetric {
            self.set_no(s, r, v, u);
        }
    }

    fn merge(&mut self, s: &Sort, a: usize, b: usize) {
        if s.distinct(a, b) {
            self.conflict = true;
        } else {
            let pair = (a.min(b), a.max(b));
            if !self.merges.contains(&pair) {
                self.merges.push(pair);
            }
        }
    }

    /// Seed the properties' unconditional facts and the known atoms.
    fn seed(&mut self, s: &Sort) {
        for r in 0..s.th.rels.len() {
            let p = s.props(r);
            for x in 0..s.n {
                if p.reflexive {
                    self.set_edge(s, r, x, x);
                }
                if p.irreflexive {
                    self.set_no(s, r, x, x);
                }
            }
            for &(at, a, b) in &s.atoms[r] {
                if let Some(v) = at.value {
                    self.set(s, r, a, b, v);
                }
            }
        }
    }

    /// Propagate to a fixpoint or a conflict. The first round fires every
    /// extremum and every rule in full; later rounds read only `delta`.
    fn propagate(&mut self, s: &Sort) {
        if !self.primed {
            self.primed = true;
            for k in 0..s.th.consts.len() {
                self.extremum(s, k);
            }
            for cl in &s.th.clauses {
                let mut out = Vec::new();
                for t in 0..cl.lits.len() {
                    if let CLit::Rel { .. } = cl.lits[t] {
                        let mut env = vec![None; cl.vars];
                        let mut done = vec![false; cl.lits.len()];
                        done[t] = true;
                        self.join(s, cl, t, &mut env, &mut done, &mut out);
                    }
                }
                for (r, a, b, pos) in out {
                    self.set(s, r, a, b, pos);
                }
            }
        }
        while !self.delta.is_empty() && !self.conflict {
            let delta = std::mem::take(&mut self.delta);
            // A cell set both ways is a conflict.
            if delta.iter().any(|&(r, a, b, pos)| self.is(r, a, b, !pos)) {
                self.conflict = true;
                return;
            }
            let mut out = Vec::new();
            for &cell in &delta {
                self.order(s, cell);
                self.extrema_on(s, cell);
                self.clauses_on(s, cell, &mut out);
            }
            for (r, a, b, pos) in out {
                self.set(s, r, a, b, pos);
            }
        }
    }

    /// Constant `k`'s facts: `R(a,t)` (top) or `R(t,a)` (bottom) for every
    /// `a ≠ t`, or every `a` once `R(t,t)` holds.
    fn extremum(&mut self, s: &Sort, k: usize) {
        let c = s.th.consts[k];
        let Some(t) = s.consts[k] else {
            return;
        };
        let all = self.rels[c.rel].edge.get(t, t);
        for a in (0..s.n).filter(|&a| a != t && (all || s.distinct(a, t))) {
            if c.top {
                self.set_edge(s, c.rel, a, t);
            } else {
                self.set_edge(s, c.rel, t, a);
            }
        }
    }

    /// A new `R(t,t)` lifts the `a ≠ t` guard of `t`'s extremum facts.
    fn extrema_on(&mut self, s: &Sort, (r, a, b, pos): Cell) {
        if !pos || a != b {
            return;
        }
        for k in 0..s.th.consts.len() {
            if s.th.consts[k].rel == r && s.consts[k] == Some(a) {
                self.extremum(s, k);
            }
        }
    }

    /// Antisymmetry and totality, on one new cell.
    fn order(&mut self, s: &Sort, (r, a, b, pos): Cell) {
        if a == b {
            return;
        }
        let p = s.props(r);
        if pos && p.antisymmetric {
            if self.rels[r].edge.get(b, a) {
                self.merge(s, a, b);
            } else if s.distinct(a, b) {
                self.set_no(s, r, b, a);
            }
        }
        if !pos && p.total {
            if self.rels[r].no.get(b, a) {
                self.merge(s, a, b);
            } else if s.distinct(a, b) {
                self.set_edge(s, r, b, a);
            }
        }
    }

    /// Unit propagation through one new cell: every clause literal the cell
    /// falsifies is bound to it, and the other literals are joined as usual.
    fn clauses_on(&self, s: &Sort, (r, a, b, pos): Cell, out: &mut Vec<Cell>) {
        // A clause literal with polarity `p` is false when the cell says `!p`.
        for &(c, j) in &s.th.falsified_by[2 * r + usize::from(pos)] {
            let cl = &s.th.clauses[c];
            let CLit::Rel { args, .. } = cl.lits[j] else {
                unreachable!("indexed literals are relation literals");
            };
            let mut env = vec![None; cl.vars];
            let fits = args.iter().zip([a, b]).all(|(arg, node)| match *arg {
                CArg::Var(i) => match env[i] {
                    Some(v) => v == node,
                    None => {
                        env[i] = Some(node);
                        true
                    }
                },
                CArg::Const(k) => s.consts[k] == Some(node),
            });
            if !fits {
                continue;
            }
            let mut done = vec![false; cl.lits.len()];
            done[j] = true;
            for t in 0..cl.lits.len() {
                if t != j && matches!(cl.lits[t], CLit::Rel { .. }) {
                    done[t] = true;
                    self.join(s, cl, t, &mut env, &mut done, out);
                    done[t] = false;
                }
            }
        }
    }

    fn join(
        &self,
        s: &Sort,
        cl: &Clause,
        target: usize,
        env: &mut Vec<Option<usize>>,
        done: &mut Vec<bool>,
        out: &mut Vec<(usize, usize, usize, bool)>,
    ) {
        let val = |env: &[Option<usize>], a: CArg| -> Result<Option<usize>, ()> {
            match a {
                CArg::Var(i) => Ok(env[i]),
                // An absent constant has no node: nothing to ground.
                CArg::Const(k) => s.consts[k].map(Some).ok_or(()),
            }
        };
        // The open relation literal with the most bound arguments.
        let next = cl
            .lits
            .iter()
            .enumerate()
            .filter(|&(j, l)| !done[j] && matches!(l, CLit::Rel { .. }))
            .max_by_key(|&(_, l)| match l {
                CLit::Rel { args, .. } => args
                    .iter()
                    .filter(|a| matches!(val(env, **a), Ok(Some(_)) | Err(_)))
                    .count(),
                CLit::Eq(..) => 0,
            });
        let Some((j, &CLit::Rel { rel, args, pos })) = next else {
            return self.ground_target(s, cl, target, env, out);
        };
        // The literal must be false: the opposite cell state.
        let c = &self.rels[rel];
        let (m, mt) = if pos {
            (&c.no, &c.no_t)
        } else {
            (&c.edge, &c.edge_t)
        };
        let (Ok(x), Ok(y)) = (val(env, args[0]), val(env, args[1])) else {
            return;
        };
        done[j] = true;
        let mut bind = |env: &mut Vec<Option<usize>>, done: &mut Vec<bool>, a: usize, b: usize| {
            // Bind the unbound variables, and undo exactly those afterwards.
            let mut undo = [None; 2];
            for (k, (arg, node)) in args.iter().zip([a, b]).enumerate() {
                if let CArg::Var(i) = *arg {
                    match env[i] {
                        None => {
                            env[i] = Some(node);
                            undo[k] = Some(i);
                        }
                        Some(v) if v != node => {
                            undo.iter().flatten().for_each(|&i| env[i] = None);
                            return;
                        }
                        Some(_) => {}
                    }
                }
            }
            self.join(s, cl, target, env, done, out);
            undo.iter().flatten().for_each(|&i| env[i] = None);
        };
        match (x, y) {
            (Some(a), Some(b)) => {
                if m.get(a, b) {
                    bind(env, done, a, b);
                }
            }
            (Some(a), None) => {
                for b in ones(m.row(a)) {
                    bind(env, done, a, b);
                }
            }
            (None, Some(b)) => {
                for a in ones(mt.row(b)) {
                    bind(env, done, a, b);
                }
            }
            (None, None) => {
                for a in 0..s.n {
                    for b in ones(m.row(a)) {
                        bind(env, done, a, b);
                    }
                }
            }
        }
        done[j] = false;
    }

    /// Every other relation literal is false under `env`: ground the target
    /// (all nodes for the conclusion, present atoms for a premise), check the
    /// `≠` premises, and record the derived cells.
    fn ground_target(
        &self,
        s: &Sort,
        cl: &Clause,
        target: usize,
        env: &[Option<usize>],
        out: &mut Vec<(usize, usize, usize, bool)>,
    ) {
        let CLit::Rel { rel, args, pos } = cl.lits[target] else {
            unreachable!("the target is a relation literal");
        };
        let arg = |env: &[Option<usize>], a: CArg| match a {
            CArg::Var(i) => env[i],
            CArg::Const(k) => s.consts[k],
        };
        let mut emit = |env: &[Option<usize>]| {
            // `≠` premises (clause literals `a = b`) must be false: distinct.
            let eq_false = cl.lits.iter().all(|l| match *l {
                CLit::Eq(a, b) => match (arg(env, a), arg(env, b)) {
                    (Some(a), Some(b)) => s.distinct(a, b),
                    _ => false,
                },
                CLit::Rel { .. } => true,
            });
            if !eq_false {
                return;
            }
            let (Some(a), Some(b)) = (arg(env, args[0]), arg(env, args[1])) else {
                return;
            };
            if !self.is(rel, a, b, pos) {
                out.push((rel, a, b, pos));
            }
        };
        let consts_absent = args
            .iter()
            .any(|a| matches!(a, CArg::Const(k) if s.consts[*k].is_none()));
        if consts_absent {
            return;
        }
        let unbound: Vec<usize> = args
            .iter()
            .filter_map(|a| match a {
                CArg::Var(i) if env[*i].is_none() => Some(*i),
                _ => None,
            })
            .collect();
        if unbound.is_empty() {
            return emit(env);
        }
        let mut env = env.to_vec();
        if target == cl.head {
            // The conclusion: every grounding over the present nodes.
            let vars: Vec<usize> = {
                let mut v = unbound.clone();
                v.dedup();
                v
            };
            let mut idx = vec![0usize; vars.len()];
            if s.n == 0 {
                return;
            }
            loop {
                for (k, &v) in vars.iter().enumerate() {
                    env[v] = Some(idx[k]);
                }
                emit(&env);
                let Some(k) = idx.iter().position(|&i| i + 1 < s.n) else {
                    break;
                };
                idx[k] += 1;
                idx[..k].iter_mut().for_each(|i| *i = 0);
            }
        } else {
            // A premise: only the present atoms, never a new one.
            let (m, mt) = &s.present[rel];
            let bound = |a: CArg| match a {
                CArg::Var(i) => env[i],
                CArg::Const(k) => s.consts[k],
            };
            let cells: Vec<(usize, usize)> = match (bound(args[0]), bound(args[1])) {
                (Some(a), None) => ones(m.row(a)).map(|b| (a, b)).collect(),
                (None, Some(b)) => ones(mt.row(b)).map(|a| (a, b)).collect(),
                _ => s.atoms[rel].iter().map(|&(_, a, b)| (a, b)).collect(),
            };
            for (a, b) in cells {
                let fits = |arg: CArg, node: usize, env: &mut Vec<Option<usize>>| match arg {
                    CArg::Var(i) => match env[i] {
                        Some(v) => v == node,
                        None => {
                            env[i] = Some(node);
                            true
                        }
                    },
                    CArg::Const(k) => s.consts[k] == Some(node),
                };
                let saved = env.clone();
                if fits(args[0], a, &mut env) && fits(args[1], b, &mut env) {
                    emit(&env);
                }
                env = saved;
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Derivation
// ---------------------------------------------------------------------------

/// What one iteration derives, as unions.
#[derive(Default)]
struct Out {
    to_true: Vec<Id>,
    to_false: Vec<Id>,
    merge: Vec<(Id, Id)>,
    /// `(u, g)`: assert the clause `u ⟹ g` (two atoms still unknown).
    implies: Vec<(Id, Id)>,
    /// The path is infeasible: union `true` with `false`.
    contradiction: bool,
}

fn derive(g: &Graph, theory: &Theory, cache: &StateCache) -> Out {
    let mut out = Out::default();
    for (sort, th) in theory.sorts.iter().enumerate() {
        derive_sort(g, sort, th, cache, &mut out);
        if out.contradiction {
            break;
        }
    }
    out
}

/// The state of `s`: the known atoms seeded and propagated.
///
/// There is no probing (assume a cell's value, propagate, look for a
/// conflict): for a transitive relation a cell whose `Edge` conflicts already
/// has `NoEdge` from the spread of `no` along paths, and on the Nagini and
/// Flo benchmarks probing decided no cell at all.
fn settle(s: &Sort) -> State {
    let mut st = State::new(s);
    st.seed(s);
    st.propagate(s);
    st
}

/// Extend `st`, the settled state of the input `old`, to the input of `s` —
/// if `s` only adds to it: every old node is still a node (no class was
/// merged), every old atom is still present with the same value if it had
/// one, the constants are unchanged, and every `≠` answer `st` read still
/// holds. Then every fact of `st` still holds, so it is remapped onto the new
/// nodes, the new nodes and atoms are seeded, and propagation continues from
/// there. `None` when `s` is not such an extension: rebuild instead.
fn extend(s: &Sort, old: &StateKey, st: &State, asked: &[(usize, usize, bool)]) -> Option<State> {
    let (_, old_ids, old_atoms, old_consts) = old;
    let index: HashMap<Id, usize> = s.ids.iter().enumerate().map(|(i, &id)| (id, i)).collect();
    let map: Vec<usize> = old_ids
        .iter()
        .map(|id| index.get(id).copied())
        .collect::<Option<_>>()?;
    let mapped = |o: Option<usize>| o.map(|i| map[i]);
    if old_consts
        .iter()
        .zip(&s.consts)
        .any(|(&o, &c)| mapped(o) != c)
    {
        return None;
    }
    let values: HashMap<(usize, usize, usize), Option<bool>> = s
        .atoms
        .iter()
        .enumerate()
        .flat_map(|(r, ats)| ats.iter().map(move |&(at, a, b)| ((r, a, b), at.value)))
        .collect();
    for &(r, a, b, v) in old_atoms {
        let now = values.get(&(r, map[a], map[b]))?;
        if v.is_some() && *now != v {
            return None;
        }
    }
    // Re-asked through `s`, so the new entry's log keeps them.
    if !asked
        .iter()
        .all(|&(a, b, d)| s.distinct(map[a], map[b]) == d)
    {
        return None;
    }

    let mut new = State::new(s);
    for (r, c) in st.rels.iter().enumerate() {
        let nc = &mut new.rels[r];
        for a in 0..old_ids.len() {
            for b in ones(c.edge.row(a)) {
                nc.edge.set(map[a], map[b]);
                nc.edge_t.set(map[b], map[a]);
            }
            for b in ones(c.no.row(a)) {
                nc.no.set(map[a], map[b]);
                nc.no_t.set(map[b], map[a]);
            }
        }
    }
    new.conflict = st.conflict;
    new.merges = st.merges.iter().map(|&(a, b)| (map[a], map[b])).collect();
    if new.conflict {
        return Some(new);
    }
    // The new nodes' diagonal; every atom's value (the old ones are no-ops).
    let mut is_old = vec![false; s.n];
    map.iter().for_each(|&i| is_old[i] = true);
    for r in 0..s.th.rels.len() {
        let p = s.props(r);
        for x in (0..s.n).filter(|&x| !is_old[x]) {
            if p.reflexive {
                new.set_edge(s, r, x, x);
            }
            if p.irreflexive {
                new.set_no(s, r, x, x);
            }
        }
        for &(at, a, b) in &s.atoms[r] {
            if let Some(v) = at.value {
                new.set(s, r, a, b, v);
            }
        }
    }
    // Unprimed: the extrema and the rules fire in full once more, which
    // covers the new nodes (a conclusion is grounded over every node) and the
    // new atoms (a premise target must be present); the old facts make
    // those firings no-ops.
    new.propagate(s);
    Some(new)
}

fn derive_sort(g: &Graph, sort: usize, th: &SortTheory, cache: &StateCache, out: &mut Out) {
    // Nodes: the atoms' arguments and the present constants.
    let mut ids: Vec<Id> = Vec::new();
    let mut index: HashMap<Id, usize> = HashMap::default();
    let mut node = |id: Id, ids: &mut Vec<Id>| -> usize {
        *index.entry(id).or_insert_with(|| {
            ids.push(id);
            ids.len() - 1
        })
    };
    let raw: Vec<Vec<Atom>> = th.rels.iter().map(|r| atoms(g, r.f)).collect();
    if raw.iter().all(Vec::is_empty) {
        return;
    }
    let atoms: Vec<Vec<(Atom, usize, usize)>> = raw
        .iter()
        .map(|ats| {
            ats.iter()
                .map(|at| (*at, node(at.a, &mut ids), node(at.b, &mut ids)))
                .collect()
        })
        .collect();
    let consts: Vec<Option<usize>> = th
        .consts
        .iter()
        .map(|c| {
            g.lookup(Symbolic::FuncApp(c.f, Box::new([]), Box::new([])))
                .map(|cl| node(g.find(cl), &mut ids))
        })
        .collect();
    let n = ids.len();
    let s = Sort {
        g,
        th,
        n,
        ids,
        present: atoms
            .iter()
            .map(|ats| {
                let (mut m, mut t) = (Mat::new(n), Mat::new(n));
                for &(_, a, b) in ats {
                    m.set(a, b);
                    t.set(b, a);
                }
                (m, t)
            })
            .collect(),
        consts,
        atoms,
        ne: RefCell::new((Mat::new(n), Mat::new(n))),
    };

    let key: StateKey = (
        sort,
        s.ids.clone(),
        s.atoms
            .iter()
            .enumerate()
            .flat_map(|(r, ats)| ats.iter().map(move |&(at, a, b)| (r, a, b, at.value)))
            .collect(),
        s.consts.clone(),
    );
    let hit = cache
        .exact
        .lock()
        .expect("relation state cache")
        .get(&key)
        .filter(|(_, ne)| {
            ne.iter()
                .all(|&(a, b, d)| distinct(g, s.ids[a], s.ids[b]) == d)
        })
        .map(|(st, _)| st.clone());
    let st = hit.unwrap_or_else(|| {
        let last = cache
            .last
            .lock()
            .expect("relation state cache")
            .get(&sort)
            .cloned();
        let st = last
            .and_then(|(old, (st, asked))| extend(&s, &old, &st, &asked))
            .unwrap_or_else(|| settle(&s));
        // Every `≠` answer read, the extended state's included: `extend`
        // re-asks the old ones through `s`.
        let ne = s.ne.borrow();
        let mut asked = Vec::new();
        for a in 0..n {
            for b in ones(ne.0.row(a)).filter(|&b| a < b) {
                asked.push((a, b, ne.1.get(a, b)));
            }
        }
        drop(ne);
        let entry = (st.clone(), asked);
        cache
            .last
            .lock()
            .expect("relation state cache")
            .insert(sort, (key.clone(), entry.clone()));
        let mut exact = cache.exact.lock().expect("relation state cache");
        if exact.len() >= MAX_CACHED_STATES {
            exact.clear();
        }
        exact.insert(key, entry);
        st
    });
    if st.conflict {
        out.contradiction = true;
        return;
    }
    for r in 0..th.rels.len() {
        for &(at, a, b) in &s.atoms[r] {
            if at.value != Some(true) && st.is(r, a, b, true) {
                out.to_true.push(at.class);
            } else if at.value != Some(false) && st.is(r, a, b, false) {
                out.to_false.push(at.class);
            }
        }
    }
    for &(a, b) in &st.merges {
        out.merge.push((s.ids[a], s.ids[b]));
    }
    implications(g, &s, &st, out);
}

/// Conditional reachability: an unknown `U = R(a,b)` with `x →* a` and
/// `b →* y` known makes an unknown `G = R(x,y)` follow from it. Asserted as
/// the clause `U ⟹ G` (the transitivity instances with their known links
/// collapsed), so a premise that only holds under a path condition still
/// reaches the goal — case splits read this structure.
fn implications(g: &Graph, s: &Sort, st: &State, out: &mut Out) {
    let Some(t) = true_id(g) else {
        return;
    };
    for r in (0..s.th.rels.len()).filter(|&r| s.props(r).transitive) {
        let c = &st.rels[r];
        let unknown: Vec<(usize, usize, Id)> = s.atoms[r]
            .iter()
            .filter(|&&(_, a, b)| !c.edge.get(a, b) && !c.no.get(a, b))
            .map(|&(at, a, b)| (a, b, at.class))
            .collect();
        let mut by_source: HashMap<usize, Vec<(usize, Id)>> = HashMap::default();
        for &(x, y, cl) in &unknown {
            by_source.entry(x).or_default().push((y, cl));
        }
        for &(a, b, u) in &unknown {
            for x in std::iter::once(a).chain(ones(c.edge_t.row(a))) {
                for &(y, goal) in by_source.get(&x).into_iter().flatten() {
                    if goal != u && (y == b || c.edge.get(b, y)) {
                        let known = g
                            .lookup(Symbolic::Ite([u, goal, t]))
                            .is_some_and(|k| known_bool(g, k) == Some(true));
                        if !known {
                            out.implies.push((u, goal));
                        }
                    }
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// The rule
// ---------------------------------------------------------------------------

fn var(name: &str) -> Var {
    name.parse().expect("pattern var")
}

/// Computes the derivations; one match per union, the target in the subst:
/// `?t` / `?f` mark a union with `true` / `false`, `?o` a class, `?i` a
/// clause, `?x` a contradiction.
#[derive(Clone)]
struct ClosureSearcher {
    theory: Arc<Theory>,
    cache: Arc<StateCache>,
}

impl Searcher<Symbolic, ConstFold> for ClosureSearcher {
    fn search_with_limit(&self, g: &Graph, limit: usize) -> Vec<SearchMatches<'_, Symbolic>> {
        let out = derive(g, &self.theory, &self.cache);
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
        if out.contradiction {
            // Any class serves as the match site: the applier ignores it.
            if let Some(c) = g.classes().next().map(|c| c.id) {
                push(c, "?x", c);
            }
            matches.truncate(limit);
            return matches;
        }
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
        vec![var("?t"), var("?f"), var("?o"), var("?i"), var("?x")]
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
        let (from, target) = if subst.get(var("?t")).is_some() {
            (eclass, g.add(Symbolic::Lit(Literal::Bool(true))))
        } else if subst.get(var("?f")).is_some() {
            (eclass, g.add(Symbolic::Lit(Literal::Bool(false))))
        } else if let Some(&o) = subst.get(var("?o")) {
            (eclass, o)
        } else if let Some(&goal) = subst.get(var("?i")) {
            // The clause `eclass ⟹ goal`, asserted true.
            let t = g.add(Symbolic::Lit(Literal::Bool(true)));
            (g.add(Symbolic::Ite([eclass, goal, t])), t)
        } else if subst.get(var("?x")).is_some() {
            let t = g.add(Symbolic::Lit(Literal::Bool(true)));
            (g.add(Symbolic::Lit(Literal::Bool(false))), t)
        } else {
            return Vec::new();
        };
        if g.union(from, target) {
            vec![g.find(from)]
        } else {
            Vec::new()
        }
    }
}

#[cfg(test)]
mod tests;
