//! The matrix engine on hand-built e-graphs: one theory per test, one sort.
//!
//! Function ids: relations `1`, `2`, `3`; constants `50..`; the unique
//! constants `100..` are pairwise distinct nodes, `Fresh` nodes are not
//! provably distinct from anything.

use super::*;
use crate::dhash::HashSet;

const R: usize = 0;
const E: usize = 1;
const N: usize = 2;

struct Fixture {
    g: Graph,
    th: SortTheory,
}

fn props(f: impl FnOnce(&mut RelationProps)) -> RelationProps {
    let mut p = RelationProps::default();
    f(&mut p);
    p
}

impl Fixture {
    /// Relations `R`, `E`, `N` (ids 1, 2, 3); `R` has `props`.
    fn new(r: RelationProps) -> Self {
        let uniques: HashSet<FuncId> = (100..120).chain([60, 61]).map(FuncId).collect();
        let g = Graph::new(ConstFold::new(Default::default(), Arc::new(uniques)));
        let rel = |f, props| Rel {
            f: FuncId(f),
            props,
        };
        Fixture {
            g,
            th: SortTheory {
                rels: vec![
                    rel(1, r),
                    rel(2, RelationProps::default()),
                    rel(3, RelationProps::default()),
                ],
                consts: Vec::new(),
                clauses: Vec::new(),
                falsified_by: Vec::new(),
            },
        }
    }

    /// A pairwise-distinct node.
    fn uniq(&mut self, k: usize) -> Id {
        self.g.add(Symbolic::FuncApp(
            FuncId(100 + k),
            Box::new([]),
            Box::new([]),
        ))
    }

    /// A node not provably distinct from any other.
    fn fresh(&mut self, k: u32) -> Id {
        self.g.add(Symbolic::Fresh(k))
    }

    /// An extremum constant `f` of `R`; unique if `f` is 60 or 61.
    fn extremum(&mut self, f: usize, top: bool) -> Id {
        self.th.consts.push(Const {
            f: FuncId(f),
            rel: R,
            top,
        });
        self.g
            .add(Symbolic::FuncApp(FuncId(f), Box::new([]), Box::new([])))
    }

    fn atom(&mut self, rel: usize, a: Id, b: Id) -> Id {
        let f = self.th.rels[rel].f;
        self.g
            .add(Symbolic::FuncApp(f, Box::new([]), Box::new([a, b])))
    }

    /// Assert `rel(a, b) == value`.
    fn fact(&mut self, rel: usize, a: Id, b: Id, value: bool) {
        let at = self.atom(rel, a, b);
        let v = self.g.add(Symbolic::Lit(Literal::Bool(value)));
        self.g.union(at, v);
        self.g.rebuild();
    }

    fn clause(&mut self, vars: usize, lits: Vec<CLit>) {
        let head = lits.len() - 1;
        self.th.clauses.push(Clause { vars, lits, head });
    }

    fn derive(&mut self) -> Out {
        self.g.rebuild();
        derive(
            &self.g,
            &Theory {
                sorts: vec![{
                    let mut th = self.th.clone();
                    th.index();
                    th
                }],
            },
            &StateCache::default(),
        )
    }

    /// The derived value of the atom `class`, if any.
    fn value(&mut self, class: Id) -> Option<bool> {
        let out = self.derive();
        assert!(!out.contradiction, "unexpected contradiction");
        let c = self.g.find(class);
        let has = |v: &[Id]| v.iter().any(|&x| self.g.find(x) == c);
        match (has(&out.to_true), has(&out.to_false)) {
            (true, false) => Some(true),
            (false, true) => Some(false),
            (false, false) => None,
            (true, true) => panic!("derived both values"),
        }
    }
}

fn rel(rel: usize, a: CArg, b: CArg, pos: bool) -> CLit {
    CLit::Rel {
        rel,
        args: [a, b],
        pos,
    }
}

fn v(i: usize) -> CArg {
    CArg::Var(i)
}

#[test]
fn transitive_chain() {
    let mut fx = Fixture::new(props(|p| p.transitive = true));
    let (a, b, c) = (fx.fresh(0), fx.fresh(1), fx.fresh(2));
    fx.fact(R, a, b, true);
    fx.fact(R, b, c, true);
    let goal = fx.atom(R, a, c);
    let back = fx.atom(R, c, a);
    assert_eq!(fx.value(goal), Some(true));
    assert_eq!(fx.value(back), None);
}

/// `¬R(a,c)` and `R(a,b)` give `¬R(b,c)`: the negative fact travels.
#[test]
fn no_edge_along_paths() {
    let mut fx = Fixture::new(props(|p| p.transitive = true));
    let (a, b, c) = (fx.fresh(0), fx.fresh(1), fx.fresh(2));
    fx.fact(R, a, b, true);
    fx.fact(R, a, c, false);
    let goal = fx.atom(R, b, c);
    assert_eq!(fx.value(goal), Some(false));
}

#[test]
fn symmetric_mirrors_both_values() {
    let mut fx = Fixture::new(props(|p| p.symmetric = true));
    let (a, b, c) = (fx.fresh(0), fx.fresh(1), fx.fresh(2));
    fx.fact(R, a, b, true);
    fx.fact(R, a, c, false);
    let (ba, ca) = (fx.atom(R, b, a), fx.atom(R, c, a));
    assert_eq!(fx.value(ba), Some(true));
    assert_eq!(fx.value(ca), Some(false));
}

#[test]
fn reflexive_conflict_is_a_contradiction() {
    let mut fx = Fixture::new(props(|p| p.reflexive = true));
    let a = fx.fresh(0);
    fx.fact(R, a, a, false);
    assert!(fx.derive().contradiction);
}

/// A strict order is asymmetric: `lt(a,b)` gives `¬lt(b,a)`.
#[test]
fn strict_order_is_asymmetric() {
    let mut fx = Fixture::new(props(|p| {
        p.irreflexive = true;
        p.transitive = true;
    }));
    let (a, b) = (fx.fresh(0), fx.fresh(1));
    fx.fact(R, a, b, true);
    let back = fx.atom(R, b, a);
    assert_eq!(fx.value(back), Some(false));
}

/// Strict totality is trichotomy: it needs `a ≠ b`.
#[test]
fn strict_total_needs_distinct() {
    let strict_total = props(|p| {
        p.irreflexive = true;
        p.transitive = true;
        p.total = true;
    });
    let mut fx = Fixture::new(strict_total);
    let (a, b) = (fx.uniq(0), fx.uniq(1));
    fx.fact(R, a, b, false);
    let back = fx.atom(R, b, a);
    assert_eq!(fx.value(back), Some(true));

    let mut fx = Fixture::new(strict_total);
    let (a, b) = (fx.fresh(0), fx.fresh(1));
    fx.fact(R, a, b, false);
    let back = fx.atom(R, b, a);
    assert_eq!(fx.value(back), None);
}

/// Total: `¬R` both ways forces equality — a merge, or a contradiction for
/// distinct nodes.
#[test]
fn total_both_no_edges() {
    let total = props(|p| p.total = true);
    let mut fx = Fixture::new(total);
    let (a, b) = (fx.fresh(0), fx.fresh(1));
    fx.fact(R, a, b, false);
    fx.fact(R, b, a, false);
    let out = fx.derive();
    assert_eq!(out.merge.len(), 1);

    let mut fx = Fixture::new(total);
    let (a, b) = (fx.uniq(0), fx.uniq(1));
    fx.fact(R, a, b, false);
    fx.fact(R, b, a, false);
    assert!(fx.derive().contradiction);
}

#[test]
fn antisymmetric_cycle_merges() {
    let po = props(|p| {
        p.antisymmetric = true;
        p.transitive = true;
    });
    let mut fx = Fixture::new(po);
    let (a, b, c) = (fx.fresh(0), fx.fresh(1), fx.fresh(2));
    fx.fact(R, a, b, true);
    fx.fact(R, b, c, true);
    fx.fact(R, c, a, true);
    let out = fx.derive();
    assert!(!out.contradiction);
    assert_eq!(out.merge.len(), 3);

    // Through distinct nodes the cycle is a contradiction, and an edge
    // between distinct nodes rules out the reverse.
    let mut fx = Fixture::new(po);
    let (a, b, c) = (fx.uniq(0), fx.uniq(1), fx.uniq(2));
    fx.fact(R, a, b, true);
    let back = fx.atom(R, b, a);
    assert_eq!(fx.value(back), Some(false));
    fx.fact(R, b, c, true);
    fx.fact(R, c, a, true);
    assert!(fx.derive().contradiction);
}

/// The weak top: `R(a,t)` for `a ≠ t`, and for every `a` once `R(t,t)`.
#[test]
fn top_is_weak() {
    let mut fx = Fixture::new(RelationProps::default());
    let t = fx.extremum(60, true);
    let (u, x) = (fx.uniq(0), fx.fresh(0));
    let (ut, xt, tu) = (fx.atom(R, u, t), fx.atom(R, x, t), fx.atom(R, t, u));
    assert_eq!(fx.value(ut), Some(true));
    // `x` may be `t`, and `R(t,t)` is not known.
    assert_eq!(fx.value(xt), None);
    // Nothing says `t` is strictly above.
    assert_eq!(fx.value(tu), None);
    fx.fact(R, t, t, true);
    assert_eq!(fx.value(xt), Some(true));
}

/// Flo's `lt`: a strict total order with top and bottom.
#[test]
fn strict_total_extrema() {
    let mut fx = Fixture::new(props(|p| {
        p.irreflexive = true;
        p.transitive = true;
        p.total = true;
    }));
    let top = fx.extremum(60, true);
    let bot = fx.extremum(61, false);
    let x = fx.uniq(0);
    let (x_top, top_x, bot_x, top_bot) = (
        fx.atom(R, x, top),
        fx.atom(R, top, x),
        fx.atom(R, bot, x),
        fx.atom(R, top, bot),
    );
    assert_eq!(fx.value(x_top), Some(true));
    assert_eq!(fx.value(top_x), Some(false));
    assert_eq!(fx.value(bot_x), Some(true));
    assert_eq!(fx.value(top_bot), Some(false));
}

/// Nagini's sibling exclusion `E(a,c) ∧ E(b,c) ∧ a ≠ b ⟹ N(a,b)`: the guard
/// keeps a node from excluding itself.
#[test]
fn exclusion_needs_distinct_siblings() {
    let exclusion = |fx: &mut Fixture| {
        fx.clause(
            3,
            vec![
                rel(E, v(0), v(2), false),
                rel(E, v(1), v(2), false),
                CLit::Eq(v(0), v(1)),
                rel(N, v(0), v(1), true),
            ],
        );
    };
    let mut fx = Fixture::new(props(|p| p.reflexive = true));
    exclusion(&mut fx);
    let (a, b, c) = (fx.uniq(0), fx.uniq(1), fx.uniq(2));
    fx.fact(E, a, c, true);
    fx.fact(E, b, c, true);
    let (ab, aa) = (fx.atom(N, a, b), fx.atom(N, a, a));
    assert_eq!(fx.value(ab), Some(true));
    assert_eq!(fx.value(aa), None);

    // Siblings not known distinct are not excluded.
    let mut fx = Fixture::new(RelationProps::default());
    exclusion(&mut fx);
    let (a, b, c) = (fx.fresh(0), fx.fresh(1), fx.fresh(2));
    fx.fact(E, a, c, true);
    fx.fact(E, b, c, true);
    let ab = fx.atom(N, a, b);
    assert_eq!(fx.value(ab), None);
}

/// A rule propagates backwards: `R(a,b) ∧ N(b,c) ⟹ ¬R(a,c)` with `N(b,c)`
/// and `R(a,c)` known gives `¬R(a,b)` for a present atom.
#[test]
fn rules_propagate_backwards() {
    let mut fx = Fixture::new(props(|p| p.transitive = true));
    fx.clause(
        3,
        vec![
            rel(R, v(0), v(1), false),
            rel(N, v(1), v(2), false),
            rel(R, v(0), v(2), false),
        ],
    );
    let (a, b, c) = (fx.fresh(0), fx.fresh(1), fx.fresh(2));
    fx.fact(N, b, c, true);
    fx.fact(R, a, c, true);
    let ab = fx.atom(R, a, b);
    assert_eq!(fx.value(ab), Some(false));
}

/// `E(a,b) ⟹ R(a,b)` with transitive `R`: a generator edge joins the
/// closure, and a generator atom that would close a forbidden path is false.
#[test]
fn generator_rule() {
    let mut fx = Fixture::new(props(|p| p.transitive = true));
    fx.clause(2, vec![rel(E, v(0), v(1), false), rel(R, v(0), v(1), true)]);
    let (a, b, c) = (fx.fresh(0), fx.fresh(1), fx.fresh(2));
    fx.fact(E, a, b, true);
    fx.fact(R, b, c, true);
    let ac = fx.atom(R, a, c);
    assert_eq!(fx.value(ac), Some(true));

    let mut fx = Fixture::new(props(|p| p.transitive = true));
    fx.clause(2, vec![rel(E, v(0), v(1), false), rel(R, v(0), v(1), true)]);
    let (x, y, z) = (fx.fresh(0), fx.fresh(1), fx.fresh(2));
    fx.fact(R, x, z, false);
    fx.fact(R, y, z, true);
    let xy = fx.atom(E, x, y);
    assert_eq!(fx.value(xy), Some(false));
}

/// A ground rule over an absent constant grounds nothing.
#[test]
fn absent_constant_grounds_nothing() {
    let mut fx = Fixture::new(RelationProps::default());
    fx.th.consts.push(Const {
        f: FuncId(55),
        rel: R,
        top: true,
    });
    fx.clause(1, vec![rel(R, v(0), CArg::Const(0), true)]);
    let (a, b) = (fx.fresh(0), fx.fresh(1));
    let ab = fx.atom(R, a, b);
    assert_eq!(fx.value(ab), None);
}
