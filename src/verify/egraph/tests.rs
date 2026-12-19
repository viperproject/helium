//! The e-graph and its rules on small graphs built by hand.

use std::sync::{Arc, RwLock};

use num::BigInt;

use super::symbols::{Role, Symbols};
use super::*;
use crate::dhash::HashMap;
use crate::verify::lang::RecipeId;
use crate::verify::quant::{Guard, QuantRecipe, RecipeTable};
use crate::verify::rewrite::{
    AxiomInst, AxiomPure, MAX_GENERATION, PreparedTerm, PreparedTrigger, TermHead,
};
use crate::vmir::{BinOp, CollKind, MemberId, SeqOp, SetOp, Val};

fn graph_of(roles: HashMap<FuncId, Role>, recipes: RecipeTable) -> EGraph {
    let symbols = Symbols::new(roles, Arc::new(RwLock::new(recipes)));
    EGraph::new(Arc::new(symbols), &[])
}

fn graph() -> EGraph {
    graph_of(HashMap::default(), RecipeTable::default())
}

/// `Unique` functions `10`, `11`, `12`; `20` is a plain nullary function.
fn unique_graph() -> EGraph {
    let roles = [10, 11, 12].map(|f| (FuncId(f), Role::Unique));
    graph_of(roles.into_iter().collect(), RecipeTable::default())
}

fn int(n: i64) -> Symbolic {
    Symbolic::Lit(Literal::Int(BigInt::from(n)))
}

fn app(f: usize, args: &[Id]) -> Symbolic {
    Symbolic::FuncApp(FuncId(f), Box::new([]), args.into())
}

fn bin(op: BinOp, l: Id, r: Id) -> Symbolic {
    Symbolic::Binary(op, [l, r])
}

fn fresh<const N: usize>(g: &mut EGraph) -> [Id; N] {
    let first = g.len() as u32;
    std::array::from_fn(|i| g.add(Symbolic::Fresh(first + i as u32)))
}

fn saturate(g: &mut EGraph) {
    g.saturate(Level::Full, None);
}

/// Adds `node` as if a generation-`at` instance built it.
fn add_at(g: &mut EGraph, at: u32, node: Symbolic) -> Id {
    let outer = std::mem::replace(&mut g.host.building, at);
    let id = g.add(node);
    g.host.building = outer;
    id
}

// ---- Congruence -------------------------------------------------------------------

/// Merging the arguments of two applications merges the applications, however
/// deep, and the host and egglog agree on the classes.
#[test]
fn congruence_closes_upwards() {
    let mut g = graph();
    let [a, b] = fresh(&mut g);
    let tower = |g: &mut EGraph, x: Id| (0..5).fold(x, |x, f| g.add(app(f, &[x])));
    let (ta, tb) = (tower(&mut g, a), tower(&mut g, b));
    g.rebuild();
    assert_ne!(g.find(ta), g.find(tb));
    g.union(a, b);
    g.rebuild();
    assert_eq!(g.find(ta), g.find(tb));
}

/// A term built twice is one term, before and after it reached the tables, and
/// when its arguments were merged since.
#[test]
fn building_a_term_again_finds_it() {
    let mut g = graph();
    let [a, b] = fresh(&mut g);
    let fa = g.add(app(0, &[a]));
    assert_eq!(g.add(app(0, &[a])), fa);
    g.rebuild();
    assert_eq!(g.add(app(0, &[a])), fa);
    g.union(a, b);
    g.rebuild();
    assert_eq!(g.add(app(0, &[b])), g.find(fa));
    assert_eq!(g.lookup(&app(0, &[b])), Some(g.find(fa)));
    assert_eq!(g.lookup(&app(1, &[b])), None);
}

/// A copy and its original go separate ways.
#[test]
fn a_copy_does_not_change_its_original() {
    let mut g = graph();
    let [a, b] = fresh(&mut g);
    let [fa, fb] = [a, b].map(|x| g.add(app(0, &[x])));
    g.rebuild();
    let mut copy = g.scratch_clone();
    copy.union(a, b);
    copy.rebuild();
    assert_eq!(copy.find(fa), copy.find(fb));
    g.rebuild();
    assert_ne!(g.find(fa), g.find(fb));
    let ours = g.add(app(1, &[a]));
    let theirs = copy.add(app(2, &[a]));
    g.rebuild();
    copy.rebuild();
    assert_eq!(g.term(ours), app(1, &[a]));
    assert_eq!(copy.term(theirs), app(2, &[a]));
}

// ---- Saturation bookkeeping ---------------------------------------------------------

/// A saturated graph is not saturated again until something is added to it, and
/// a run cut short by its goal does not count as one.
#[test]
fn saturation_is_remembered_until_the_graph_changes() {
    let mut g = graph();
    let [a, b] = fresh(&mut g);
    g.add(bin(BinOp::Eq, a, b));
    assert!(!g.is_settled(Level::Reduced));
    g.saturate(Level::Reduced, None);
    assert!(g.is_settled(Level::Reduced) && !g.is_settled(Level::Full));
    saturate(&mut g);
    assert!(g.is_settled(Level::Full));
    assert!(g.saturate(Level::Full, None).iterations.is_empty());

    // Through `rebuild`, which leaves nothing pending.
    g.union(a, b);
    g.rebuild();
    assert!(!g.is_settled(Level::Reduced));
    saturate(&mut g);
    g.add(app(0, &[a]));
    assert!(!g.is_settled(Level::Full));
    assert!(g.saturate(Level::Full, Some(TRUE)).stopped_early);
    assert!(!g.is_settled(Level::Full));
}

/// There is no limit on iterations: a chain of 2048 conjunctions, each the first
/// operand of the next, is taken apart to its seed, one level per iteration.
#[test]
fn a_long_reduction_runs_to_its_end() {
    let mut g = graph();
    let [seed] = fresh(&mut g);
    let conds: [Id; 2048] = fresh(&mut g);
    let all = conds
        .iter()
        .fold(seed, |x, &c| g.add(Symbolic::Ite([c, x, FALSE])));
    g.union(all, TRUE);
    saturate(&mut g);
    assert_eq!(g.truth(seed), Some(true));
}

/// Nor on rounds of instantiation: `forall x, y :: {e(x, y), true: m(x)} m(y)`
/// walks a path of 128 edges that are all there from the start.
#[test]
fn a_long_propagation_runs_to_its_end() {
    let (edge, mark) = (0, 1);
    let trigger = |f, args: &[usize], must_be| PreparedTrigger {
        term: func_term(f, args.iter().map(|&i| PreparedTerm::Bound(i)).collect()),
        must_be,
    };
    let (table, rid) = RecipeTable::of(QuantRecipe {
        n_caps: 0,
        bound: Box::new([Type::Int, Type::Int]),
        n_tys: 0,
        own_tys: vec![],
        groups: vec![vec![
            trigger(edge, &[0, 1], None),
            trigger(mark, &[0], Some(true)),
        ]],
        insts: vec![call(mark, &[1])],
        res: Val::Temp(2),
        guard: None,
    });
    let mut g = graph_of(HashMap::default(), table);
    let path: [Id; 129] = fresh(&mut g);
    let marks = path.map(|x| g.add(app(mark, &[x])));
    for pair in path.windows(2) {
        g.add(app(edge, pair));
    }
    g.union(marks[0], TRUE);
    state(&mut g, rid, Box::new([]));
    saturate(&mut g);
    assert_eq!(g.truth(marks[128]), Some(true));
}

/// Nor on terms: unrelated ones do not keep a conditional from reducing.
#[test]
fn a_large_graph_is_still_reduced() {
    let mut g = graph();
    let [c, x] = fresh(&mut g);
    for n in 0..100_001 {
        g.add(Symbolic::Fresh(1_000 + n));
    }
    let both = g.add(Symbolic::Ite([c, x, FALSE]));
    g.union(both, TRUE);
    saturate(&mut g);
    assert_eq!(g.truth(x), Some(true));
}

/// Keys are told apart exactly, leading zeros and lengths included.
#[test]
fn one_time_keys_are_exact() {
    let mut g = graph();
    let keys: [&[Id]; 4] = [
        &[Id(0), Id(0), Id(1), Id(0), Id(7)],
        &[Id(1), Id(0), Id(7)],
        &[Id(0)],
        &[],
    ];
    for key in keys {
        assert!(!g.host.was_done(key) && g.host.first_time(key));
    }
    for key in keys {
        assert!(g.host.was_done(key) && !g.host.first_time(key));
    }
}

// ---- Values ---------------------------------------------------------------------------

/// `==` between two different unique constants folds to `false`; between a
/// unique and a plain constant it does not.
#[test]
fn eq_of_distinct_unique_constants_folds_false() {
    let mut g = unique_graph();
    let [a, b, p] = [10, 11, 20].map(|f| g.add(app(f, &[])));
    let ab = g.add(bin(BinOp::Eq, a, b));
    let ap = g.add(bin(BinOp::Eq, a, p));
    g.rebuild();
    assert_eq!(g.truth(ab), Some(false));
    assert_eq!(g.truth(ap), None);
}

/// One generic unique function at two instantiations is two constants.
#[test]
fn instantiations_are_distinct_constants() {
    let mut g = unique_graph();
    let at =
        |g: &mut EGraph, t: Type| g.add(Symbolic::FuncApp(FuncId(10), Box::new([t]), Box::new([])));
    let int = at(&mut g, Type::Int);
    let boolean = at(&mut g, Type::Bool);
    assert_eq!(int, at(&mut g, Type::Int));
    let eq = g.add(bin(BinOp::Eq, int, boolean));
    g.rebuild();
    assert_eq!(g.truth(eq), Some(false));
}

/// Merging two different unique constants is a contradiction; merging one with
/// a plain constant or a literal is not.
#[test]
fn merging_distinct_unique_constants_is_inconsistent() {
    let mut g = unique_graph();
    let [a, b, p] = [10, 11, 20].map(|f| g.add(app(f, &[])));
    let five = g.add(int(5));
    g.union(a, p);
    g.union(a, five);
    g.rebuild();
    assert!(!g.is_inconsistent());
    assert_eq!(g.known(a), Some(Literal::Int(BigInt::from(5))));
    // Equal to 5 as well: the literal does not hide the unique constant.
    g.union(b, five);
    g.rebuild();
    assert!(g.is_inconsistent());
}

/// An `==` built before its operands became unique constants is folded once they
/// are.
#[test]
fn eq_refolds_when_operands_learn_unique_constants() {
    let mut g = unique_graph();
    let [x, y] = fresh(&mut g);
    let xy = g.add(bin(BinOp::Eq, x, y));
    g.rebuild();
    assert_eq!(g.truth(xy), None);
    let [a, b] = [10, 11].map(|f| g.add(app(f, &[])));
    g.union(x, a);
    g.union(y, b);
    g.rebuild();
    assert_eq!(g.truth(xy), Some(false));
    assert!(!g.is_inconsistent());
}

// ---- Structural rules --------------------------------------------------------------------

/// `a < b` being true makes `b < a` false, and says nothing about another pair
/// or another sort.
#[test]
fn lt_asymmetry_refutes_only_the_mirror() {
    let mut g = graph();
    let [a, b, c] = fresh(&mut g);
    let ab = g.add(bin(BinOp::LtI, a, b));
    let ba = g.add(bin(BinOp::LtI, b, a));
    let ca = g.add(bin(BinOp::LtI, c, a));
    let real = g.add(bin(BinOp::LtR, b, a));
    g.union(ab, TRUE);
    saturate(&mut g);
    assert_eq!(g.truth(ba), Some(false));
    assert_eq!(g.truth(ca), None);
    assert_eq!(g.truth(real), None);
}

/// From `f(a..) != f(b..)` the one open pair of arguments differs, wherever it is
/// and also if a second pair is only closed later. Two open pairs say nothing.
#[test]
fn contra_congruence_needs_exactly_one_open_pair() {
    let mut g = graph();
    let [a, b, c, d, e] = fresh(&mut g);
    let differ = |g: &mut EGraph, l: &[Id], r: &[Id]| {
        let [l, r] = [l, r].map(|args| g.add(app(0, args)));
        let eq = g.add(bin(BinOp::Eq, l, r));
        g.union(eq, FALSE);
    };
    let refuted = |g: &EGraph, l: Id, r: Id| {
        g.lookup(&bin(BinOp::Eq, l, r)).and_then(|eq| g.truth(eq)) == Some(false)
    };
    differ(&mut g, &[a, b, c], &[a, b, d]);
    differ(&mut g, &[a, b], &[d, e]);
    saturate(&mut g);
    assert!(refuted(&g, c, d), "the last argument differs");
    assert!(
        !refuted(&g, a, d) && !refuted(&g, b, e),
        "either may differ"
    );
    g.union(a, d);
    saturate(&mut g);
    assert!(refuted(&g, b, e), "the first pair is equal now");
    assert!(!g.is_inconsistent());
}

/// An `Option`-like ADT: `some(x)` is 0, `none` is 1, their testers 2 and 3, the
/// projection of `some` 4.
fn option_roles() -> HashMap<FuncId, Role> {
    let ctors: Arc<[FuncId]> = Arc::from([FuncId(0), FuncId(1)]);
    let adt = MemberId(0);
    let ctor = |fields: &[usize]| Role::Ctor {
        adt,
        projections: fields.iter().map(|&f| FuncId(f)).collect(),
    };
    let tester = |v: usize| Role::Tester {
        adt,
        ctor: ctors[v],
        ctors: Arc::clone(&ctors),
    };
    let roles = [
        (FuncId(0), ctor(&[4])),
        (FuncId(1), ctor(&[])),
        (FuncId(2), tester(0)),
        (FuncId(3), tester(1)),
        (FuncId(4), Role::Projection),
    ];
    roles.into_iter().collect()
}

fn option_graph() -> EGraph {
    graph_of(option_roles(), RecipeTable::default())
}

/// A value's last remaining variant is decided by refuting the others, both
/// testers false is a contradiction, and equal constructions have equal fields.
#[test]
fn testers_and_projections_of_an_adt() {
    let mut g = option_graph();
    let [o, x, y] = fresh(&mut g);
    let [is_some, is_none] = [2, 3].map(|f| g.add(app(f, &[o])));
    g.union(is_none, FALSE);
    saturate(&mut g);
    assert_eq!(g.truth(is_some), Some(true));

    let mut both = g.scratch_clone();
    both.union(is_some, FALSE);
    saturate(&mut both);
    assert!(both.is_inconsistent());

    let [sx, sy] = [x, y].map(|v| g.add(app(0, &[v])));
    g.union(sx, sy);
    saturate(&mut g);
    assert_eq!(g.find(x), g.find(y), "constructors are injective");
    let none = g.add(app(1, &[]));
    g.union(sx, none);
    saturate(&mut g);
    assert!(g.is_inconsistent(), "constructors are disjoint");
}

/// `(c ? some(x) : some(y)).0` is `c ? x : y`.
#[test]
fn projection_goes_through_conditionals() {
    let mut g = option_graph();
    let [c, x, y] = fresh(&mut g);
    let [sx, sy] = [x, y].map(|v| g.add(app(0, &[v])));
    let tower = g.add(Symbolic::Ite([c, sx, sy]));
    let field = g.add(app(4, &[tower]));
    g.saturate(Level::Reduced, None);
    let expected = g.add(Symbolic::Ite([c, x, y]));
    assert_eq!(g.find(field), g.find(expected));
}

// ---- Generations ----------------------------------------------------------------------

/// A term is created at least as deep as its children and as the instance
/// building it; a union keeps the shallower class's generation.
#[test]
fn generation_is_max_at_creation_and_min_at_union() {
    let mut g = graph();
    let [a] = fresh(&mut g);
    let fa = add_at(&mut g, 3, app(0, &[a]));
    assert_eq!(g.host.generation(fa), 3);
    // A rule outside any instance builds on the generation-3 term.
    let gfa = g.add(app(1, &[fa]));
    assert_eq!(g.host.generation(gfa), 3);
    g.union(gfa, a);
    g.rebuild();
    assert_eq!(g.host.generation(gfa), 0);
}

/// A literal a class folds to is new at the class's generation, so folding does
/// not hand the next instance a shallower binding than the terms it was folded
/// from. A child becoming shallower does not change its parent.
#[test]
fn folded_literal_inherits_its_class_generation() {
    let mut g = graph();
    let x = add_at(&mut g, 4, Symbolic::Fresh(0));
    let one = g.add(int(1));
    let sum = add_at(&mut g, 4, bin(BinOp::AddI, x, one));
    let five = g.add(int(5));
    g.union(x, five);
    g.rebuild();
    assert_eq!(g.host.generation(x), 0);
    let six = g.lookup(&int(6)).expect("folded");
    assert_eq!(six, g.find(sum));
    assert_eq!(g.host.generation(six), 4);
}

// ---- Quantifiers --------------------------------------------------------------------------

fn func_term(func: usize, args: Vec<PreparedTerm>) -> PreparedTerm {
    PreparedTerm::App {
        head: TermHead::Func {
            func: FuncId(func),
            type_args: Box::new([]),
        },
        args,
    }
}

fn call(func: usize, args: &[usize]) -> AxiomInst {
    AxiomInst::Val(AxiomPure::App {
        func: FuncId(func),
        type_args: vec![],
        args: args.iter().map(|&a| Val::Temp(a)).collect(),
    })
}

/// A graph that holds the quantifier `forall <bound> :: <groups> { insts; true }`,
/// with type parameters `tys`.
fn quantified(
    bound: Box<[Type]>,
    tys: Box<[Type]>,
    groups: Vec<Vec<PreparedTrigger>>,
    insts: Vec<AxiomInst>,
) -> EGraph {
    let (table, rid) = RecipeTable::of(QuantRecipe {
        n_caps: 0,
        bound,
        n_tys: tys.len(),
        own_tys: (0..tys.len()).collect(),
        groups,
        insts,
        res: Val::Literal(Literal::Bool(true)),
        guard: None,
    });
    let mut g = graph_of(HashMap::default(), table);
    state(&mut g, rid, tys);
    g
}

fn state(g: &mut EGraph, rid: RecipeId, tys: Box<[Type]>) {
    let q = g.add(Symbolic::Forall(rid, tys, Box::new([])));
    g.union(q, TRUE);
}

const MARK: usize = 9;

fn marked(g: &EGraph, x: Id) -> bool {
    g.lookup(&app(MARK, &[x])).is_some()
}

/// `forall xs :: <group> mark(x0)`; a term of the group is `(func, binders,
/// must_be)`.
fn marking(n: usize, group: &[(usize, &[usize], Option<bool>)]) -> EGraph {
    let group = group
        .iter()
        .map(|&(func, args, must_be)| PreparedTrigger {
            term: func_term(func, args.iter().map(|&i| PreparedTerm::Bound(i)).collect()),
            must_be,
        })
        .collect();
    let bound = vec![Type::Int; n].into();
    quantified(bound, Box::new([]), vec![group], vec![call(MARK, &[0])])
}

/// `forall x :: {true: p(x)} mark(x)` over `p(a)` unknown, `p(b)` false and
/// `p(c)` true: only `c` is instantiated. Once `p(a)` becomes true, `a` is too.
#[test]
fn true_trigger_matches_only_true_applications() {
    let mut g = marking(1, &[(0, &[0], Some(true))]);
    let [a, b, c] = fresh(&mut g);
    let [pa, pb, pc] = [a, b, c].map(|x| g.add(app(0, &[x])));
    g.union(pb, FALSE);
    g.union(pc, TRUE);
    saturate(&mut g);
    assert!(marked(&g, c), "a true application matches");
    assert!(!marked(&g, a), "an unknown application does not match");
    assert!(!marked(&g, b), "a false application does not match");
    g.union(pa, TRUE);
    saturate(&mut g);
    assert!(marked(&g, a), "matched once it is known true");
    assert!(!marked(&g, b));
}

/// `forall x :: {false: p(x)} mark(x)`, the mirror image: only an application
/// known `false` matches, and an unknown one does once it is.
#[test]
fn false_trigger_matches_only_false_applications() {
    let mut g = marking(1, &[(0, &[0], Some(false))]);
    let [a, b, c] = fresh(&mut g);
    let [pa, pb, pc] = [a, b, c].map(|x| g.add(app(0, &[x])));
    g.union(pb, FALSE);
    g.union(pc, TRUE);
    saturate(&mut g);
    assert!(marked(&g, b), "a false application matches");
    assert!(!marked(&g, a), "an unknown application does not match");
    assert!(!marked(&g, c), "a true application does not match");
    g.union(pa, FALSE);
    saturate(&mut g);
    assert!(marked(&g, a), "matched once it is known false");
    assert!(!marked(&g, c));
}

/// The same quantifier with an ordinary trigger matches every application.
#[test]
fn ordinary_trigger_matches_every_application() {
    let mut g = marking(1, &[(0, &[0], None)]);
    let [a, b] = fresh(&mut g);
    let [_, pb] = [a, b].map(|x| g.add(app(0, &[x])));
    g.union(pb, FALSE);
    saturate(&mut g);
    assert!(marked(&g, a) && marked(&g, b));
}

/// `forall x, y :: {r(x, y), true: p(y)} mark(x)` binds `x` only for a `y` whose
/// `p(y)` holds.
#[test]
fn true_trigger_in_a_multi_pattern() {
    let mut g = marking(2, &[(0, &[0, 1], None), (1, &[1], Some(true))]);
    let [x1, x2, y1, y2] = fresh(&mut g);
    g.add(app(0, &[x1, y1]));
    g.add(app(0, &[x2, y2]));
    let [py1, _] = [y1, y2].map(|y| g.add(app(1, &[y])));
    g.union(py1, TRUE);
    saturate(&mut g);
    assert!(marked(&g, x1), "`r(x1, y1)` with `p(y1)` true");
    assert!(!marked(&g, x2), "`p(y2)` is not known");
}

/// Many applications in one class are still one match each: `f(x)` triggers at
/// every argument, not once per class.
#[test]
fn every_application_of_a_merged_class_is_matched() {
    let mut g = marking(1, &[(0, &[0], None)]);
    let xs: [Id; 50] = fresh(&mut g);
    let apps = xs.map(|x| g.add(app(0, &[x])));
    for &a in &apps[1..] {
        g.union(apps[0], a);
    }
    saturate(&mut g);
    assert!(xs.iter().all(|&x| marked(&g, x)));
}

/// An instance is built behind its quantifier, so one that does not hold states
/// nothing.
#[test]
fn an_unproven_quantifier_states_nothing() {
    let trigger = PreparedTrigger::any(func_term(0, vec![PreparedTerm::Bound(0)]));
    let (table, rid) = RecipeTable::of(QuantRecipe {
        n_caps: 0,
        bound: Box::new([Type::Int]),
        n_tys: 0,
        own_tys: vec![],
        groups: vec![vec![trigger]],
        insts: vec![call(1, &[0])],
        res: Val::Temp(1),
        guard: None,
    });
    let mut g = graph_of(HashMap::default(), table);
    let [a] = fresh(&mut g);
    g.add(app(0, &[a]));
    let q = g.add(Symbolic::Forall(rid, Box::new([]), Box::new([])));
    saturate(&mut g);
    let pa = g.lookup(&app(1, &[a])).expect("the instance is built");
    assert_eq!(g.truth(pa), None);
    g.union(q, TRUE);
    saturate(&mut g);
    assert_eq!(g.truth(pa), Some(true));
}

/// A collection trigger names its kind through its operation (or, for a
/// literal, its `CollKind`): a set trigger matches the set terms only, never the
/// sequence term of the same shape, and fixes the open element type from the
/// term it matched.
#[test]
fn collection_trigger_matches_its_own_kind_only() {
    let mark = AxiomInst::Val(AxiomPure::App {
        func: FuncId(MARK),
        type_args: vec![Type::Generic(0)],
        args: vec![Val::Temp(0)],
    });
    let contains = PreparedTerm::App {
        head: TermHead::Coll(Box::new([Type::Generic(0)]), SetOp::Contains.into()),
        args: vec![PreparedTerm::Bound(0), PreparedTerm::Bound(1)],
    };
    let mut g = quantified(
        Box::new([Type::set(Type::Generic(0)), Type::Generic(0)]),
        Box::new([Type::Generic(0)]),
        vec![vec![PreparedTrigger::any(contains)]],
        vec![mark],
    );
    let [seq, ints, bools, x] = fresh(&mut g);
    let contains = |g: &mut EGraph, t: Type, op: crate::vmir::CollOp, s: Id| {
        g.add(Symbolic::Coll(Box::new([t]), op, Box::new([s, x])))
    };
    contains(&mut g, Type::Int, SeqOp::Contains.into(), seq);
    contains(&mut g, Type::Int, SetOp::Contains.into(), ints);
    contains(&mut g, Type::Bool, SetOp::Contains.into(), bools);
    g.add(Symbolic::CollLit(CollKind::Seq, Box::new(Type::Int), x));
    saturate(&mut g);
    let marked = |t: Type, s: Id| {
        let mark = Symbolic::FuncApp(FuncId(MARK), Box::new([t]), Box::new([s]));
        g.lookup(&mark).is_some()
    };
    assert!(marked(Type::Int, ints) && marked(Type::Bool, bools));
    assert!(!marked(Type::Bool, ints) && !marked(Type::Int, bools));
    assert!(!marked(Type::Int, seq));
}

/// `forall x :: {f(x)} f(g(x))` from `f(a)`: the instance at `x = g^k(a)` has
/// generation `k + 1`, so the chain stops with `g^B(a)` built
/// (`B = MAX_GENERATION`) and its instance deferred, at a fixpoint. The deferred
/// instance is not forgotten: once a generation-0 term is congruent to the one
/// matched, it is built.
#[test]
fn deferred_instance_is_built_once_its_match_becomes_shallow() {
    let trigger = PreparedTrigger::any(func_term(0, vec![PreparedTerm::Bound(0)]));
    let mut g = quantified(
        Box::new([Type::Int]),
        Box::new([]),
        vec![vec![trigger]],
        vec![call(1, &[0]), call(0, &[1])],
    );
    let [a] = fresh(&mut g);
    g.add(app(0, &[a]));
    saturate(&mut g);
    let mut deep = a;
    for _ in 0..MAX_GENERATION {
        deep = g.lookup(&app(1, &[deep])).expect("within the bound");
    }
    assert_eq!(g.host.generation(deep), MAX_GENERATION);
    assert_eq!(
        g.lookup(&app(1, &[deep])),
        None,
        "one past the bound is deferred"
    );
    // The program's own `f(b)`, with `b == g^B(a)`: congruence makes the whole
    // trigger match generation 0.
    let [named] = fresh(&mut g);
    g.add(app(0, &[named]));
    g.union(deep, named);
    saturate(&mut g);
    assert!(g.lookup(&app(1, &[deep])).is_some());
}

/// `forall x :: {f(x)} g(x)` at a deep `f(a)`: the instance is one deeper than
/// the term it matched, whatever that term is equal to, as `tag(A(x)) == 1` is
/// to a literal of the program. Were it the class that counts, a chain of
/// instances through such terms would get its steps for free.
#[test]
fn a_union_does_not_make_the_matched_term_shallower() {
    let trigger = PreparedTrigger::any(func_term(0, vec![PreparedTerm::Bound(0)]));
    let mut g = quantified(
        Box::new([Type::Int]),
        Box::new([]),
        vec![vec![trigger]],
        vec![call(1, &[0])],
    );
    let [a] = fresh(&mut g);
    let one = g.add(int(1));
    let fa = add_at(&mut g, 5, app(0, &[a]));
    g.union(fa, one);
    saturate(&mut g);
    assert_eq!(g.host.generation(fa), 0);
    let ga = g.lookup(&app(1, &[a])).expect("instantiated");
    assert_eq!(g.host.generation(ga), 6);
}

/// A quantifier that reaches the graph after the terms it matches is
/// instantiated at them all the same.
#[test]
fn a_late_quantifier_matches_earlier_terms() {
    let trigger = PreparedTrigger::any(func_term(0, vec![PreparedTerm::Bound(0)]));
    let (table, rid) = RecipeTable::of(QuantRecipe {
        n_caps: 0,
        bound: Box::new([Type::Int]),
        n_tys: 0,
        own_tys: vec![],
        groups: vec![vec![trigger]],
        insts: vec![call(MARK, &[0])],
        res: Val::Literal(Literal::Bool(true)),
        guard: None,
    });
    let mut g = graph_of(HashMap::default(), table);
    let [a] = fresh(&mut g);
    g.add(app(0, &[a]));
    saturate(&mut g);
    assert!(!marked(&g, a));
    state(&mut g, rid, Box::new([]));
    saturate(&mut g);
    assert!(marked(&g, a));
}

/// `forall x :: {x.isSome} mark(x)`: a tester its argument decides is there to
/// match, whatever the verdict; without the tester there is nothing to match.
#[test]
fn a_decided_tester_is_matched() {
    for (variant, args) in [(0, 1), (1, 0)] {
        let trigger = PreparedTrigger::any(func_term(2, vec![PreparedTerm::Bound(0)]));
        let (table, rid) = RecipeTable::of(QuantRecipe {
            n_caps: 0,
            bound: Box::new([Type::Int]),
            n_tys: 0,
            own_tys: vec![],
            groups: vec![vec![trigger]],
            insts: vec![call(MARK, &[0])],
            res: Val::Literal(Literal::Bool(true)),
            guard: None,
        });
        let mut g = graph_of(option_roles(), table);
        state(&mut g, rid, Box::new([]));
        let field: [Id; 1] = fresh(&mut g);
        let x = g.add(app(variant, &field[..args]));
        saturate(&mut g);
        assert!(!marked(&g, x));
        let test = g.add(app(2, &[x]));
        assert_eq!(g.truth(test), Some(variant == 0));
        saturate(&mut g);
        assert!(marked(&g, x));
    }
}

/// `forall x :: {f(h(x))} mark(x)` matches once `y` of `f(y)` is merged with
/// `h(a)`, whichever of the two classes survives.
#[test]
fn a_union_completes_a_nested_trigger() {
    for flip in [false, true] {
        let inner = func_term(1, vec![PreparedTerm::Bound(0)]);
        let trigger = PreparedTrigger::any(func_term(0, vec![inner]));
        let mut g = quantified(
            Box::new([Type::Int]),
            Box::new([]),
            vec![vec![trigger]],
            vec![call(MARK, &[0])],
        );
        let [a] = fresh(&mut g);
        // The class of the term built first survives.
        let (y, ha) = if flip {
            let ha = g.add(app(1, &[a]));
            let [y] = fresh(&mut g);
            (y, ha)
        } else {
            let [y] = fresh(&mut g);
            (y, g.add(app(1, &[a])))
        };
        g.add(app(0, &[y]));
        saturate(&mut g);
        assert!(!marked(&g, a));
        g.union(y, ha);
        saturate(&mut g);
        assert!(marked(&g, a));
    }
}

/// `{f(x), h(x)}` matches once the arguments of `f(a)` and `h(b)` are merged.
#[test]
fn a_union_joins_a_shared_binder() {
    let mut g = marking(1, &[(0, &[0], None), (1, &[0], None)]);
    let [a, b] = fresh(&mut g);
    g.add(app(0, &[a]));
    g.add(app(1, &[b]));
    saturate(&mut g);
    assert!(!marked(&g, a));
    g.union(a, b);
    saturate(&mut g);
    assert!(marked(&g, a));
}

/// `{f(c, 0, x)}` with a capture `c` matches `f(d, k, x)` once `c == d` and `k ==
/// 0`, and not before both.
#[test]
fn unions_complete_a_capture_and_a_literal() {
    let args = vec![
        PreparedTerm::Capture(0),
        PreparedTerm::Lit(Literal::Int(BigInt::from(0))),
        PreparedTerm::Bound(0),
    ];
    let (table, rid) = RecipeTable::of(QuantRecipe {
        n_caps: 1,
        bound: Box::new([Type::Int]),
        n_tys: 0,
        own_tys: vec![],
        groups: vec![vec![PreparedTrigger::any(func_term(0, args))]],
        insts: vec![call(MARK, &[1])],
        res: Val::Literal(Literal::Bool(true)),
        guard: None,
    });
    let mut g = graph_of(HashMap::default(), table);
    let [c, d, k, x] = fresh(&mut g);
    g.add(app(0, &[d, k, x]));
    let q = g.add(Symbolic::Forall(rid, Box::new([]), Box::new([c])));
    g.union(q, TRUE);
    saturate(&mut g);
    assert!(!marked(&g, x));
    g.union(c, d);
    saturate(&mut g);
    assert!(!marked(&g, x));
    let zero = g.add(int(0));
    g.union(k, zero);
    saturate(&mut g);
    assert!(marked(&g, x));
}

/// `forall x :: {f(x)} p(x) && x == 0 ==> mark(x)`, waiting for both conjuncts: a
/// match is tried again when a term its guard missed is built, when one is merged
/// with `true`, and when a binder only gains a value.
#[test]
fn a_waiting_guard_wakes() {
    let zero = Val::Literal(Literal::Int(BigInt::from(0)));
    let (table, rid) = RecipeTable::of(QuantRecipe {
        n_caps: 0,
        bound: Box::new([Type::Int]),
        n_tys: 0,
        own_tys: vec![],
        groups: vec![vec![PreparedTrigger::any(func_term(
            0,
            vec![PreparedTerm::Bound(0)],
        ))]],
        insts: vec![call(MARK, &[0])],
        res: Val::Literal(Literal::Bool(true)),
        guard: Some(Guard {
            insts: vec![
                call(1, &[0]),
                AxiomInst::Val(AxiomPure::Binary(BinOp::Eq, Val::Temp(0), zero)),
            ],
            conds: vec![Val::Temp(1), Val::Temp(2)],
        }),
    });
    let mut g = graph_of(HashMap::default(), table);
    let [a] = fresh(&mut g);
    g.add(app(0, &[a]));
    state(&mut g, rid, Box::new([]));
    saturate(&mut g);
    assert!(!marked(&g, a));
    let pa = g.add(app(1, &[a]));
    saturate(&mut g);
    assert!(!marked(&g, a), "`p(a)` is there but not known");
    g.union(pa, TRUE);
    saturate(&mut g);
    assert!(!marked(&g, a), "`a == 0` is not known");
    let zero = g.add(int(0));
    g.union(a, zero);
    saturate(&mut g);
    assert!(marked(&g, a));
}

/// `forall x :: {f(x)} a ==> mark(x)`, where the steps `antecedent` compute
/// `a` at `x` as their one value, temp `1`.
fn implication(antecedent: Vec<AxiomInst>) -> EGraph {
    let mut insts = antecedent;
    insts.push(call(MARK, &[0]));
    insts.push(AxiomInst::Val(AxiomPure::Ternary(
        Val::Temp(1),
        Val::Temp(2),
        Val::Literal(Literal::Bool(true)),
    )));
    let (table, rid) = RecipeTable::of(QuantRecipe {
        n_caps: 0,
        bound: Box::new([Type::Int]),
        n_tys: 0,
        own_tys: vec![],
        groups: vec![vec![PreparedTrigger::any(func_term(
            0,
            vec![PreparedTerm::Bound(0)],
        ))]],
        insts,
        res: Val::Temp(3),
        guard: None,
    });
    let mut g = graph_of(HashMap::default(), table);
    state(&mut g, rid, Box::new([]));
    g
}

/// `forall x :: {f(x)} p(x) ==> mark(x)`: a match builds the antecedent `p(a)`,
/// for other rules to decide, and the consequent's terms only once it holds.
#[test]
fn an_implication_builds_its_consequent_once_the_antecedent_holds() {
    let mut g = implication(vec![call(1, &[0])]);
    let [a] = fresh(&mut g);
    g.add(app(0, &[a]));
    saturate(&mut g);
    let pa = g.lookup(&app(1, &[a])).expect("the antecedent is built");
    assert!(!marked(&g, a));
    g.union(pa, TRUE);
    saturate(&mut g);
    assert!(marked(&g, a));
}

/// `forall x :: {f(x)} x == 0 ==> mark(x)` at `x = 1`: an instance whose
/// antecedent is false builds nothing of its consequent.
#[test]
fn a_refuted_antecedent_builds_no_consequent() {
    let zero = Val::Literal(Literal::Int(BigInt::from(0)));
    let mut g = implication(vec![AxiomInst::Val(AxiomPure::Binary(
        BinOp::Eq,
        Val::Temp(0),
        zero,
    ))]);
    let one = g.add(int(1));
    g.add(app(0, &[one]));
    saturate(&mut g);
    assert!(!marked(&g, one));
}

/// `forall x :: {f(x)} !p(x)` is `ite(p(x), false, true)` but no implication:
/// it has no consequent to defer, and states `!p(a)` at once.
#[test]
fn a_negation_is_not_deferred() {
    let (table, rid) = RecipeTable::of(QuantRecipe {
        n_caps: 0,
        bound: Box::new([Type::Int]),
        n_tys: 0,
        own_tys: vec![],
        groups: vec![vec![PreparedTrigger::any(func_term(
            0,
            vec![PreparedTerm::Bound(0)],
        ))]],
        insts: vec![
            call(1, &[0]),
            AxiomInst::Val(AxiomPure::Ternary(
                Val::Temp(1),
                Val::Literal(Literal::Bool(false)),
                Val::Literal(Literal::Bool(true)),
            )),
        ],
        res: Val::Temp(2),
        guard: None,
    });
    let mut g = graph_of(HashMap::default(), table);
    state(&mut g, rid, Box::new([]));
    let [a] = fresh(&mut g);
    g.add(app(0, &[a]));
    saturate(&mut g);
    let pa = g.lookup(&app(1, &[a])).expect("the body is built");
    assert_eq!(g.truth(pa), Some(false));
}

/// A graph that dies with its question builds what an instance deferred once
/// released, and then reasons back from the consequent: `p(a) ==> mark(a)`
/// with `mark(a)` false refutes `p(a)`.
#[test]
fn released_antecedents_reason_back_from_the_consequent() {
    let mut g = implication(vec![call(1, &[0])]);
    let [a] = fresh(&mut g);
    g.add(app(0, &[a]));
    saturate(&mut g);
    let pa = g.lookup(&app(1, &[a])).expect("the antecedent is built");
    let mut probe = g.scratch_clone();
    let ma = probe.add(app(MARK, &[a]));
    probe.union(ma, FALSE);
    saturate(&mut probe);
    assert_eq!(probe.truth(pa), None);
    assert!(probe.release_antecedents());
    saturate(&mut probe);
    assert_eq!(probe.truth(pa), Some(false));
}

/// What waits belongs to one graph, not to the program: a branch that assumes
/// the guard builds the instance, and the graph it was copied from neither has it
/// nor forgets that it waits.
#[test]
fn a_branch_wakes_a_waiting_guard_for_itself_only() {
    let (table, rid) = RecipeTable::of(QuantRecipe {
        n_caps: 0,
        bound: Box::new([Type::Int]),
        n_tys: 0,
        own_tys: vec![],
        groups: vec![vec![PreparedTrigger::any(func_term(
            0,
            vec![PreparedTerm::Bound(0)],
        ))]],
        insts: vec![call(MARK, &[0])],
        res: Val::Literal(Literal::Bool(true)),
        guard: Some(Guard {
            insts: vec![call(1, &[0])],
            conds: vec![Val::Temp(1)],
        }),
    });
    let mut parent = graph_of(HashMap::default(), table);
    let [a] = fresh(&mut parent);
    parent.add(app(0, &[a]));
    let pa = parent.add(app(1, &[a]));
    state(&mut parent, rid, Box::new([]));
    saturate(&mut parent);

    let mut branch = parent.scratch_clone();
    branch.union(pa, TRUE);
    saturate(&mut branch);
    assert!(marked(&branch, a));
    saturate(&mut parent);
    assert!(!marked(&parent, a), "`p(a)` is only assumed in the branch");

    parent.union(pa, TRUE);
    saturate(&mut parent);
    assert!(marked(&parent, a), "the match still waited here");
}
