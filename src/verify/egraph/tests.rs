//! The e-graph and its rules on small graphs built by hand.

use std::sync::{Arc, Mutex};

use num::{BigInt, BigRational};

use super::symbols::{Role, Symbols};
use super::*;
use crate::dhash::{HashMap, HashSet};
use crate::verify::egraph::generation::{GenerationId, TriggerSet};
use crate::verify::lang::RecipeId;
use crate::verify::quant::{Guard, QuantRecipe, RecipeTable};
use crate::verify::rewrite::{
    AxiomInst, AxiomPure, MAX_GENERATION, PreparedTerm, PreparedTrigger, TermHead,
};
use crate::vmir::{BinOp, CollKind, MemberId, SeqOp, SetOp, Val};

fn graph_of(roles: HashMap<FuncId, Role>, recipes: RecipeTable) -> EGraph<'static> {
    let symbols = Symbols::new(roles);
    (0..recipes.len()).for_each(|i| symbols.add_recipe(&recipes, RecipeId(i)));
    EGraph::new(Arc::new(symbols), &[])
}

pub(crate) fn graph() -> EGraph<'static> {
    graph_of(HashMap::default(), RecipeTable::default())
}

/// `Unique` functions `10`, `11`, `12`; `20` is a plain nullary function.
fn unique_graph() -> EGraph<'static> {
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

pub(crate) fn fresh<const N: usize>(g: &mut EGraph) -> [Id; N] {
    let first = g.len() as u32;
    std::array::from_fn(|i| g.add(Symbolic::Fresh(first + i as u32)))
}

fn saturate(g: &mut EGraph) {
    g.saturate(Level::Full);
}

/// Adds `node` as if an instance `depth` deep built it, of a quantifier that is
/// not in the graph.
fn add_at(g: &mut EGraph, depth: u32, node: Symbolic) -> Id {
    let elsewhere = TriggerSet {
        recipe: RecipeId(usize::MAX),
        group: 0,
    };
    let symbols = g.host.symbols();
    let at = (0..depth).fold(GenerationId::INPUT, |at, _| {
        symbols.instance_generation(at, Some(elsewhere))
    });
    let outer = std::mem::replace(&mut g.host.building, at);
    let id = g.add(node);
    g.host.building = outer;
    id
}

/// How many instances deep the class of `id` is.
fn depth(g: &EGraph, id: Id) -> u32 {
    g.host.symbols().generation_depth(g.host.generation(id))
}

// ---- Congruence -------------------------------------------------------------------

/// Merging the arguments of two applications merges the applications, however
/// deep.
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

/// A term built twice is one term, before and after it became a row, and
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

/// What is done to a lent graph is not done to its owner, and the owner's terms and unions
/// are found through the loan.
#[test]
fn a_lent_graph_does_not_change_its_owner() {
    let mut g = graph();
    let [a, b, c] = fresh(&mut g);
    let [fa, fb] = [a, b].map(|x| g.add(app(0, &[x])));
    g.union(a, c);
    g.rebuild();

    let mut lent = g.lend();
    assert!(lent.is_lent());
    assert_eq!(lent.lookup(&app(0, &[c])), Some(g.find(fa)));
    assert_eq!(lent.lookup(&app(0, &[b])), Some(fb));
    lent.union(a, b);
    let new = lent.add(app(1, &[a]));
    lent.rebuild();
    assert!(!lent.is_lent());
    assert_eq!(lent.find(fa), lent.find(fb));
    assert_eq!(lent.lookup(&app(1, &[b])), Some(lent.find(new)));

    g.rebuild();
    assert_ne!(g.find(fa), g.find(fb));
    assert_eq!(g.lookup(&app(1, &[a])), None);
}

/// Terms are kept beside the rows at first, and fresh values never become one.
#[test]
fn a_lent_graph_is_lent_until_it_writes() {
    let mut g = graph();
    let [a] = fresh(&mut g);
    g.rebuild();

    let mut lent = g.lend();
    fresh::<1>(&mut lent);
    lent.rebuild();
    lent.add(app(0, &[a]));
    assert!(lent.is_lent());
    lent.rebuild();
    assert!(!lent.is_lent());
}

// ---- Matching -------------------------------------------------------------------------

/// A rule finds the matches that there are, no matter in which order the rows that make
/// them up appeared, became one, or were changed by a union: random rules, some of them
/// installed late, over random terms and unions, against trying every combination of rows.
#[test]
fn a_rule_finds_what_trying_all_rows_finds() {
    const HEADS: usize = 3;
    /// The variables of a rule: some for classes, some for heads, and one per atom for its
    /// types and one for its generation.
    const CLASSES: usize = 4;
    const ATOMS: usize = 3;
    type Found = Arc<Mutex<Vec<Vec<Id>>>>;
    struct Pattern {
        /// Per atom the variables of its columns, and the head if it is known.
        atoms: Vec<(Vec<usize>, Option<u32>)>,
        /// The variables that the rule's effect uses.
        shown: Vec<bool>,
        found: Found,
    }
    let vars = CLASSES + 1 + 2 * ATOMS;
    let generation = |var: usize| var > CLASSES + ATOMS;

    let mut pick = random_numbers();
    let mut compared = 0;
    for seed in 0..200 {
        let mut g = graph();
        let mut terms = fresh::<4>(&mut g).to_vec();
        for f in 0..HEADS {
            terms.push(g.add(app(f, &[terms[f]])));
            terms.push(g.add(app(f, &[terms[f], terms[f + 1]])));
        }
        g.rebuild();
        let mut patterns: Vec<Pattern> = Vec::new();
        for step in 0..25 {
            if step % 6 == 0 {
                let atoms = 1 + pick(ATOMS);
                let atoms = (0..atoms).map(|at| {
                    let arity = 1 + pick(2);
                    let rows = g.rows.rows_of(Table::App(arity));
                    let head = (pick(3) > 0).then(|| rows[pick(rows.len())][0]);
                    let mut columns = vec![CLASSES, CLASSES + 1 + at];
                    columns.extend((0..=arity).map(|_| pick(CLASSES)));
                    columns.push(CLASSES + 1 + ATOMS + at);
                    (columns, head)
                });
                let atoms: Vec<_> = atoms.collect();
                let shown: Vec<bool> = (0..vars).map(|_| pick(3) > 0).collect();
                let found = Found::default();
                let record = Arc::clone(&found);
                let action = (g.rows.to_mut())
                    .add_action(move |_, words| record.lock().unwrap().push(words.to_vec()));
                g.rule(Phase::Simplify, "recorded", |r| {
                    let all: Vec<Term> = (0..vars).map(|_| r.class()).collect();
                    let mut used = Vec::new();
                    for (columns, head) in &atoms {
                        let mut row: Vec<Term> = columns.iter().map(|&v| all[v]).collect();
                        used.extend(columns[1..].iter().map(|&v| all[v]));
                        match head {
                            Some(head) => row[0] = r.sym(*head),
                            None => used.push(all[CLASSES]),
                        }
                        let [class, generation] = row.split_off(row.len() - 2)[..] else {
                            unreachable!()
                        };
                        r.application(row, class, generation);
                    }
                    // The others are zero.
                    let args: Vec<Term> = (all.iter().zip(&shown))
                        .map(|(v, shown)| {
                            if *shown && used.contains(v) {
                                *v
                            } else {
                                r.sym(0)
                            }
                        })
                        .collect();
                    r.run(action, &args);
                });
                patterns.push(Pattern {
                    atoms,
                    shown,
                    found,
                });
            }
            for _ in 0..1 + pick(3) {
                let [a, b] = [0; 2].map(|_| terms[pick(terms.len())]);
                let f = pick(HEADS);
                match pick(5) {
                    0 => {
                        g.union(a, b);
                    }
                    1 | 2 => terms.push(add_at(&mut g, pick(3) as u32, app(f, &[a]))),
                    _ => terms.push(add_at(&mut g, pick(3) as u32, app(f, &[a, b]))),
                }
            }
            saturate(&mut g);
            g.rows.check(&g.host);

            let rows = [1, 2].map(|n| g.rows.rows_of(Table::App(n)));
            for pattern in &patterns {
                let mut all: Vec<Vec<Option<u32>>> = vec![vec![None; vars]];
                for (columns, head) in &pattern.atoms {
                    let of_table = &rows[columns.len() - 5];
                    let mut more = Vec::new();
                    for (bound, row) in
                        (all.iter()).flat_map(|b| of_table.iter().map(move |row| (b, row)))
                    {
                        let mut bound = bound.clone();
                        let fits =
                            columns
                                .iter()
                                .zip(row)
                                .enumerate()
                                .all(|(at, (&v, &w))| match head {
                                    Some(head) if at == 0 => *head == w,
                                    _ => *bound[v].get_or_insert(w) == w,
                                });
                        if fits {
                            more.push(bound);
                        }
                    }
                    all = more;
                }
                let tried: HashSet<Vec<u32>> = (all.into_iter())
                    .map(|m| {
                        let shown =
                            |(w, &shown): (Option<u32>, _)| w.filter(|_| shown).unwrap_or(0);
                        m.into_iter().zip(&pattern.shown).map(shown).collect()
                    })
                    .collect();
                // The classes of the match as they are now.
                let found: HashSet<Vec<u32>> = (pattern.found.lock().unwrap().iter())
                    .map(|m| {
                        let now =
                            |(v, &w): (usize, &Id)| if v < CLASSES { g.find(w).0 } else { w.0 };
                        m.iter().enumerate().map(now).collect()
                    })
                    .collect();
                let at = format!("graph {seed}, step {step}, {:?}", pattern.atoms);
                assert!(tried.is_subset(&found), "missed a match: {at}");
                // A generation may have been lowered since it was in a match.
                let without = |all: &HashSet<Vec<u32>>| -> HashSet<Vec<u32>> {
                    let keep = |m: &Vec<u32>| {
                        let of = |(v, &w)| if generation(v) { 0 } else { w };
                        m.iter().enumerate().map(of).collect()
                    };
                    all.iter().map(keep).collect()
                };
                assert!(without(&found) == without(&tried), "not a match: {at}");
                compared += tried.len();
            }
        }
    }
    assert!(compared > 20_000, "hardly a match in {compared}");
}

// ---- Folding --------------------------------------------------------------------------

/// What [`Host::fold`] finds before any row is written.
fn fold(g: &mut EGraph) {
    let Builder { host, rows } = g.builder();
    host.fold(&rows);
}

/// A nest of `ite`s folds at once, also where every level has to wait for the one
/// inside it: `ite(c, y, x)` is `x` once `y` is, whatever `c` is.
#[test]
fn a_nest_folds_at_once() {
    let mut g = graph();
    let [x, y] = fresh(&mut g);
    let nest = (0..100).fold(y, |inner, _| {
        let [c] = fresh(&mut g);
        g.add(Symbolic::Ite([c, inner, x]))
    });
    g.rebuild();
    g.union(x, y);
    fold(&mut g);
    assert_eq!(g.find(nest), g.find(x));
}

/// A sum over an unknown is a number once the unknown is one, also through a
/// conversion, and whichever of the two classes that merge learns the number.
#[test]
fn a_sum_folds_once_its_parts_are_numbers() {
    for number_first in [false, true] {
        let mut g = graph();
        if number_first {
            g.add(int(5));
        }
        let [x] = fresh(&mut g);
        let one = g.add(int(1));
        let sum = (0..100).fold(x, |sum, _| g.add(bin(BinOp::AddI, sum, one)));
        let real = g.add(Symbolic::RealCast(sum));
        g.rebuild();
        let five = g.add(int(5));
        g.union(x, five);
        fold(&mut g);
        assert_eq!(g.known(sum), Some(Literal::Int(105.into())));
        assert_eq!(
            g.known(real),
            Some(Literal::Real(BigRational::from_integer(105.into())))
        );
    }
}

/// `b == y` is `!b` once `y` is false.
#[test]
fn an_equality_with_false_folds_to_a_negation() {
    let mut g = graph();
    let [b, y] = fresh(&mut g);
    let same = g.add(bin(BinOp::Eq, b, y));
    let negation = g.add(Symbolic::Ite([b, FALSE, TRUE]));
    g.rebuild();
    g.union(y, FALSE);
    fold(&mut g);
    assert_eq!(g.find(same), g.find(negation));
}

/// `a == b` merges `a` and `b` once it is true, and only then, also where another
/// equality has to become true first.
#[test]
fn a_true_equality_merges_its_operands() {
    let mut g = graph();
    let [a, b, c, d] = fresh(&mut g);
    let ab = g.add(bin(BinOp::Eq, a, b));
    let cd = g.add(bin(BinOp::Eq, c, d));
    // `a == b ? c == d : false`, which is `c == d` once `a == b`.
    let both = g.add(Symbolic::Ite([ab, cd, FALSE]));
    g.rebuild();
    fold(&mut g);
    assert_ne!(g.find(a), g.find(b));
    g.union(both, TRUE);
    g.union(ab, TRUE);
    fold(&mut g);
    assert_eq!(g.find(a), g.find(b));
    assert_eq!(g.find(c), g.find(d));
}

/// A sum or difference that is a number says what an operand is if the other one is a
/// number, in either order and through sums of sums.
#[test]
fn a_known_sum_gives_the_unknown_operand() {
    let real = |n: i64| Symbolic::Lit(Literal::Real(BigRational::from_integer(n.into())));
    type Number = fn(i64) -> Symbolic;
    let kinds: [(BinOp, BinOp, Number); 2] = [
        (BinOp::AddI, BinOp::SubI, int),
        (BinOp::AddR, BinOp::SubR, real),
    ];
    for (add, sub, number) in kinds {
        let mut g = graph();
        let [w, x, y, z] = fresh(&mut g);
        let [one, two, ten] = [1, 2, 10].map(|n| g.add(number(n)));
        // `((x + 1) - 2) == 10`, `2 - y == 10` and `1 + z == 10`; of `w + w == 10` neither
        // operand is known.
        let inner = g.add(bin(add, x, one));
        let sums = [(sub, inner, two), (sub, two, y), (add, one, z), (add, w, w)]
            .map(|(op, l, r)| g.add(bin(op, l, r)));
        g.rebuild();
        for sum in sums {
            g.union(sum, ten);
        }
        fold(&mut g);
        assert!(!g.is_inconsistent());
        for (operand, n) in [(x, 11), (y, -8), (z, 9)] {
            let n = g.add(number(n));
            assert_eq!(g.find(operand), g.find(n));
        }
        assert!((0..20).all(|n| {
            let n = g.add(number(n));
            g.find(w) != g.find(n)
        }));
    }
}

/// A sum that equals one of its operands makes the other one zero, and a difference that
/// is zero makes its operands equal.
#[test]
fn a_sum_that_is_its_own_operand_gives_the_other_one() {
    let real = |n: i64| Symbolic::Lit(Literal::Real(BigRational::from_integer(n.into())));
    let kinds = [
        (BinOp::AddI, BinOp::SubI, int(0)),
        (BinOp::AddR, BinOp::SubR, real(0)),
    ];
    for (add, sub, zero) in kinds {
        let mut g = graph();
        let [a, b, c, d, x, y, z] = fresh(&mut g);
        let zero = g.add(zero);
        // `a + b == b`, `c == c + d`, `x - y == 0` and `z - (a + z) == z`, so `a + z` is `0`.
        let equal = [(add, a, b, b), (add, c, d, c), (sub, x, y, zero)]
            .map(|(op, l, r, whole)| (g.add(bin(op, l, r)), whole));
        let inner = g.add(bin(add, a, z));
        let outer = g.add(bin(sub, z, inner));
        g.rebuild();
        for (sum, whole) in equal.into_iter().chain([(outer, z)]) {
            g.union(sum, whole);
        }
        fold(&mut g);
        assert!(!g.is_inconsistent());
        for operand in [a, d, z] {
            assert_eq!(g.find(operand), g.find(zero));
        }
        assert_eq!(g.find(x), g.find(y));
        assert_ne!(g.find(b), g.find(zero));
        assert_ne!(g.find(x), g.find(zero));
    }
}

/// An `ite` is `some(_)` once both arms are, whatever its condition is.
#[test]
fn an_ite_learns_the_variants_of_its_arms() {
    let mut g = graph_of(option_roles(), RecipeTable::default());
    let [c, t, e, x, y] = fresh(&mut g);
    let either = g.add(Symbolic::Ite([c, t, e]));
    g.rebuild();
    for (arm, value) in [(t, x), (e, y)] {
        let some = g.add(app(0, &[value]));
        g.union(arm, some);
    }
    fold(&mut g);
    let test = g.add(app(2, &[either]));
    assert_eq!(g.truth(test), Some(true));
}

/// A tower of `ite`s of `none` that is `some(_)` is taken apart at once: no `none` is
/// it, so every condition is false.
#[test]
fn a_tower_is_inverted_at_once() {
    let mut g = graph_of(option_roles(), RecipeTable::default());
    let [x, y] = fresh(&mut g);
    let [sx, sy] = [x, y].map(|v| g.add(app(0, &[v])));
    let none = g.add(app(1, &[]));
    let conditions: [Id; 100] = fresh(&mut g);
    let tower = (conditions.iter()).fold(sx, |rest, &c| g.add(Symbolic::Ite([c, none, rest])));
    g.rebuild();
    g.union(tower, sy);
    fold(&mut g);
    for c in conditions {
        assert_eq!(g.truth(c), Some(false));
    }
    assert_eq!(g.find(tower), g.find(sx));
}

/// An `ite` that equals neither arm is a contradiction, one that may equal both says
/// nothing about its condition.
#[test]
fn excluded_arms_decide_the_condition() {
    let mut g = graph();
    let [c, x] = fresh(&mut g);
    let [zero, one, two] = [0, 1, 2].map(|n| g.add(int(n)));
    let open = g.add(Symbolic::Ite([c, one, x]));
    let neither = g.add(Symbolic::Ite([c, one, two]));
    g.rebuild();
    let mut other = g.scratch_clone();
    g.union(open, one);
    fold(&mut g);
    assert_eq!(g.truth(c), None);
    other.union(neither, zero);
    fold(&mut other);
    assert!(other.is_inconsistent());
}

/// The numbers of a fixed random sequence, each below the bound it is asked with.
fn random_numbers() -> impl FnMut(usize) -> usize {
    let mut state = 1u64;
    move |bound| {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (state >> 33) as usize % bound
    }
}

/// The same over the other tables, for rules of every phase, and in a graph and a copy that
/// go separate ways. Every match is there when it is acted on, and none is found twice.
#[test]
fn every_table_phase_and_copy_finds_its_matches() {
    const TABLES: [Table; 6] = [
        Table::App(1),
        Table::App(2),
        Table::Bin,
        Table::Ite,
        Table::Value,
        Table::Cast,
    ];
    const CLASSES: usize = 4;
    const VARS: usize = CLASSES + 3;
    /// Whether each column is a class, without the generation.
    fn columns(table: Table) -> Vec<bool> {
        match table {
            Table::App(n) => [vec![false; 2], vec![true; n + 1]].concat(),
            Table::Bin => vec![false, true, true, true],
            Table::Ite => vec![true; 4],
            Table::Value => vec![true, false],
            Table::Cast => vec![true; 2],
            _ => unreachable!(),
        }
    }
    #[derive(Clone, Copy, Debug)]
    enum Pat {
        Var(usize),
        Word(u32),
    }
    /// Per match whether it was found in the copy, and its words.
    type Found = Arc<Mutex<Vec<(bool, Vec<Id>)>>>;
    #[derive(Clone)]
    struct Pattern {
        atoms: Vec<(Table, Vec<Pat>)>,
        /// The variables that the rule's effect uses.
        shown: Vec<bool>,
        found: Found,
        /// In the copy, how many matches there were when it was made.
        before: usize,
        phase: Phase,
    }

    let mut pick = random_numbers();
    let mut compared = 0;
    for seed in 0..600 {
        let mut g = graph();
        let mut terms = fresh::<5>(&mut g).to_vec();
        for f in 0..2 {
            terms.push(g.add(app(f, &[terms[f]])));
            terms.push(g.add(app(f, &[terms[f], terms[f + 1]])));
        }
        let same = g.add(bin(BinOp::Eq, terms[0], terms[1]));
        let either = g.add(Symbolic::Ite([same, terms[2], terms[3]]));
        // Integers, all of them.
        terms.push(either);
        g.rebuild();
        let mut graphs: Vec<(EGraph, Vec<Id>, Vec<Pattern>)> = vec![(g, terms, Vec::new())];
        'steps: for step in 0..22 {
            if step == 8 + seed % 6 {
                let (g, terms, patterns) = &graphs[0];
                let mut patterns = patterns.clone();
                for pattern in &mut patterns {
                    pattern.before = pattern.found.lock().unwrap().len();
                }
                let copy = (g.scratch_clone(), terms.clone(), patterns);
                graphs.push(copy);
            }
            for (g, terms, patterns) in &mut graphs {
                if pick(4) == 0 {
                    let atoms = (0..1 + pick(3)).map(|_| {
                        let table = TABLES[pick(TABLES.len())];
                        let rows = g.rows.rows_of(table);
                        let mut pat = |(at, class): (usize, bool)| match class {
                            true if pick(12) == 0 => Pat::Word(pick(2) as u32),
                            true => Pat::Var(pick(CLASSES)),
                            false if !rows.is_empty() && pick(3) == 0 => {
                                Pat::Word(rows[pick(rows.len())][at])
                            }
                            false => Pat::Var(CLASSES + pick(VARS - CLASSES)),
                        };
                        let row = columns(table).into_iter().enumerate().map(&mut pat);
                        (table, row.collect())
                    });
                    let atoms: Vec<(Table, Vec<Pat>)> = atoms.collect();
                    let all = pick(2) == 0;
                    let shown: Vec<bool> = (0..VARS)
                        .map(|v| {
                            let is_v = |pat: &Pat| matches!(pat, Pat::Var(x) if *x == v);
                            let used = atoms.iter().any(|(_, row)| row.iter().any(is_v));
                            used && (all || pick(3) > 0)
                        })
                        .collect();
                    let found = Found::default();
                    let (record, rows) = (Arc::clone(&found), atoms.clone());
                    let action = g.rows.to_mut().add_action(move |act, words| {
                        let entry = (act.host.scratch, words.to_vec());
                        record.lock().unwrap().push(entry);
                        for (table, row) in rows.iter().filter(|_| all) {
                            let word = |pat: &Pat| match *pat {
                                Pat::Var(v) => words[v],
                                Pat::Word(w) => Id(w),
                            };
                            let row: Vec<Id> = row.iter().map(word).collect();
                            let (out, key) = row.split_last().unwrap();
                            assert_eq!((&act.rows).get(*table, key), Some(*out), "{rows:?}");
                        }
                    });
                    let phase = [Phase::Reduce, Phase::Simplify, Phase::Instantiate][pick(3)];
                    g.rule(phase, "recorded", |r| {
                        let vars: [Term; VARS] = r.classes();
                        for (table, row) in &atoms {
                            let term = |pat: &Pat| match *pat {
                                Pat::Var(v) => vars[v],
                                Pat::Word(w) => r.sym(w),
                            };
                            let row: Vec<Term> = row.iter().map(term).collect();
                            r.row(*table, &row);
                        }
                        let arg = |v: usize| if shown[v] { vars[v] } else { r.sym(0) };
                        let args: Vec<Term> = (0..VARS).map(arg).collect();
                        r.run(action, &args);
                    });
                    patterns.push(Pattern {
                        atoms,
                        shown,
                        found,
                        before: 0,
                        phase,
                    });
                }
                for _ in 0..1 + pick(3) {
                    let [a, b, c] = [0; 3].map(|_| terms[pick(terms.len())]);
                    let f = pick(2);
                    let new = match pick(9) {
                        0 | 1 => {
                            g.union(a, b);
                            continue;
                        }
                        2 => {
                            let number = g.add(int(pick(3) as i64));
                            g.union(a, number);
                            continue;
                        }
                        3 => g.add(app(f, &[a])),
                        4 | 5 => add_at(g, pick(3) as u32, app(f, &[a, b])),
                        6 => {
                            let same = g.add(bin(BinOp::Eq, a, b));
                            g.add(Symbolic::Ite([same, b, c]))
                        }
                        7 => g.add(bin(BinOp::AddI, a, b)),
                        _ => {
                            g.add(Symbolic::RealCast(a));
                            continue;
                        }
                    };
                    terms.push(new);
                }
                let level = [Level::Reduced, Level::Full][pick(4).min(1)];
                g.saturate(level);
                if g.is_inconsistent() {
                    break 'steps;
                }
                g.rows.check(&g.host);
                let scratch = g.is_scratch();
                let ran = |p: &&Pattern| level == Level::Full || p.phase == Phase::Reduce;
                for pattern in patterns.iter().filter(ran) {
                    let mut all: Vec<[Option<u32>; VARS]> = vec![[None; VARS]];
                    for (table, pats) in &pattern.atoms {
                        let rows = g.rows.rows_of(*table);
                        let fit = |(mut bound, row): ([Option<u32>; VARS], &Vec<u32>)| {
                            let fits = pats.iter().zip(row).all(|(pat, &w)| match *pat {
                                Pat::Word(word) => word == w,
                                Pat::Var(v) => *bound[v].get_or_insert(w) == w,
                            });
                            fits.then_some(bound)
                        };
                        all = (all.iter())
                            .flat_map(|bound| rows.iter().map(|row| (*bound, row)))
                            .filter_map(fit)
                            .collect();
                    }
                    // A copy does not find again what was found before it was made.
                    let found: HashSet<Vec<u32>> = (pattern.found.lock().unwrap().iter())
                        .enumerate()
                        .filter(|(at, (by_copy, _))| *by_copy == scratch || *at < pattern.before)
                        .map(|(_, (_, words))| {
                            let now = |(v, &w): (usize, &Id)| match v < CLASSES {
                                true => g.find(w).0,
                                false => w.0,
                            };
                            words.iter().enumerate().map(now).collect()
                        })
                        .collect();
                    for words in all {
                        let shown = |(w, &shown): (Option<u32>, &bool)| match shown {
                            true => w.unwrap(),
                            false => 0,
                        };
                        let words: Vec<u32> =
                            words.into_iter().zip(&pattern.shown).map(shown).collect();
                        let at = || format!("graph {seed}, step {step}, {:?}", pattern.atoms);
                        assert!(found.contains(&words), "missed {words:?}: {}", at());
                        compared += 1;
                    }
                }
            }
        }
        for pattern in &graphs[0].2 {
            let used = |v| {
                (pattern.atoms.iter().flat_map(|(_, row)| row))
                    .any(|pat| matches!(pat, Pat::Var(x) if *x == v))
            };
            // Matches that differ only in what is not shown look the same.
            if (0..VARS).all(|v| pattern.shown[v] || !used(v)) {
                let found = pattern.found.lock().unwrap();
                let different: HashSet<_> = found.iter().collect();
                assert_eq!(found.len(), different.len(), "twice: {:?}", pattern.atoms);
            }
        }
    }
    assert!(compared > 20_000, "hardly a match in {compared}");
}

/// A variable that nothing binds would be read as the class of `true`.
#[test]
#[should_panic(expected = "which nothing binds")]
fn a_rule_reads_only_what_it_binds() {
    graph().rule(Phase::Simplify, "forgot an atom", |r| {
        let [x, y, z] = r.classes();
        let [head, types] = r.symbols();
        r.row(Table::App(1), &[head, types, x, y]);
        r.union(&y, &z);
    });
}

/// A merge queues only the terms that can fold differently after it. Whatever is
/// merged, folding all terms once more says nothing new: random terms over numbers,
/// conditions and options, with random unions between them.
#[test]
fn a_merge_queues_all_that_folds() {
    let mut pick = random_numbers();
    for seed in 0..2000 {
        let mut g = graph_of(option_roles(), RecipeTable::default());
        let mut terms: [Vec<Id>; 4] = std::array::from_fn(|_| fresh::<3>(&mut g).to_vec());
        terms[0].extend([TRUE, FALSE]);
        terms[3].push(g.add(app(1, &[])));
        for n in 0..3 {
            terms[1].push(g.add(int(n)));
            terms[2].push(g.add(Symbolic::RealCast(terms[1][3 + n as usize])));
        }
        for step in 0..40 {
            let sort = pick(4);
            let [a, b] = [0; 2].map(|_| terms[sort][pick(terms[sort].len())]);
            let c = terms[0][pick(terms[0].len())];
            let i = terms[1][pick(terms[1].len())];
            let (sort, term) = match (pick(6), sort) {
                (0, _) => {
                    g.union(a, b);
                    g.rebuild();
                    if g.is_inconsistent() {
                        break;
                    }
                    g.rows.check(&g.host);
                    let terms = g.len();
                    let state = |g: &EGraph| {
                        let of = |id| (g.find(id), g.host.value(id));
                        (0..terms).map(Id::from).map(of).collect::<Vec<_>>()
                    };
                    let before = state(&g);
                    let Builder { host, rows } = g.builder();
                    host.fold_all(&rows);
                    g.rebuild();
                    assert!(state(&g) == before, "graph {seed}, step {step}");
                    continue;
                }
                (1, _) => (0, bin(BinOp::Eq, a, b)),
                (2, 1) => (
                    1,
                    bin([BinOp::AddI, BinOp::SubI, BinOp::MulI][pick(3)], a, b),
                ),
                (2, 2) => (
                    2,
                    bin([BinOp::AddR, BinOp::SubR, BinOp::MulR][pick(3)], a, b),
                ),
                (3, 1) => (0, bin(BinOp::LtI, a, b)),
                (3, 2) => (0, bin(BinOp::LtR, a, b)),
                (2, 3) => (3, app(0, &[i])),
                (3, 3) => (0, app(2, &[a])),
                (4, _) => (2, Symbolic::RealCast(i)),
                _ => (sort, Symbolic::Ite([c, a, b])),
            };
            let new = g.add(term);
            terms[sort].push(new);
        }
    }
}

/// An `ite` over an `ite` learns from it which variants it can be, and no class is
/// merged on the way.
#[test]
fn a_learned_value_is_passed_on() {
    let mut g = graph_of(option_roles(), RecipeTable::default());
    let [c, d, t, x, y] = fresh(&mut g);
    let some = g.add(app(0, &[x]));
    let inner = g.add(Symbolic::Ite([c, t, some]));
    let outer = g.add(Symbolic::Ite([d, inner, some]));
    let other = g.add(app(0, &[y]));
    g.rebuild();
    g.union(t, other);
    fold(&mut g);
    let test = g.add(app(2, &[outer]));
    assert_eq!(g.truth(test), Some(true));
}

// ---- Questions ------------------------------------------------------------------------

/// What is assumed of a term says something about its parts, at every level at once.
#[test]
fn an_assumed_term_decides_its_parts() {
    use crate::vmir::Polarity::{Negative, Positive};
    let mut g = graph();
    let [x, y, p, q] = fresh(&mut g);
    let five = g.add(int(5));
    let [x_five, y_five] = [x, y].map(|v| g.add(bin(BinOp::Eq, v, five)));
    let same = g.add(bin(BinOp::Eq, x, y));
    let either = g.add(Symbolic::Ite([p, TRUE, same]));
    let all = g.add(Symbolic::Ite([q, FALSE, either]));
    let not_q = g.add(Symbolic::Ite([q, FALSE, TRUE]));
    let path = [(all, Positive), (p, Negative), (x_five, Positive)];
    assert_eq!(g.decide(&path, not_q), Some(Answer::Holds));
    assert_eq!(g.decide(&path, y_five), Some(Answer::Holds));
    assert_eq!(g.decide(&path[1..], y_five), None);
}

/// A question is answered from the path and the goal being false, and leaves
/// nothing behind: whatever was asked before, a graph gives the answers of a
/// fresh copy.
#[test]
fn a_question_leaves_nothing_behind() {
    use crate::vmir::Polarity::{Negative, Positive};
    use Answer::{Fails, Holds, Unreachable};
    let mut g = graph();
    let [c, d, n, x, y] = fresh(&mut g);
    let numbers @ [zero, one, five] = [0, 1, 5].map(|n| g.add(int(n)));
    let amount = g.add(Symbolic::Ite([c, one, zero]));
    let sum = g.add(bin(BinOp::AddI, amount, n));
    let positive = g.add(bin(BinOp::LtI, zero, sum));
    let same = g.add(bin(BinOp::Eq, x, y));
    let both = g.add(Symbolic::Ite([c, same, FALSE]));
    let implied = g.add(Symbolic::Ite([d, positive, TRUE]));
    let is_five = g.add(bin(BinOp::Eq, n, five));
    g.rebuild();
    let fresh = g.scratch_clone();
    let questions: [(&[_], _, _); 9] = [
        (&[(is_five, Positive)], positive, None),
        (&[(is_five, Positive), (c, Positive)], positive, Some(Holds)),
        (&[(is_five, Positive), (c, Positive)], implied, Some(Holds)),
        (&[(both, Positive)], same, Some(Holds)),
        (
            &[(both, Positive), (c, Negative)],
            positive,
            Some(Unreachable),
        ),
        (&[(c, Negative)], both, None),
        (&[(c, Negative)], FALSE, None),
        (&[], FALSE, Some(Fails)),
        (&[], positive, None),
    ];
    let sizes = |g: &EGraph| {
        (
            g.len(),
            g.absorbed().to_vec(),
            numbers.map(|n| g.class_len(n)),
        )
    };
    for round in 0..2 {
        for (i, (path, goal, verdict)) in questions.iter().enumerate() {
            let alone = fresh.clone().decide(path, *goal);
            assert_eq!(
                (g.decide(path, *goal), alone),
                (*verdict, *verdict),
                "{round} {i}"
            );
            assert_eq!(sizes(&g), sizes(&fresh));
        }
    }
    // And the graph goes on as if nothing had been asked.
    g.union(c, TRUE);
    fold(&mut g);
    assert_eq!(g.known(amount), Some(Literal::Int(1.into())));
}

/// Whatever folding says about a goal holds for every choice of the unknowns:
/// random formulas over three conditions and two numbers from 0 to 2, each with its
/// value for all 2 * 2 * 2 * 3 * 3 = 72 choices.
#[test]
fn an_answer_holds_for_every_choice() {
    use crate::vmir::Polarity::{Negative, Positive};
    let mut pick = random_numbers();
    let choices: Vec<[i64; 5]> = (0..72)
        .map(|i| [i % 2, i / 2 % 2, i / 4 % 2, i / 8 % 3, i / 24])
        .collect();
    let mut answers = [0; 3];
    for _ in 0..2000 {
        let mut g = graph();
        let unknown: [Id; 5] = fresh(&mut g);
        let of = |f: &dyn Fn(&[i64; 5]) -> i64| choices.iter().map(f).collect::<Vec<_>>();
        let mut bools = vec![(TRUE, of(&|_| 1)), (FALSE, of(&|_| 0))];
        bools.extend((0..3).map(|i| (unknown[i], of(&|c| c[i]))));
        let mut ints: Vec<_> = (3..5).map(|i| (unknown[i], of(&|c| c[i]))).collect();
        ints.extend((0..3).map(|n| (g.add(int(n)), of(&|_| n))));
        for _ in 0..12 {
            let zip = |f: &dyn Fn(i64, i64) -> i64, a: &[i64], b: &[i64]| -> Vec<i64> {
                a.iter().zip(b).map(|(&a, &b)| f(a, b)).collect()
            };
            let kind = pick(6);
            let terms = if kind < 4 { &ints } else { &bools };
            let ((a, va), (b, vb)) = (&terms[pick(terms.len())], &terms[pick(terms.len())]);
            let (c, vc) = &bools[pick(bools.len())];
            let taken = || {
                (0..72)
                    .map(|i| if vc[i] == 1 { va[i] } else { vb[i] })
                    .collect()
            };
            match kind {
                0 => {
                    let new = (g.add(bin(BinOp::AddI, *a, *b)), zip(&|a, b| a + b, va, vb));
                    ints.push(new);
                }
                1 => {
                    let new = (g.add(Symbolic::Ite([*c, *a, *b])), taken());
                    ints.push(new);
                }
                2 => {
                    let new = (
                        g.add(bin(BinOp::LtI, *a, *b)),
                        zip(&|a, b| i64::from(a < b), va, vb),
                    );
                    bools.push(new);
                }
                3 => {
                    let new = (
                        g.add(bin(BinOp::Eq, *a, *b)),
                        zip(&|a, b| i64::from(a == b), va, vb),
                    );
                    bools.push(new);
                }
                _ => {
                    let new = (g.add(Symbolic::Ite([*c, *a, *b])), taken());
                    bools.push(new);
                }
            }
        }
        for _ in 0..8 {
            let path: Vec<_> = (0..pick(4)).map(|_| (pick(bools.len()), pick(2))).collect();
            let goal = &bools[pick(bools.len())];
            let lits: Vec<_> = path
                .iter()
                .map(|&(i, holds)| (bools[i].0, [Negative, Positive][holds]))
                .collect();
            let on_path = |i: &usize| {
                path.iter()
                    .all(|&(b, holds)| bools[b].1[*i] == holds as i64)
            };
            let Some(says) = g.decide(&lits, goal.0) else {
                continue;
            };
            answers[says as usize] += 1;
            assert!((0..72).filter(on_path).all(|i| match says {
                Answer::Unreachable => false,
                Answer::Holds => goal.1[i] == 1,
                Answer::Fails => goal.1[i] == 0,
            }));
        }
    }
    assert!(answers.iter().all(|&n| n > 100), "{answers:?}");
}

// ---- Saturation bookkeeping ---------------------------------------------------------

/// A saturated graph is not saturated again until something is added to it.
#[test]
fn saturation_is_remembered_until_the_graph_changes() {
    let mut g = graph();
    let [a, b] = fresh(&mut g);
    g.add(bin(BinOp::Eq, a, b));
    assert!(!g.is_settled(Level::Reduced));
    g.saturate(Level::Reduced);
    assert!(g.is_settled(Level::Reduced) && !g.is_settled(Level::Full));
    saturate(&mut g);
    assert!(g.is_settled(Level::Full));
    assert!(g.saturate(Level::Full).iterations.is_empty());

    // Through `rebuild`, which leaves nothing pending.
    g.union(a, b);
    g.rebuild();
    assert!(!g.is_settled(Level::Reduced));
    saturate(&mut g);
    g.add(app(0, &[a]));
    assert!(!g.is_settled(Level::Full));
}

/// There is no limit on the depth of a reduction: a chain of 2048 conjunctions, each
/// the first operand of the next, is taken apart to its seed.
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

/// Nor is there one on rounds of instantiation: `forall x, y :: {e(x, y), true: m(x)} m(y)`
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
        assert!(g.host.taken_at(key).is_none() && g.host.first_time(key));
    }
    for key in keys {
        assert!(g.host.taken_at(key).is_some() && !g.host.first_time(key));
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

fn option_graph() -> EGraph<'static> {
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
    g.saturate(Level::Reduced);
    let expected = g.add(Symbolic::Ite([c, x, y]));
    assert_eq!(g.find(field), g.find(expected));
}

/// The field of a construction is not asked for: it is stated with the construction.
/// That of an unknown is.
#[test]
fn a_known_field_is_not_asked_for() {
    let mut g = option_graph();
    let [o, x] = fresh(&mut g);
    let some = g.add(app(0, &[x]));
    g.saturate(Level::Reduced);
    let [of_some, of_unknown] = [some, o].map(|of| g.add(app(4, &[of])));
    g.saturate(Level::Reduced);
    assert_eq!(g.find(of_some), g.find(x));
    let Node::App(head, tys, _) = g.host.node(of_unknown) else {
        unreachable!("a projection is an application")
    };
    let key = [Id(head.0), Id(tys.0)];
    let wanted = |g: &mut EGraph, of: Id| {
        let of = g.find(of);
        g.builder()
            .rows
            .get(Table::Wanted, &[key[0], key[1], of])
            .is_some()
    };
    assert!(!wanted(&mut g, some));
    assert!(wanted(&mut g, o));
}

// ---- Generations ----------------------------------------------------------------------

/// A term is created at least as deep as its children and as the instance
/// building it; a union keeps the shallower class's generation.
#[test]
fn generation_is_max_at_creation_and_min_at_union() {
    let mut g = graph();
    let [a] = fresh(&mut g);
    let fa = add_at(&mut g, 3, app(0, &[a]));
    assert_eq!(depth(&g, fa), 3);
    // A rule outside any instance builds on the generation-3 term.
    let gfa = g.add(app(1, &[fa]));
    assert_eq!(depth(&g, gfa), 3);
    g.union(gfa, a);
    g.rebuild();
    assert_eq!(depth(&g, gfa), 0);
}

/// A term that is built again is as shallow as the shallowest that built it:
/// an instance lowers it, a deeper one leaves it, and a term the program
/// states is a term of the input.
#[test]
fn a_term_built_again_is_as_shallow_as_its_builder() {
    let mut g = graph();
    let [a] = fresh(&mut g);
    let fa = add_at(&mut g, 3, app(0, &[a]));
    assert_eq!(depth(&g, fa), 3);
    add_at(&mut g, 1, app(0, &[a]));
    assert_eq!(depth(&g, fa), 1);
    add_at(&mut g, 2, app(0, &[a]));
    assert_eq!(depth(&g, fa), 1);
    g.add(app(0, &[a]));
    assert_eq!(depth(&g, fa), 0);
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
    assert_eq!(depth(&g, x), 0);
    let six = g.lookup(&int(6)).expect("folded");
    assert_eq!(six, g.find(sum));
    assert_eq!(depth(&g, six), 4);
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
) -> EGraph<'static> {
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

/// [`quantified`], without type parameters and with `limit` on each of its
/// trigger sets.
fn quantified_within(
    limit: u32,
    bound: Box<[Type]>,
    groups: Vec<Vec<PreparedTrigger>>,
    insts: Vec<AxiomInst>,
) -> EGraph<'static> {
    let recipe = QuantRecipe {
        n_caps: 0,
        bound,
        n_tys: 0,
        own_tys: vec![],
        groups,
        insts,
        res: Val::Literal(Literal::Bool(true)),
        guard: None,
    };
    let limit = nonmax::NonMaxU32::new(limit).expect("a limit");
    let (table, rid) = RecipeTable::of_limited(recipe, Some(limit));
    let mut g = graph_of(HashMap::default(), table);
    state(&mut g, rid, Box::new([]));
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
fn marking(n: usize, group: &[(usize, &[usize], Option<bool>)]) -> EGraph<'static> {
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
    assert_eq!(depth(&g, deep), MAX_GENERATION);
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
    assert_eq!(depth(&g, fa), 0);
    let ga = g.lookup(&app(1, &[a])).expect("instantiated");
    assert_eq!(depth(&g, ga), 6);
}

/// `forall x :: {f(x)} f(g(x))` from `f(a)`, with a limit of `n` on its trigger
/// set: the chain stops with `g^n(a)` built, long before the generation bound.
#[test]
fn a_trigger_set_is_instantiated_up_to_its_limit() {
    for limit in [1, 2, 3] {
        let trigger = PreparedTrigger::any(func_term(0, vec![PreparedTerm::Bound(0)]));
        let mut g = quantified_within(
            limit,
            Box::new([Type::Int]),
            vec![vec![trigger]],
            vec![call(1, &[0]), call(0, &[1])],
        );
        let [a] = fresh(&mut g);
        g.add(app(0, &[a]));
        saturate(&mut g);
        let mut deep = a;
        for _ in 0..limit {
            deep = g.lookup(&app(1, &[deep])).expect("within the limit");
        }
        assert_eq!(depth(&g, deep), limit);
        assert_eq!(g.lookup(&app(1, &[deep])), None, "one past the limit");
    }
}

/// `forall x :: {f(x)} {h(x)} h(g(x))` from `f(a)`, each trigger set with a
/// limit of 1. The first set makes `h(g(a))`, which only the second matches; that
/// is the second set's first instance, so `h(g(g(a)))` is built too. The next
/// match is the second set's again, and deferred. A set is counted on its own:
/// counted per quantifier, the second instance would already be one too many.
#[test]
fn each_trigger_set_has_its_own_count() {
    let by = |f| PreparedTrigger::any(func_term(f, vec![PreparedTerm::Bound(0)]));
    let mut g = quantified_within(
        1,
        Box::new([Type::Int]),
        vec![vec![by(0)], vec![by(2)]],
        vec![call(1, &[0]), call(2, &[1])],
    );
    let [a] = fresh(&mut g);
    g.add(app(0, &[a]));
    saturate(&mut g);
    let once = g.lookup(&app(1, &[a])).expect("by the first set");
    let twice = g.lookup(&app(1, &[once])).expect("by the second set");
    assert!(g.lookup(&app(2, &[twice])).is_some());
    assert_eq!(g.lookup(&app(1, &[twice])), None, "the second set again");
}

/// An instance deferred at its set's limit is built once the term it matched is
/// congruent to one of the input, like one deferred at the generation bound.
#[test]
fn an_instance_past_its_limit_is_built_once_its_match_becomes_shallow() {
    let trigger = PreparedTrigger::any(func_term(0, vec![PreparedTerm::Bound(0)]));
    let mut g = quantified_within(
        1,
        Box::new([Type::Int]),
        vec![vec![trigger]],
        vec![call(1, &[0]), call(0, &[1])],
    );
    let [a] = fresh(&mut g);
    g.add(app(0, &[a]));
    saturate(&mut g);
    let once = g.lookup(&app(1, &[a])).expect("within the limit");
    assert_eq!(g.lookup(&app(1, &[once])), None);
    let [named] = fresh(&mut g);
    g.add(app(0, &[named]));
    g.union(once, named);
    saturate(&mut g);
    assert!(g.lookup(&app(1, &[once])).is_some());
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

/// `forall x :: {f(x)} {h(x)} p(x) ==> mark(x)`, with `f(a)` built by an
/// instance of one trigger set and `h(a)` by an instance of another. The match
/// at `a` waits for `p(a)` and is found twice, and the instance is as deep as
/// the first of the two: the least of both in every respect would be the
/// generation of neither, and have gone through no trigger set at all.
#[test]
fn a_waiting_match_found_another_way_keeps_its_generation() {
    let (table, rid) = RecipeTable::of(QuantRecipe {
        n_caps: 0,
        bound: Box::new([Type::Int]),
        n_tys: 0,
        own_tys: vec![],
        groups: vec![
            vec![PreparedTrigger::any(func_term(
                0,
                vec![PreparedTerm::Bound(0)],
            ))],
            vec![PreparedTrigger::any(func_term(
                2,
                vec![PreparedTerm::Bound(0)],
            ))],
        ],
        insts: vec![call(MARK, &[0])],
        res: Val::Literal(Literal::Bool(true)),
        guard: Some(Guard {
            insts: vec![call(1, &[0])],
            conds: vec![Val::Temp(1)],
        }),
    });
    let mut g = graph_of(HashMap::default(), table);
    let sets = [0, 1].map(|group| TriggerSet {
        recipe: RecipeId(usize::MAX),
        group,
    });
    let [a] = fresh(&mut g);
    state(&mut g, rid, Box::new([]));
    for (func, set) in [(0, sets[0]), (2, sets[1])] {
        let at = g
            .host
            .symbols()
            .instance_generation(GenerationId::INPUT, Some(set));
        let outer = std::mem::replace(&mut g.host.building, at);
        g.add(app(func, &[a]));
        g.host.building = outer;
        saturate(&mut g);
        assert!(!marked(&g, a));
    }
    let pa = g.add(app(1, &[a]));
    g.union(pa, TRUE);
    saturate(&mut g);
    let mark = g.lookup(&app(MARK, &[a])).expect("the guard holds");
    let symbols = g.host.symbols();
    let at = g.host.generation(mark);
    let through = sets.map(|set| symbols.generation_depth_and_count(at, set).1);
    assert_eq!(through, [1, 0]);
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
