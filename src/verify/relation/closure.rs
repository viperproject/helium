//! The `relation-closure` rule: the consequences of the compiled relation
//! axioms ([`super::Clause`]s), derived by the [Horn engine](super::engine)
//! over the atoms the e-graph holds, instead of by instantiating the axioms.
//!
//! Each saturation iteration the searcher **grounds** the clauses:
//!
//! - the **nodes** of each sort are the e-classes the relevant atoms and terms
//!   mention: the arguments of every relation atom, the arguments and results
//!   of every application of a function symbol a clause uses, the elements of
//!   the set literals among them;
//! - the **facts** are the atoms whose value the graph knows, plus the
//!   memberships and subsets of set literals, which follow from their
//!   elements;
//! - a clause's function terms match only applications already in the graph.
//!
//! The engine propagates to fixpoint, and the searcher then **decides the
//! atoms present**: it never creates one, so only what a goal or another rule
//! looks at gets an answer. Beyond the fixpoint it probes:
//!
//! - an unknown atom `U` asserted under a guard (see below) is assumed true: a
//!   conflict makes it false, and every other unknown atom `G` it derives is
//!   asserted as the clause `U ⟹ G`, so a premise that only holds under a
//!   path condition still reaches the goal;
//! - facts asserted under one guard (`c ⟹ U`, `¬c ⟹ V`: an `ite` in the
//!   `true` class, which is how a branch's `assume` reaches a join) are
//!   assumed per arm: what both arms derive holds (`c ∨ ¬c`), and an arm that
//!   conflicts decides the guard.
//!
//! A derivation depends only on the grounding (in node indices) and on the
//! distinctness answers it asked for, so the searcher remembers the last few:
//! saturation calls it every iteration, and the relations seldom change
//! between them.
//!
//! Everything derived is a consequence of the clauses, so the rule is sound;
//! for Horn clauses unit propagation is also complete over the nodes seen.
//! The searcher only reads; the applier performs the unions.

use std::sync::Arc;

use egg::{Applier, EGraph, Id, PatternAst, Rewrite, SearchMatches, Searcher, Subst, Symbol, Var};

use crate::dhash::{HashMap, HashSet};
use crate::verify::analysis::ConstFold;
use crate::verify::func_registry::func_id_for_member;
use crate::verify::lang::{Discriminant, FuncId, Symbolic};
use crate::vmir::{BinOp, CollKind, CollOp, Literal, SetOp, Type};

use super::engine::{Concl, Engine, FnTable, Ground, Prem, Rule, Rules, SortId};
use super::{FnSym, Pred, RelationAxioms};

type Graph = EGraph<Symbolic, ConstFold>;
type Rule_ = Rewrite<Symbolic, ConstFold>;

/// How many facts one probe may derive before it is abandoned.
const PROBE_BUDGET: usize = 4096;
/// How many facts all probes of one iteration may derive together.
const TOTAL_PROBE_BUDGET: usize = 1 << 18;

/// A table of the engine: which atoms of the graph it stands for.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum TableKind {
    /// Applications of a relation symbol.
    Rel(FuncId),
    /// `x in s`, over the element sort and the set sort.
    Mem,
    /// `s subset t`, over the set sort.
    Sub,
}

/// A function of the engine: which applications of the graph it stands for.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum FnKind {
    Func(FuncId),
    /// `Set(x)` with elements of this type.
    Singleton(Type),
}

/// The compiled relation axioms of a program, as the rule uses them.
#[derive(Debug)]
pub(crate) struct Theory {
    sorts: Vec<Type>,
    tables: Vec<TableKind>,
    fns: Vec<(FnKind, Vec<SortId>, SortId)>,
    rules: Rules,
}

impl Theory {
    pub(crate) fn new(found: &RelationAxioms) -> Self {
        let mut sorts: Vec<Type> = Vec::new();
        let mut sort = |t: &Type| -> SortId {
            if let Some(i) = sorts.iter().position(|s| s == t) {
                return i;
            }
            sorts.push(t.clone());
            sorts.len() - 1
        };
        let mut tables: Vec<(TableKind, SortId, SortId)> = Vec::new();
        let mut fns: Vec<(FnKind, Vec<SortId>, SortId)> = Vec::new();
        let mut rules: Vec<Rule> = Vec::new();

        for clause in found.axioms.iter().flat_map(|a| &a.clauses) {
            let var_sorts: Box<[SortId]> = clause.vars.iter().map(&mut sort).collect();
            let mut table = |kind: TableKind, r: SortId, c: SortId| -> usize {
                if let Some(i) = tables
                    .iter()
                    .position(|t| t.0 == kind && t.1 == r && t.2 == c)
                {
                    return i;
                }
                tables.push((kind, r, c));
                tables.len() - 1
            };
            let fn_prems: Vec<Prem> = clause
                .terms
                .iter()
                .map(|t| {
                    let kind = match &t.sym {
                        FnSym::Func(m) => FnKind::Func(func_id_for_member(*m)),
                        FnSym::Singleton(ty) => FnKind::Singleton(ty.clone()),
                    };
                    let args: Vec<SortId> = t.args.iter().map(|&a| var_sorts[a]).collect();
                    let res = var_sorts[t.res];
                    let f = match fns
                        .iter()
                        .position(|f| f.0 == kind && f.1 == args && f.2 == res)
                    {
                        Some(i) => i,
                        None => {
                            fns.push((kind, args, res));
                            fns.len() - 1
                        }
                    };
                    Prem::Fn {
                        f,
                        args: t.args.clone().into_boxed_slice(),
                        res: t.res,
                    }
                })
                .collect();
            // Each literal's table, or `None` for an equality.
            let lit_tables: Vec<Option<usize>> = clause
                .lits
                .iter()
                .map(|l| {
                    let (r, c) = (var_sorts[l.args[0]], var_sorts[l.args[1]]);
                    match l.pred {
                        Pred::Rel(m) => Some(table(TableKind::Rel(func_id_for_member(m)), r, c)),
                        Pred::Mem => Some(table(TableKind::Mem, r, c)),
                        Pred::Sub => Some(table(TableKind::Sub, r, c)),
                        Pred::Eq => None,
                    }
                })
                .collect();
            for (i, li) in clause.lits.iter().enumerate() {
                let concl = match lit_tables[i] {
                    Some(table) => Concl::Fact {
                        table,
                        pos: li.pos,
                        args: li.args,
                    },
                    // A disequality is never derived.
                    None if !li.pos => continue,
                    None => Concl::Merge {
                        sort: var_sorts[li.args[0]],
                        args: li.args,
                    },
                };
                let mut prems = fn_prems.clone();
                for (j, lj) in clause.lits.iter().enumerate() {
                    if j == i {
                        continue;
                    }
                    prems.push(match lit_tables[j] {
                        Some(table) => Prem::Fact {
                            table,
                            pos: !lj.pos,
                            args: lj.args,
                        },
                        None if lj.pos => Prem::Neq {
                            sort: var_sorts[lj.args[0]],
                            args: lj.args,
                        },
                        None => Prem::Same { args: lj.args },
                    });
                }
                let rule = Rule {
                    var_sorts: var_sorts.clone(),
                    prems: prems.into_boxed_slice(),
                    concl,
                };
                if !rules.contains(&rule) {
                    rules.push(rule);
                }
            }
        }
        let table_sorts = tables.iter().map(|t| (t.1, t.2)).collect();
        Theory {
            sorts,
            tables: tables.into_iter().map(|t| t.0).collect(),
            fns,
            rules: Rules::new(table_sorts, rules),
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.rules.is_empty()
    }
}

/// The `relation-closure` rule for `theory`.
pub(crate) fn relation_closure_rule(theory: Theory) -> Rule_ {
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
// Grounding
// ---------------------------------------------------------------------------

fn known_bool(g: &Graph, c: Id) -> Option<bool> {
    match g[c].data.known() {
        Some(Literal::Bool(b)) => Some(*b),
        _ => None,
    }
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

/// The elements of `s` if it is a set literal (`Set()`, `Set(x)`, `s` with an
/// element added), canonical.
fn literal_elems(g: &Graph, s: Id, depth: usize) -> Option<Vec<Id>> {
    if depth == 0 {
        return None;
    }
    let s = g.find(s);
    for node in &g[s].nodes {
        match node {
            Symbolic::CollLit(CollKind::Set, _, x) => return Some(vec![g.find(*x)]),
            Symbolic::Coll(_, CollOp::Set(SetOp::Empty), _) => return Some(Vec::new()),
            Symbolic::Coll(_, CollOp::Set(SetOp::Add), args) => {
                if let Some(mut v) = literal_elems(g, args[0], depth - 1) {
                    v.push(g.find(args[1]));
                    return Some(v);
                }
            }
            _ => {}
        }
    }
    None
}

/// The element type of a set sort.
fn set_elem(t: &Type) -> Option<&Type> {
    match t {
        Type::Coll(CollKind::Set, tys) => tys.first(),
        _ => None,
    }
}

/// The e-classes of each sort, indexed.
#[derive(Default)]
struct Nodes {
    ids: Vec<Vec<Id>>,
    index: Vec<HashMap<Id, u32>>,
}

impl Nodes {
    fn new(sorts: usize) -> Self {
        Nodes {
            ids: vec![Vec::new(); sorts],
            index: vec![HashMap::default(); sorts],
        }
    }
    fn add(&mut self, sort: SortId, id: Id) -> u32 {
        let (ids, index) = (&mut self.ids[sort], &mut self.index[sort]);
        *index.entry(id).or_insert_with(|| {
            ids.push(id);
            (ids.len() - 1) as u32
        })
    }
    fn get(&self, sort: SortId, id: Id) -> Option<u32> {
        self.index[sort].get(&id).copied()
    }
}

/// An atom the graph holds: its class, its table and nodes, its known value.
#[derive(Clone, Copy)]
struct AtomRec {
    class: Id,
    table: usize,
    a: u32,
    b: u32,
    value: Option<bool>,
}

/// What one iteration derives, as unions.
#[derive(Default)]
struct Out {
    to_true: Vec<Id>,
    to_false: Vec<Id>,
    merge: Vec<(Id, Id)>,
    /// `(u, g)`: assert the clause `u ⟹ g` (two atoms still unknown).
    implies: Vec<(Id, Id)>,
    /// The known facts contradict the clauses.
    contradiction: bool,
}

/// The applications of `f` in the graph: canonical arguments and class.
fn applications(g: &Graph, f: FuncId) -> Vec<(Vec<Id>, Id)> {
    let mut out = Vec::new();
    let Some(classes) = g.classes_for_op(&Discriminant::FuncApp(f)) else {
        return out;
    };
    let mut seen = HashSet::default();
    for class in classes {
        let class = g.find(class);
        for node in &g[class].nodes {
            if let Symbolic::FuncApp(h, tys, args) = node
                && *h == f
                && tys.is_empty()
            {
                let args: Vec<Id> = args.iter().map(|&a| g.find(a)).collect();
                if seen.insert((args.clone(), class)) {
                    out.push((args, class));
                }
            }
        }
    }
    out
}

/// The set operations `op` in the graph: canonical operands and class.
fn set_ops(g: &Graph, op: SetOp) -> Vec<(Box<[Type]>, Vec<Id>, Id)> {
    let mut out = Vec::new();
    let Some(classes) = g.classes_for_op(&Discriminant::Coll(CollOp::Set(op))) else {
        return out;
    };
    for class in classes {
        let class = g.find(class);
        for node in &g[class].nodes {
            if let Symbolic::Coll(tys, CollOp::Set(o), args) = node
                && *o == op
            {
                out.push((
                    tys.clone(),
                    args.iter().map(|&a| g.find(a)).collect(),
                    class,
                ));
            }
        }
    }
    out
}

struct Grounded {
    nodes: Nodes,
    atoms: Vec<AtomRec>,
    /// Facts that hold beyond the known atoms (set literals).
    facts: Vec<(usize, bool, u32, u32)>,
    fns: Vec<FnTable>,
}

fn ground(g: &Graph, th: &Theory) -> Grounded {
    let mut nodes = Nodes::new(th.sorts.len());
    let mut atoms: Vec<AtomRec> = Vec::new();
    let mut facts = Vec::new();
    let mut fns: Vec<FnTable> = th.fns.iter().map(|_| FnTable::default()).collect();
    let sorts_of = |t: usize| th.rules.tables[t];

    // Relation atoms.
    for (t, kind) in th.tables.iter().enumerate() {
        let TableKind::Rel(f) = kind else { continue };
        let (rs, cs) = sorts_of(t);
        for (args, class) in applications(g, *f) {
            let [x, y] = args[..] else { continue };
            let (a, b) = (nodes.add(rs, x), nodes.add(cs, y));
            atoms.push(AtomRec {
                class,
                table: t,
                a,
                b,
                value: known_bool(g, class),
            });
        }
    }
    // Function applications.
    for (fi, (kind, arg_sorts, res_sort)) in th.fns.iter().enumerate() {
        let FnKind::Func(f) = kind else { continue };
        for (args, class) in applications(g, *f) {
            if args.len() != arg_sorts.len() {
                continue;
            }
            let args: Box<[u32]> = args
                .iter()
                .zip(arg_sorts)
                .map(|(&x, &s)| nodes.add(s, x))
                .collect();
            let res = nodes.add(*res_sort, class);
            fns[fi].push(args, res);
        }
    }
    // Singleton sets whose set is a node already (an argument of a function
    // the clauses use, say).
    for (fi, (kind, arg_sorts, res_sort)) in th.fns.iter().enumerate() {
        let FnKind::Singleton(elem) = kind else {
            continue;
        };
        let Some(classes) = g.classes_for_op(&Discriminant::CollLit(CollKind::Set)) else {
            continue;
        };
        for class in classes {
            let class = g.find(class);
            let Some(res) = nodes.get(*res_sort, class) else {
                continue;
            };
            for node in &g[class].nodes {
                if let Symbolic::CollLit(CollKind::Set, ty, x) = node
                    && **ty == *elem
                {
                    let x = nodes.add(arg_sorts[0], g.find(*x));
                    fns[fi].push(Box::new([x]), res);
                }
            }
        }
    }
    // Memberships and subsets: the atoms over set nodes, and the facts of set
    // literals.
    for (t, kind) in th.tables.iter().enumerate() {
        let (rs, cs) = sorts_of(t);
        match kind {
            TableKind::Rel(_) => {}
            TableKind::Mem => {
                let Some(elem) = set_elem(&th.sorts[cs]) else {
                    continue;
                };
                for (tys, args, class) in set_ops(g, SetOp::Contains) {
                    if tys.first() != Some(elem) {
                        continue;
                    }
                    let Some(s) = nodes.get(cs, args[0]) else {
                        continue;
                    };
                    let x = nodes.add(rs, args[1]);
                    atoms.push(AtomRec {
                        class,
                        table: t,
                        a: x,
                        b: s,
                        value: known_bool(g, class),
                    });
                }
                let sets: Vec<(u32, Vec<Id>)> = nodes.ids[cs]
                    .clone()
                    .into_iter()
                    .enumerate()
                    .filter_map(|(i, s)| Some((i as u32, literal_elems(g, s, 64)?)))
                    .collect();
                for (_, es) in &sets {
                    for &e in es {
                        nodes.add(rs, e);
                    }
                }
                for (s, es) in &sets {
                    for (x, &xid) in nodes.ids[rs].iter().enumerate() {
                        if es.contains(&xid) {
                            facts.push((t, true, x as u32, *s));
                        } else if es.iter().all(|&e| distinct(g, xid, e)) {
                            facts.push((t, false, x as u32, *s));
                        }
                    }
                }
            }
            TableKind::Sub => {
                for (_, args, class) in set_ops(g, SetOp::Subset) {
                    let (Some(a), Some(b)) = (nodes.get(rs, args[0]), nodes.get(cs, args[1]))
                    else {
                        continue;
                    };
                    atoms.push(AtomRec {
                        class,
                        table: t,
                        a,
                        b,
                        value: known_bool(g, class),
                    });
                }
                let sets: Vec<(u32, Vec<Id>)> = nodes.ids[rs]
                    .iter()
                    .enumerate()
                    .filter_map(|(i, &s)| Some((i as u32, literal_elems(g, s, 64)?)))
                    .collect();
                for (a, ea) in &sets {
                    for (b, eb) in &sets {
                        if ea.iter().all(|e| eb.contains(e)) {
                            facts.push((t, true, *a, *b));
                        } else if ea.iter().any(|&e| eb.iter().all(|&f| distinct(g, e, f))) {
                            facts.push((t, false, *a, *b));
                        }
                    }
                }
            }
        }
    }
    Grounded {
        nodes,
        atoms,
        facts,
        fns,
    }
}

// ---------------------------------------------------------------------------
// Derivation
// ---------------------------------------------------------------------------

/// A guard `c` with the unknown atoms asserted under it (`ite(c, U, true)`)
/// and under its negation (`ite(c, true, V)`).
struct Guard {
    class: Id,
    pos: Vec<usize>,
    neg: Vec<usize>,
}

/// The facts asserted under a guard the graph does not decide, by guard.
fn guards(g: &Graph, atoms: &[AtomRec]) -> Vec<Guard> {
    let Some(t) = true_id(g) else {
        return Vec::new();
    };
    let atom_of: HashMap<Id, usize> = atoms
        .iter()
        .enumerate()
        .filter(|(_, a)| a.value.is_none())
        .map(|(i, a)| (a.class, i))
        .collect();
    let mut by: std::collections::BTreeMap<Id, (Vec<usize>, Vec<usize>)> = Default::default();
    for node in &g[t].nodes {
        let Symbolic::Ite([c, x, y]) = node else {
            continue;
        };
        let (c, x, y) = (g.find(*c), g.find(*x), g.find(*y));
        if known_bool(g, c).is_some() {
            continue;
        }
        if known_bool(g, y) == Some(true)
            && let Some(&i) = atom_of.get(&x)
        {
            by.entry(c).or_default().0.push(i);
        } else if known_bool(g, x) == Some(true)
            && let Some(&i) = atom_of.get(&y)
        {
            by.entry(c).or_default().1.push(i);
        }
    }
    by.into_iter()
        .map(|(class, (mut pos, mut neg))| {
            pos.sort_unstable();
            pos.dedup();
            neg.sort_unstable();
            neg.dedup();
            Guard { class, pos, neg }
        })
        .collect()
}

/// What one derivation found, over the indices of its grounding: atoms by
/// position in [`Grounded::atoms`], guards by position in [`guards`]'s list.
/// Independent of e-class ids, so an equal grounding reuses it.
#[derive(Clone, Default)]
struct Derived {
    true_atoms: Vec<usize>,
    false_atoms: Vec<usize>,
    true_guards: Vec<usize>,
    false_guards: Vec<usize>,
    merges: Vec<(SortId, u32, u32)>,
    /// `(u, g)`: the unknown atom `u` implies the unknown atom `g`.
    implies: Vec<(usize, usize)>,
    contradiction: bool,
    /// The distinctness answers the derivation relied on: an equal grounding
    /// reuses it only if the graph still answers them the same way.
    distinct: Vec<(SortId, u32, u32, bool)>,
}

/// A grounding, flattened: two groundings with equal keys derive the same
/// (given the same distinctness answers).
fn key(gr: &Grounded, guards: &[Guard], has_true: bool) -> Vec<u32> {
    let mut k = vec![has_true as u32];
    let list = |k: &mut Vec<u32>, xs: &mut dyn Iterator<Item = u32>| {
        let at = k.len();
        k.push(0);
        k.extend(xs);
        k[at] = (k.len() - at - 1) as u32;
    };
    list(&mut k, &mut gr.nodes.ids.iter().map(|ids| ids.len() as u32));
    list(
        &mut k,
        &mut gr.atoms.iter().flat_map(|a| {
            let v = match a.value {
                None => 0,
                Some(false) => 1,
                Some(true) => 2,
            };
            [a.table as u32, a.a, a.b, v]
        }),
    );
    list(
        &mut k,
        &mut gr
            .facts
            .iter()
            .flat_map(|&(t, pos, a, b)| [t as u32, pos as u32, a, b]),
    );
    for f in &gr.fns {
        list(
            &mut k,
            &mut f
                .tuples()
                .iter()
                .flat_map(|(args, res)| args.iter().copied().chain([*res])),
        );
    }
    for gd in guards {
        list(&mut k, &mut gd.pos.iter().map(|&i| i as u32));
        list(&mut k, &mut gd.neg.iter().map(|&i| i as u32));
    }
    k
}

fn derive(g: &Graph, th: &Theory, cache: &Cache) -> Out {
    let gr = ground(g, th);
    if gr.atoms.is_empty() {
        return Out::default();
    }
    let guards = guards(g, &gr.atoms);
    let k = key(&gr, &guards, true_id(g).is_some());
    let ids = &gr.nodes.ids;
    let still_valid = |d: &Derived| {
        d.distinct
            .iter()
            .all(|&(s, a, b, v)| distinct(g, ids[s][a as usize], ids[s][b as usize]) == v)
    };
    let hit = cache
        .lock()
        .expect("relation cache lock")
        .iter()
        .find(|(ck, d)| *ck == k && still_valid(d))
        .map(|(_, d)| d.clone());
    let d = match hit {
        Some(d) => d,
        None => {
            let d = derive_indexed(g, &gr, &guards, th);
            let mut c = cache.lock().expect("relation cache lock");
            if c.len() >= CACHE_SIZE {
                c.pop_front();
            }
            c.push_back((k, d.clone()));
            d
        }
    };
    to_unions(g, &gr, &guards, &d)
}

/// Translate a derivation back to e-classes.
fn to_unions(g: &Graph, gr: &Grounded, guards: &[Guard], d: &Derived) -> Out {
    let mut out = Out {
        contradiction: d.contradiction,
        ..Out::default()
    };
    if d.contradiction {
        return out;
    }
    let atoms = &gr.atoms;
    out.to_true
        .extend(d.true_atoms.iter().map(|&i| atoms[i].class));
    out.to_true
        .extend(d.true_guards.iter().map(|&i| guards[i].class));
    out.to_false
        .extend(d.false_atoms.iter().map(|&i| atoms[i].class));
    out.to_false
        .extend(d.false_guards.iter().map(|&i| guards[i].class));
    let ids = &gr.nodes.ids;
    out.merge.extend(
        d.merges
            .iter()
            .map(|&(s, a, b)| (ids[s][a as usize], ids[s][b as usize])),
    );
    if let Some(t) = true_id(g) {
        for &(u, gl) in &d.implies {
            let (u, gl) = (atoms[u].class, atoms[gl].class);
            let known = g
                .lookup(Symbolic::Ite([u, gl, t]))
                .is_some_and(|c| known_bool(g, c) == Some(true));
            if !known {
                out.implies.push((u, gl));
            }
        }
    }
    out
}

fn derive_indexed(g: &Graph, gr: &Grounded, guards: &[Guard], th: &Theory) -> Derived {
    let mut out = Derived::default();
    let Grounded {
        nodes,
        atoms,
        facts,
        fns,
    } = gr;
    let sizes: Vec<usize> = nodes.ids.iter().map(Vec::len).collect();
    let ids = &nodes.ids;
    let ground = Ground::new(sizes, fns, |s, a, b| {
        distinct(g, ids[s][a as usize], ids[s][b as usize])
    });
    let mut e = Engine::new(&th.rules, &ground);
    for at in atoms {
        if let Some(v) = at.value {
            e.insert(at.table, v, at.a, at.b);
        }
    }
    for &(t, pos, a, b) in facts {
        e.insert(t, pos, a, b);
    }
    e.seed();
    e.run(usize::MAX);
    if e.conflict() {
        out.contradiction = true;
        out.distinct = ground.distinct_queries();
        return out;
    }

    let mut decided: HashSet<usize> = HashSet::default();
    for (i, at) in atoms.iter().enumerate() {
        if at.value.is_some() {
            continue;
        }
        if e.holds(at.table, true, at.a, at.b) {
            out.true_atoms.push(i);
            decided.insert(i);
        } else if e.holds(at.table, false, at.a, at.b) {
            out.false_atoms.push(i);
            decided.insert(i);
        }
    }
    out.merges.extend_from_slice(e.merges());

    // The atoms still unknown, by (table, a, b).
    let unknown: Vec<usize> = (0..atoms.len())
        .filter(|i| atoms[*i].value.is_none() && !decided.contains(i))
        .collect();
    let mut by_fact: HashMap<(usize, u32, u32), Vec<usize>> = HashMap::default();
    for &i in &unknown {
        let at = atoms[i];
        by_fact.entry((at.table, at.a, at.b)).or_default().push(i);
    }
    let mut spent = 0usize;

    // Probe each unknown atom asserted under a guard: the only ones a path
    // condition can make true without the closure seeing it as a fact.
    // (Probing every unknown atom re-derives, each iteration, mostly the
    // clauses already asserted: on the Nagini benchmarks it cost more than
    // the rest of the verification, for no verdict.)
    let has_true = true_id(g).is_some();
    let guarded: HashSet<usize> = guards
        .iter()
        .flat_map(|gd| gd.pos.iter().chain(&gd.neg).copied())
        .collect();
    for &u in unknown.iter().filter(|u| guarded.contains(u)) {
        if spent > TOTAL_PROBE_BUDGET {
            break;
        }
        let at = atoms[u];
        let mark = e.mark();
        e.insert(at.table, true, at.a, at.b);
        let done = e.run(PROBE_BUDGET);
        spent += e.since(mark).len();
        if done && e.conflict() {
            out.false_atoms.push(u);
        } else if done && has_true {
            for &(tb, pos, a, b) in e.since(mark) {
                if !pos {
                    continue;
                }
                for &gi in by_fact.get(&(tb, a, b)).into_iter().flatten() {
                    if gi != u && atoms[gi].class != at.class {
                        out.implies.push((u, gi));
                    }
                }
            }
        }
        e.rollback(mark);
    }

    // One-literal case split over guarded facts: assume an arm's atoms;
    // `None` if it conflicts, else what it derives about the unknown atoms
    // (`None` too if the probe ran out).
    let arm = |e: &mut Engine, assumed: &[usize], spent: &mut usize| {
        let mark = e.mark();
        for &i in assumed {
            e.insert(atoms[i].table, true, atoms[i].a, atoms[i].b);
        }
        let done = e.run(PROBE_BUDGET);
        *spent += e.since(mark).len();
        let res = if !done {
            None
        } else if e.conflict() {
            Some(None)
        } else {
            let mut d: HashSet<(usize, bool)> = HashSet::default();
            for &(tb, pos, a, b) in e.since(mark) {
                for &gi in by_fact.get(&(tb, a, b)).into_iter().flatten() {
                    d.insert((gi, pos));
                }
            }
            Some(Some(d))
        };
        e.rollback(mark);
        res
    };
    for (gi, gd) in guards.iter().enumerate() {
        if spent > TOTAL_PROBE_BUDGET {
            break;
        }
        let p = if gd.pos.is_empty() {
            None
        } else {
            arm(&mut e, &gd.pos, &mut spent)
        };
        let n = if gd.neg.is_empty() {
            None
        } else {
            arm(&mut e, &gd.neg, &mut spent)
        };
        match (p, n) {
            (Some(None), Some(None)) => out.contradiction = true,
            (Some(None), _) => out.false_guards.push(gi),
            (_, Some(None)) => out.true_guards.push(gi),
            (Some(Some(dp)), Some(Some(dn))) => {
                for &(ai, v) in dp.intersection(&dn) {
                    if v {
                        out.true_atoms.push(ai);
                    } else {
                        out.false_atoms.push(ai);
                    }
                }
            }
            _ => {}
        }
    }
    out.distinct = ground.distinct_queries();
    out
}

/// The derivations of recent groundings, most recent last: saturation calls
/// the searcher every iteration, and the relations seldom change between
/// them.
type Cache = std::sync::Mutex<std::collections::VecDeque<(Vec<u32>, Derived)>>;

/// How many groundings [`Cache`] remembers.
const CACHE_SIZE: usize = 16;

// ---------------------------------------------------------------------------
// The rule
// ---------------------------------------------------------------------------

fn var(name: &str) -> Var {
    name.parse().expect("pattern var")
}

/// Computes the derivations; one match per union, the target in the subst:
/// `?t` / `?f` mark a union with `true` / `false`, `?o` a class, `?i` the goal
/// of an implication.
#[derive(Clone)]
struct ClosureSearcher {
    theory: Arc<Theory>,
    cache: Arc<Cache>,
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
            // Union `true` with `false`: the path is dead.
            if let Some(t) = true_id(g) {
                push(t, "?f", t);
            }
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
