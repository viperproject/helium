//! Which quantifiers are asserted, and at which type arguments.

use super::classes::{class_const, class_fact};
use super::expr::Expr;
use super::quantifiers::{
    CHECKED_EVERYWHERE, FUNCTION_AXIOM_WEIGHT, PROGRAM_WEIGHT, forall_to_smt,
};
use super::unique::assert_unique_sorts;
use crate::dhash::{HashMap, HashSet};
use crate::verify::context::VerifyContext;
use crate::verify::egraph::Id;
use crate::verify::lang::{FuncId, RecipeId, Symbolic};
use crate::verify::rewrite::{AxiomInst, AxiomPure, PreparedTerm, TermHead};
use crate::verify::smt::{Sort, Term};
use crate::vmir::Type;

/// Assert the axioms of the types that the translation has met by now: a
/// sort's unique constants differ, and what the collections' operations mean.
/// They stay, unlike a program's quantifiers, so every sync looks for new types.
pub(super) fn assert_type_axioms(ctxt: &mut VerifyContext) {
    assert_unique_sorts(ctxt);
    instantiate_coll_axioms(ctxt);
}

/// Assert each collection axiom at every type it has not been asserted at yet
/// among those [`forall_type_args`] finds. They are all the solver knows about
/// collections (see `coll_apply`).
fn instantiate_coll_axioms(ctxt: &mut VerifyContext) {
    for i in ctxt.smt.coll_axiom_nodes.clone() {
        for tys in forall_type_args(ctxt, i) {
            let key = (i, tys);
            if ctxt.smt.coll_axiom_instances.contains(&key) {
                continue;
            }
            let fact = forall_fact(ctxt, i, &key.1);
            ctxt.smt.assert(&fact);
            ctxt.smt.coll_axiom_instances.insert(key);
        }
    }
}

/// Whether the context has a program quantifier for [`foralls_and_functions`].
pub(super) fn has_program_foralls(ctxt: &VerifyContext) -> bool {
    !ctxt.smt.program_foralls.is_empty()
}

/// Every program quantifier, at every type [`forall_type_args`] finds, with what their
/// instances can use: which of the calls in them are known to be allowed, and what the
/// functions they call mean ([`reachable_axioms`]). For the retry of a query that the solver
/// failed without them, which asserts them in a scope of its own, so that a quantifier that
/// loops costs only the queries that needed it.
///
/// Call it outside of that scope: it asserts the axioms of the types that only these
/// quantifiers mention. A generic quantifier is told at the types that were met before it, and
/// so at those that only a later one or a function mentions from the next question on
/// (`known_limitations/quantifiers/generic_axiom_at_a_type_told_later.vpr`).
pub(super) fn foralls_and_functions(ctxt: &mut VerifyContext) -> Vec<Term> {
    let foralls = ctxt.smt.program_foralls.clone();
    let recipes = foralls.iter().map(|&i| forall_node(ctxt, i).0).collect();
    let mut facts = Vec::new();
    for i in foralls {
        for tys in forall_type_args(ctxt, i) {
            facts.push(forall_fact(ctxt, i, &tys));
        }
    }
    for rid in reachable_axioms(ctxt, recipes) {
        let weight = FUNCTION_AXIOM_WEIGHT;
        let axiom = forall_to_smt(ctxt, rid, &[], &[], weight, Some(CHECKED_EVERYWHERE));
        facts.push(axiom.says);
    }
    assert_type_axioms(ctxt);
    facts
}

/// The axioms of the functions that an instance of `recipes` can call: those of the functions
/// and tokens that appear in `recipes`, then those that appear in these axioms, and so on. They
/// are the ones the e-graph would state at the same calls (`rewrite::function`), except for
/// the [endless](crate::verify::quant::RecipeTable::endless) definitions: of such a function
/// the solver knows the body only at the calls that the e-graph has unfolded.
///
/// Telling Z3 the axioms of all functions instead proves nothing more on three large files of
/// VerifiedSCION, loses members in two of them, and costs 1.5 to 2.5 times as much: Z3 spends
/// two to four times as many steps on the goals that it does not prove.
fn reachable_axioms(ctxt: &VerifyContext, mut recipes: Vec<RecipeId>) -> Vec<RecipeId> {
    let table = &ctxt.alloc.recipes;
    let mut about: HashMap<FuncId, Vec<RecipeId>> = HashMap::default();
    for (f, rid) in ctxt.egraph.stated_axioms() {
        about.entry(f).or_default().push(rid);
    }
    let mut found = Vec::new();
    let mut seen: HashSet<RecipeId> = recipes.iter().copied().collect();
    while let Some(rid) = recipes.pop() {
        let mut applied: Vec<FuncId> = Vec::new();
        for inst in &table.get(rid).insts {
            match inst {
                AxiomInst::Val(AxiomPure::App { func, .. }) => applied.push(*func),
                AxiomInst::Forall { recipe, .. } if seen.insert(*recipe) => recipes.push(*recipe),
                _ => {}
            }
        }
        let calls = table.calls(rid).into_iter().flat_map(|calls| &calls.calls);
        applied.extend(calls.map(|call| call.token));
        for axiom in applied.iter().filter_map(|f| about.remove(f)).flatten() {
            if !table.endless.contains(&axiom) && seen.insert(axiom) {
                found.push(axiom);
                recipes.push(axiom);
            }
        }
    }
    found
}

/// The recipe, the type arguments and the captures of the `Forall` node with
/// index `i`.
fn forall_node(ctxt: &VerifyContext, i: usize) -> (RecipeId, Box<[Type]>, Box<[Id]>) {
    let Symbolic::Forall(rid, tys, caps) = ctxt.egraph.term(Id::from(i)) else {
        panic!("node {i} is listed as a quantifier but is not one");
    };
    (rid, tys, caps)
}

/// `c == ∀…` for the `Forall` node with index `i` at the ground type
/// arguments `tys`, its class constant `c`, and what is known about the calls in it,
/// behind its token as in the e-graph.
fn forall_fact(ctxt: &mut VerifyContext, i: usize, tys: &[Type]) -> Term {
    let id = Id::from(i);
    let (rid, payload, caps) = forall_node(ctxt, i);
    let checked = calls_checked(ctxt, rid, payload, &caps);
    let q = forall_to_smt(ctxt, rid, tys, &caps, PROGRAM_WEIGHT, checked.as_ref());
    let says = class_fact(ctxt, id, &Expr::bool(q.says));
    Term::and([says].into_iter().chain(q.calls).collect::<Vec<_>>())
}

/// The token that says where the calls of quantifier `rid` were checked. `None` if it makes
/// none, or if nobody has checked them for these captures: the heap evaluates the condition of
/// a permission again where it rebuilds a snapshot or reads a set at a location, with the
/// quantifiers in it.
fn calls_checked(
    ctxt: &mut VerifyContext,
    rid: RecipeId,
    tys: Box<[Type]>,
    caps: &[Id],
) -> Option<Term> {
    let checked = ctxt.alloc.recipes.calls(rid)?.checked;
    let token = Symbolic::FuncApp(checked, tys, caps.into());
    let token = ctxt.egraph.lookup(&token)?;
    Some(class_const(ctxt, token).of_sort(&Sort::Bool))
}

/// The ground type arguments to instantiate the `Forall` node with index `i`
/// at: its own payload when that is ground, and otherwise every completion of
/// it under which one of the quantifier's type patterns names a type the
/// translation has met, which are the only types a solver could match its
/// triggers at. The patterns are its binder types and the collection types its
/// trigger heads apply to (matched against the declared sorts), and the type
/// arguments of its function heads (matched against the declared
/// instantiations). A bare type parameter is no pattern: it would match every
/// sort, and an instance at `Seq<T>` declares `Seq<Seq<T>>`, so the set would
/// never stop growing.
fn forall_type_args(ctxt: &VerifyContext, i: usize) -> Vec<Box<[Type]>> {
    let (rid, payload, _) = forall_node(ctxt, i);
    let open = |t: &Type| {
        let mut g = crate::dhash::HashSet::default();
        t.collect_generics(&mut g);
        !g.is_empty()
    };
    if !payload.iter().any(open) {
        return vec![payload];
    }
    let recipe = ctxt.alloc.recipes.get(rid);
    // What a match must agree with: the entries an enclosing instance fixed.
    let fixed: Vec<Option<Type>> = payload
        .iter()
        .map(|t| (!open(t)).then(|| t.clone()))
        .collect();
    let mut sort_pats: Vec<Type> = recipe.bound.to_vec();
    let mut func_pats: Vec<(FuncId, Box<[Type]>)> = Vec::new();
    for t in recipe.groups.iter().flatten() {
        collect_trigger_patterns(&t.term, &mut sort_pats, &mut func_pats);
    }
    let complete = |b: Vec<Option<Type>>| -> Option<Box<[Type]>> { b.into_iter().collect() };
    let mut out: Vec<Box<[Type]>> = Vec::new();
    let mut add = |tys: Box<[Type]>| {
        if !out.contains(&tys) {
            out.push(tys);
        }
    };
    for pat in sort_pats.iter().map(|p| p.subst_generics(&payload)) {
        if matches!(pat, Type::Generic(_)) || !open(&pat) {
            continue;
        }
        for ty in ctxt.smt.sorts.keys() {
            let mut b = fixed.clone();
            if pat.match_generics(ty, &mut b)
                && let Some(tys) = complete(b)
            {
                add(tys);
            }
        }
    }
    for (f, pats) in &func_pats {
        let pats: Vec<Type> = pats.iter().map(|p| p.subst_generics(&payload)).collect();
        let Some(insts) = ctxt.smt.func_cache.get(f) else {
            continue;
        };
        for inst in insts.keys() {
            let mut b = fixed.clone();
            if pats.len() == inst.len()
                && pats
                    .iter()
                    .zip(inst.iter())
                    .all(|(p, t)| p.match_generics(t, &mut b))
                && let Some(tys) = complete(b)
            {
                add(tys);
            }
        }
    }
    out
}

/// The type patterns of a trigger term (see [`forall_type_args`]): the
/// collection type each collection head applies to, and each function head's type
/// arguments.
fn collect_trigger_patterns(
    term: &PreparedTerm,
    sorts: &mut Vec<Type>,
    funcs: &mut Vec<(FuncId, Box<[Type]>)>,
) {
    let PreparedTerm::App { head, args } = term else {
        return;
    };
    match head {
        TermHead::Func { func, type_args } => funcs.push((*func, type_args.clone())),
        TermHead::Coll(tys, op) => sorts.push(Type::coll(op.kind(), op.coll_tys(tys))),
        TermHead::CollLit(kind, elem_ty) => sorts.push(Type::coll(*kind, [elem_ty.clone()])),
    }
    for arg in args {
        collect_trigger_patterns(arg, sorts, funcs);
    }
}
