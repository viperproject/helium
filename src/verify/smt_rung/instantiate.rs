//! Which quantifiers are asserted, and at which type arguments.

use super::classes::{class_const, class_fact};
use super::expr::Expr;
use super::quantifiers::{Says, forall_to_smt};
use crate::dhash::HashSet;
use crate::verify::context::VerifyContext;
use crate::verify::egraph::Id;
use crate::verify::lang::{FuncId, Symbolic};
use crate::verify::rewrite::{PreparedTerm, TermHead};
use crate::verify::smt::{Op, Sort, Term};
use crate::vmir::Type;
use crate::vmir::visit::VmirVisitable;

/// Assert each collection axiom at every type it has not been asserted at yet
/// among those [`forall_type_args`] finds. The axioms are all the solver knows about
/// collections (see `coll_apply`), so they are asserted for good, unlike a
/// program's quantifiers. A new element type shows up as the translation
/// meets it, so every sync looks again.
pub(super) fn instantiate_coll_axioms(ctxt: &mut VerifyContext) {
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

/// Whether the context has a program quantifier for [`assert_program_foralls`].
pub(super) fn has_program_foralls(ctxt: &VerifyContext) -> bool {
    !ctxt.smt.program_foralls.is_empty()
}

/// Whether `ty` is a type that the program writes, or one type constructor around such
/// types. A type without type arguments counts as written: a program has only so many. `ty`
/// has no type parameter, since the solver knows none.
///
/// Asserted at `T`, a quantifier may mention `L[T]` and `R[T]`. The next one would be
/// asserted at these as well, and so the types would double with every quantifier, or grow
/// with every query: `size(t) == 1 + size(up(t))` with `up(t: Tower[T]): Tower[Pair[T, T]]`.
/// With this bound there are polynomially many, for a fixed number of type parameters. The
/// number is Silicon's (`tcThreshold` in `DomainInstances.scala` of Silver), but the depth of
/// a type is that of its deepest argument, not of its last one.
fn near(written: &HashSet<Type>, ty: &Type) -> bool {
    let is_written = |ty: &Type| ty.args().is_empty() || written.contains(ty);
    is_written(ty) || ty.args().iter().all(is_written)
}

/// Assert every program quantifier, at every type [`forall_type_args`] finds that is
/// [`near`] those that the program writes: the retry of a query the solver failed without
/// them. The caller opens a solver scope first and closes it after the query, so a
/// quantifier that loops costs only the queries that needed it.
pub(super) fn assert_program_foralls(ctxt: &mut VerifyContext) {
    let written = (ctxt.written_types).expect("only a unit asks with the program's quantifiers");
    for i in ctxt.smt.program_foralls.clone() {
        for tys in forall_type_args(ctxt, i) {
            if !tys.iter().all(|ty| near(written, ty)) {
                continue;
            }
            let quantifier = forall_fact(ctxt, i, &tys);
            let shown = shown_fact(ctxt, i, &tys);
            ctxt.smt.assert(&quantifier);
            if let Some(shown) = shown {
                ctxt.smt.assert(&shown);
            }
        }
    }
}

/// `checked ==> ∀…` for the `Forall` node with index `i`: what the check of its body has
/// shown about its calls ([`Says::Shown`]), behind the token that says that it was checked.
/// In the e-graph each instance states it. `None` if there is nothing to say, or the body
/// was not checked.
fn shown_fact(ctxt: &mut VerifyContext, i: usize, tys: &[Type]) -> Option<Term> {
    let Symbolic::Forall(rid, payload, caps) = ctxt.egraph.term(Id::from(i)) else {
        panic!("node {i} is listed as a quantifier but is not one");
    };
    let checked = {
        let calls = ctxt.alloc.recipes.calls(rid)?;
        calls.shown().next()?;
        calls.checked
    };
    let checked = Symbolic::FuncApp(checked, payload, caps.clone());
    let checked = ctxt.egraph.lookup(&checked)?;
    let shown = forall_to_smt(ctxt, rid, tys, &caps, Says::Shown);
    let checked = class_const(ctxt, checked).of_sort(&Sort::Bool);
    Some(Term::op(Op::Implies, [checked, shown]))
}

/// `c == ∀…` for the `Forall` node with index `i` at the ground type
/// arguments `tys`, its class constant `c`.
fn forall_fact(ctxt: &mut VerifyContext, i: usize, tys: &[Type]) -> Term {
    let id = Id::from(i);
    let Symbolic::Forall(rid, _, caps) = ctxt.egraph.term(id) else {
        panic!("node {i} is listed as a quantifier but is not one");
    };
    let q = forall_to_smt(ctxt, rid, tys, &caps, Says::Body);
    class_fact(ctxt, id, &Expr::bool(q))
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
    let Symbolic::Forall(rid, payload, _) = &ctxt.egraph.term(Id::from(i)) else {
        panic!("node {i} is listed as a quantifier but is not one");
    };
    if !payload.iter().any(Type::is_open) {
        return vec![payload.clone()];
    }
    let recipe = ctxt.alloc.recipes.get(*rid);
    // What a match must agree with: the entries an enclosing instance fixed.
    let fixed: Vec<Option<Type>> = payload
        .iter()
        .map(|t| (!t.is_open()).then(|| t.clone()))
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
    for pat in sort_pats.iter().map(|p| p.subst_generics(payload)) {
        if matches!(pat, Type::Generic(_)) || !pat.is_open() {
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
        let pats: Vec<Type> = pats.iter().map(|p| p.subst_generics(payload)).collect();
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
