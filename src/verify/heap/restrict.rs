//! A snapshot names a quantified footprint slot of its resource by the slot's
//! values **on its locations only**.
//!
//! # The locations of a slot
//!
//! `locs(seeds)`, one function per slot, over those of the resource's arguments
//! and of its earlier slots' values that the slot's set depends on
//! ([`Locations`]): the locations of which the set holds a positive amount.
//! `restrict(m, S)` is the map `m` on the locations `S`, and a fixed value elsewhere.
//! Minted with the resource's certificate, and defined by a closed quantifier, which
//! holds in every later unit that names them (`rewrite::install_definition`):
//!
//! ```text
//! forall m, seeds, xs :: {lookup(restrict(m, locs(seeds)), f(e(seeds, xs)))}
//!     0 < p(seeds, xs)  ==>
//!         lookup(restrict(m, locs(seeds)), f(e(seeds, xs))) == lookup(m, f(e(seeds, xs)))
//! ```
//!
//! where `f(e(seeds, xs))` is the slot's location at the binding `xs` and `p` its
//! amount in the body, without a `wildcard` in front.
//!
//! With the bare map in a snapshot, two snapshots would be equal only where their
//! maps are equal everywhere. That is wrong in both directions: two shares of a
//! predicate have one value, so it would follow that locations that the
//! predicate does not hold are equal, too; and two calls of a function would
//! differ in what the function cannot read.
//!
//! # A set and its parts
//!
//! `within(S, T)` says that `S` is a part of `T`, and `covers(m, S)` that the holders with the
//! map `m` hold all of `S`. If `m` is itself restricted, to `T`, then `S` is a part of `T`
//! (`builtin_axioms::value_map`):
//!
//! ```text
//! covers(restrict(m, T), S)  ==>  within(S, T)
//! within(S, T)               ==>  restrict(restrict(m, T), S) == restrict(m, S)
//! ```
//!
//! `covers` is stated where that was checked, under the path condition there: at a `fold`,
//! at a call, also of a quantifier's body, and for what a quantifier with a name reads. A
//! call behind a condition would so keep its value only where the condition is known. But
//! whether `S` is a part of `T` does not depend on what is held. So if the holder is a
//! slot itself, with the locations `T`, then this is asked first, and `within(S, T)` is
//! stated without the condition of the call ([`Heap::part_of`]).
//!
//! So a function of some locations keeps its value when they are folded, however
//! the predicate describes them ([`folded`]). The map of an `unfold` is the
//! snapshot's, which is restricted to the slot's locations already ([`unfolded`]).
//!
//! Why this is true: take a map as a function on all locations together with a
//! domain. `restrict(m, S)` has the values of `m` on `S`, fixed ones elsewhere, and the
//! domain `dom(m) ∩ S`; `covers(m, S)` is `S ⊆ dom(m)`. The locations of a held set are
//! always in the domain of its map: a new map's is everything, and an `unfold`
//! gives a snapshot's, for which the `fold` checked it.
//!
//! # Quantifiers
//!
//! A quantifier that reads the heap captures the maps it reads, so after a `fold` the one
//! in a function's body is over another map than the caller's. Its value depends on a map
//! only at the locations `R` that its body reads through it. So where it is stated, it is
//! also given a name that has only these ([`name_by_reads`]):
//!
//! ```text
//! (forall xs :: body(xs, m))  ==  forall_value(captures, restrict(m, R(captures)))
//! ```
//!
//! With several reads, which locations one of them reads can depend on what was read before
//! it. So `R` of a later read has the captures and all earlier `restrict(m, R)`, as one term
//! that every read adds a step to
//! ([`QuantifierName`](crate::verify::func_registry::QuantifierName)).
//!
//! All these functions are the quantifier's own, and nothing else is known of them. The body was
//! checked to read only what is held, so `covers(m, R)`, and the names of the two are one
//! term as the snapshots of two calls are. The body of a function or predicate names each of
//! its quantifiers. These are verified before the methods and their contracts, which name only
//! a quantifier that has a name by then: nothing else compares it over two maps.
//!
//! # Relating two calls
//!
//! The terms alone never make two snapshots equal when their maps differ.
//! [`relate_call_snapshot`] does: a call's snapshot is compared with the
//! snapshots of earlier calls of the same resource on the same arguments, and
//! where every member that differs is a quantified slot whose maps agree on
//! its locations (proven at a fresh binding, so the goal is ground), the two
//! snapshots are assumed equal under the call's path condition.
//!
//! [`Heap::part_of`]: crate::verify::heap::Heap::part_of

use crate::verify::egraph::Id;
use std::rc::Rc;
use std::sync::Arc;

use crate::verify::cert::{BodyRecipe, SeedRef, map_operands};
use crate::verify::context::{Effort, VerifyContext};
use crate::verify::error::VerifyError;
use crate::verify::heap::LocationKind;
use crate::verify::heap::amount::application;
use crate::verify::heap::interface::{Captures, Value};
use crate::verify::heap::quantified_permissions::{eval_qp_instance, fresh_binders, positive};
use crate::verify::heap::value::{Map, emit};
use crate::verify::lang::{FuncId, RecipeId, Symbolic};
use crate::verify::quant::{Canonical, QuantRecipe, Resolved, Stand, intern_nested, splice};
use crate::verify::rewrite::{AxiomInst, AxiomPure, PreparedTerm, PreparedTrigger};
use crate::vmir::{self, BinOp, InstKind, MemberId, PermInst, Polarity, Type, Val};

/// The locations of a quantified footprint slot, as a function of the call
/// (see the module docs).
#[derive(Clone)]
pub(crate) struct Locations {
    func: FuncId,
    /// Its arguments.
    seeds: Vec<SeedRef>,
    /// What `restrict` is on them.
    def: RecipeId,
}

impl Locations {
    /// The locations of the slot that the set `q` at the captures `caps` becomes, in
    /// the walk of its resource, whose parameters have the types `params`. `captured` are the
    /// recipes of all it captures.
    pub(crate) fn new<'c>(
        ctx: &mut VerifyContext<'_>,
        q: &vmir::QuantChunks,
        caps: &Captures,
        captured: impl Iterator<Item = &'c Val>,
        params: &[Type],
    ) -> Result<Self, VerifyError> {
        let rb = ctx
            .recipe
            .as_ref()
            .expect("a resource walk builds a recipe");
        let captured = captured
            .map(|v| rb.slice(v))
            .collect::<Result<Vec<BodyRecipe>, _>>()?;
        let mut seeds: Vec<SeedRef> = Vec::new();
        for seed in captured.iter().flat_map(|r| &r.seed_refs) {
            if !seeds.contains(seed) {
                seeds.push(*seed);
            }
        }
        let slots = rb.slot_types();
        let types = seeds
            .iter()
            .map(|s| s.resolve(params, &slots, &[]))
            .collect();
        let func = ctx
            .alloc
            .slot_locations(types, Type::Locations(Box::new(q.loc_ty.clone())));
        let def = define(ctx, q, caps, &captured, func, &seeds, params, &slots)?;
        Ok(Locations { func, seeds, def })
    }

    /// The function that names them, and the quantifier that says what `restrict` is on them.
    pub(crate) fn definition(&self) -> (FuncId, RecipeId) {
        (self.func, self.def)
    }

    /// Whether they are named by the value of the slot `i`.
    pub(crate) fn names_slot(&self, i: usize) -> bool {
        (self.seeds.iter()).any(|s| matches!(s, SeedRef::SlotValue(j) if *j == i))
    }

    /// The locations at a call: the function and its arguments, among those of the
    /// call and the `values` of the slots before this one.
    pub(crate) fn at<T: Clone>(&self, args: &[T], values: &[T]) -> (FuncId, Vec<T>) {
        let seeds = self.seeds.iter().map(|s| s.resolve(args, values, &[]));
        (self.func, seeds.collect())
    }

    /// [`Self::at`] as a term, with its recipe in a certificate walk.
    pub(crate) fn term(
        &self,
        ctx: &mut VerifyContext<'_>,
        args: &[Value],
        values: &[Value],
    ) -> Value {
        let (func, args) = self.at(args, values);
        apply(ctx, func, &args)
    }

    /// Whether the locations at a call are those of the set that the call takes or gives,
    /// whatever is true there: the set is made from the slots' `values`, and the term has the
    /// values `named` of the snapshot. Under the path condition the two are the same, but
    /// elsewhere they may differ.
    pub(crate) fn is_exact(
        &self,
        ctx: &VerifyContext<'_>,
        args: &[Id],
        values: &[Id],
        named: &[Id],
    ) -> bool {
        self.seeds.iter().all(|s| {
            let [of_set, of_term] = [values, named].map(|v| s.resolve(args, v, &[]));
            ctx.egraph.find(of_set) == ctx.egraph.find(of_term)
        })
    }
}

/// `restrict(map, locs)`, with its recipe in a certificate walk.
pub(crate) fn restricted(
    ctx: &mut VerifyContext<'_>,
    kind: &LocationKind,
    map: &Value,
    locs: &Value,
) -> Value {
    let restrict = ctx.alloc.value_map(kind).restrict;
    apply(ctx, restrict, &[map.clone(), locs.clone()])
}

/// What the snapshot has for a slot when the holders with the map `map` were found to hold all
/// of its locations `locs` under `pc` (in a certificate walk `pc_r`).
pub(crate) fn folded(
    ctx: &mut VerifyContext<'_>,
    kind: &LocationKind,
    map: &Value,
    locs: &Value,
    pc: &[(Id, Polarity)],
    pc_r: Option<&[(Val, Polarity)]>,
) -> Value {
    let func = ctx.alloc.value_map(kind).covers;
    let args = Box::new([map.id, locs.id]);
    let covers = ctx.add(Symbolic::FuncApp(func, Box::new([]), args));
    ctx.assume_guarded(covers, pc.iter().rev().copied());
    if let (Some(map), Some(locs), Some(pc)) = (&map.recipe, &locs.recipe, pc_r) {
        let rb = ctx.recipe.as_mut().expect("in a certificate walk");
        let args = vec![map.clone(), locs.clone()];
        rb.emit_token(func, Vec::new(), args, pc.to_vec());
    }
    restricted(ctx, kind, map, locs)
}

/// The path condition `pc`, in recipe space `pc_r`, as one condition. Each literal is a step
/// around the ones before it, so the path conditions of many quantifiers in one body, each
/// behind the last, are together as large as the longest.
#[allow(clippy::type_complexity)]
fn as_one_condition(
    ctx: &mut VerifyContext<'_>,
    pc: &[(Id, Polarity)],
    pc_r: Option<&[(Val, Polarity)]>,
) -> (Vec<(Id, Polarity)>, Option<Vec<(Val, Polarity)>>) {
    let mut all = expr!(ctx, true);
    for &(c, p) in pc {
        all = match p {
            Polarity::Positive => expr!(ctx, if {c} then {all} else false),
            Polarity::Negative => expr!(ctx, if {c} then false else {all}),
        };
    }
    let pc_r = pc_r.map(|pc_r| {
        let all = pc_r.iter().fold(vmir::TRUE, |all, (c, p)| {
            let (then, els) = match p {
                Polarity::Positive => (all, vmir::FALSE),
                Polarity::Negative => (vmir::FALSE, all),
            };
            emit(ctx, AxiomPure::Ternary(c.clone(), then, els))
        });
        vec![(all, Polarity::Positive)]
    });
    (vec![(all, Polarity::Positive)], pc_r)
}

/// States that the value of the quantifier `forall`, over the captured `temps` and what
/// stands for its `reads`, depends on a captured map only at the locations that its body
/// reads through it (see the module docs), and that the map's holders have these under `pc`
/// (in a certificate walk `pc_r`), which the check of the body has shown.
pub(crate) fn name_by_reads(
    ctx: &mut VerifyContext<'_>,
    quantifier: RecipeId,
    forall: &Value,
    temps: Vec<(Value, Type)>,
    reads: &Resolved,
    pc: &[(Id, Polarity)],
    pc_r: Option<&[(Val, Polarity)]>,
) {
    // In the order of the body: which locations are read can depend on what was read before.
    let mut stands: Vec<(usize, &LocationKind, Stand, &Option<Val>)> = (reads.reads.iter())
        .map(|r| (r.temp, &r.kind, r.stand, &r.recipe))
        .collect();
    for call in reads.calls.iter() {
        let slots = call.slots.iter();
        stands.extend(slots.map(|s| (call.temp, &s.kind, s.stand, &s.recipe)));
    }
    stands.sort_by_key(|&(temp, ..)| temp);
    if !stands
        .iter()
        .any(|(.., stand, _)| matches!(stand, Stand::Map(_)))
    {
        return;
    }
    let (temps, types): (Vec<Value>, Vec<Type>) = temps.into_iter().unzip();
    let kinds = stands.iter();
    let kinds = kinds.map(|&(_, kind, stand, _)| (kind.clone(), matches!(stand, Stand::Map(_))));
    // A method and its contract take the name that a function or predicate has made.
    let mint = ctx.recipe.is_some() && ctx.amounts == vmir::Amounts::PerShare;
    let name = (ctx.alloc).quantifier_name(quantifier, types, kinds.collect(), mint);
    let Some(name) = name else {
        return;
    };
    let (pc, pc_r) = as_one_condition(ctx, pc, pc_r);
    let (pc, pc_r) = (&pc[..], pc_r.as_deref());
    let mut so_far = apply(ctx, name.start, &temps);
    for ((_, kind, stand, recipe), &(locations, then)) in stands.into_iter().zip(&name.reads) {
        let mut read = Value {
            id: stand.id(),
            recipe: recipe.clone(),
        };
        if let Some(locations) = locations {
            let locs = apply(ctx, locations, std::slice::from_ref(&so_far));
            read = folded(ctx, kind, &read, &locs, pc, pc_r);
        }
        so_far = apply(ctx, then, &[so_far, read]);
    }
    let value = apply(ctx, name.value, &[so_far]);
    let (l, r) = (forall.id, value.id);
    let same = expr!(ctx, { l } == { r });
    ctx.assume_guarded(same, std::iter::empty());
    if let (Some(rb), Some(l), Some(r)) = (&mut ctx.recipe, &forall.recipe, &value.recipe) {
        let same = rb.emit(AxiomPure::Binary(BinOp::Eq, l.clone(), r.clone()));
        rb.record_definition(same);
        // What follows from the name is found once, here. Every check of the rest of the body
        // would find it again in its copy of the graph, for all quantifiers before it.
        ctx.saturate();
    }
}

/// States that the locations `part` are among `all`, as [`Heap::part_of`] found it: wherever
/// the current block is reached. A certificate is built outside of blocks, so there it holds
/// on every path.
///
/// [`Heap::part_of`]: crate::verify::heap::Heap::part_of
pub(crate) fn within(ctx: &mut VerifyContext<'_>, kind: &LocationKind, part: &Value, all: &Value) {
    let func = ctx.alloc.value_map(kind).within;
    let within = ctx.add(Symbolic::FuncApp(
        func,
        Box::new([]),
        Box::new([part.id, all.id]),
    ));
    let block = ctx.current_cube().to_vec();
    assert!(
        ctx.recipe.is_none() || block.is_empty(),
        "a certificate is built outside of blocks"
    );
    ctx.assume_guarded(within, block.into_iter().rev());
    if let (Some(rb), Some(part), Some(all)) = (&mut ctx.recipe, &part.recipe, &all.recipe) {
        let args = vec![part.clone(), all.clone()];
        rb.emit_token(func, Vec::new(), args, Vec::new());
    }
}

/// The map of the set that an `unfold` gives for a slot with the locations `locs`, for which the
/// snapshot has the map `map`; `guard` holds where something is unfolded.
///
/// `map` is restricted to `locs`, since a `fold` made the snapshot. If one other map is known
/// that it is the restriction of, the set has that one again: the two agree on
/// `locs`, and a `fold` with its `unfold` leaves the heap as it was. Otherwise the
/// set has `map`, and that this is its own restriction is assumed, so that folding
/// it again gives the snapshot from before.
pub(crate) fn unfolded(
    ctx: &mut VerifyContext<'_>,
    kind: &LocationKind,
    map: Id,
    locs: Id,
    guard: &[(Id, Polarity)],
) -> Id {
    let restrict = ctx.alloc.value_map(kind).restrict;
    // `map` is a projection of the snapshot: a `fold` in view shows once that is reduced.
    ctx.reduce();
    let same = |ctx: &VerifyContext<'_>, a, b| ctx.egraph.find(a) == ctx.egraph.find(b);
    let mut folded: Vec<Id> = Vec::new();
    for term in ctx.egraph.class_terms(map) {
        if let Symbolic::FuncApp(func, _, args) = term
            && func == restrict
            && same(ctx, args[1], locs)
            && !folded.iter().chain([&map]).any(|&m| same(ctx, m, args[0]))
        {
            folded.push(args[0]);
        }
    }
    if let [folded] = folded[..] {
        return folded;
    }
    let args = Box::new([map, locs]);
    let own = ctx.add(Symbolic::FuncApp(restrict, Box::new([]), args));
    let restricted = expr!(ctx, { own } == { map });
    ctx.assume_guarded(restricted, guard.iter().rev().copied());
    map
}

/// The definition of `restrict` on the locations `func(seeds)` of the set `q` at the captures
/// `caps`, whose recipes are `captured`.
#[allow(clippy::too_many_arguments)]
fn define(
    ctx: &mut VerifyContext<'_>,
    q: &vmir::QuantChunks,
    caps: &Captures,
    captured: &[BodyRecipe],
    func: FuncId,
    seeds: &[SeedRef],
    params: &[Type],
    slots: &[Type],
) -> Result<RecipeId, VerifyError> {
    let free: Vec<usize> = caps.temps.iter().map(|&(k, _)| k).collect();
    let (interner, decls) = (ctx.interner, ctx.decls);
    let names = move |m| crate::verify::context::member_name_in(interner, decls, m);
    intern_nested(ctx.alloc, &names, &q.body.insts)?;
    let table = Arc::clone(ctx.alloc.quant_table());
    let mut set = Canonical::new(
        ctx.alloc,
        &table.read().expect("recipe table lock"),
        &names,
        ctx.certs,
        q.binder_base,
        q.bound.len(),
        &free,
        &q.heap_reads(),
        &caps.reads.shape(),
        &q.triggers,
        &q.body.insts,
    )?;
    let perms: Vec<&PermInst> = (q.body.insts.iter())
        .filter_map(|i| match &i.kind {
            InstKind::Perm(p) => Some(p),
            _ => None,
        })
        .collect();
    let held = positive(&mut set, &q.body.perm, &perms);
    let loc = set.rename(&q.body.loc);
    let loc_pattern = set.pattern_of(&loc, q.bound.len());

    // Closed: the map, the seeds and the binders are bound, in this order. Then come
    // the steps of the captures, and those of the set, which are over both.
    let map_ty = Type::ValueMap(Box::new(q.loc_ty.clone()));
    let mut bound = vec![map_ty];
    bound.extend(seeds.iter().map(|s| s.resolve(params, slots, &[])));
    let binders = bound.len();
    bound.extend(q.bound.iter().cloned());
    let n = bound.len();
    let seed = |s: &SeedRef| {
        let i = seeds.iter().position(|t| t == s);
        Val::Temp(1 + i.expect("every seed of a capture is an argument"))
    };
    let mut insts: Vec<AxiomInst> = Vec::new();
    let captured = (captured.iter())
        .map(|r| splice(&mut insts, n, r, seed))
        .collect::<Result<Vec<Val>, _>>()?;
    // The seeds are bound by `locs(seeds)`, and with them all captures. So a capture that is
    // computed can be anything in the pattern.
    let patterns = captured.iter().map(|v| match v {
        Val::Literal(lit) => PreparedTerm::Lit(lit.clone()),
        Val::Temp(k) if *k < n => PreparedTerm::Bound(*k),
        Val::Temp(_) => PreparedTerm::Wild,
    });
    let patterns: Vec<PreparedTerm> = patterns.collect();
    let (n_caps, before) = (set.n_caps(), insts.len());
    let moved = |v: &Val| match v {
        Val::Temp(k) if *k < n_caps => captured[*k].clone(),
        Val::Temp(k) if *k < n_caps + q.bound.len() => Val::Temp(binders + k - n_caps),
        Val::Temp(k) => Val::Temp(n + before + k - n_caps - q.bound.len()),
        lit => lit.clone(),
    };
    insts.extend(set.insts.iter().map(|i| map_operands(i, moved)));
    let (held, loc) = (moved(&held), moved(&loc));

    let kind = LocationKind::from_addr_type(&q.loc_ty).expect("QP loc_ty must be Addr");
    let maps = ctx.alloc.value_map(&kind);
    let mut push = |p| {
        insts.push(AxiomInst::Val(p));
        Val::Temp(n + insts.len() - 1)
    };
    let app = |func, args| AxiomPure::App {
        func,
        type_args: Vec::new(),
        args,
    };
    let map = Val::Temp(0);
    let locs = push(app(func, (1..binders).map(Val::Temp).collect()));
    let restricted = push(app(maps.restrict, vec![map.clone(), locs]));
    let inside = push(app(maps.lookup, vec![restricted, loc.clone()]));
    let of_map = push(app(maps.lookup, vec![map, loc]));
    let agree = push(AxiomPure::Binary(BinOp::Eq, inside, of_map));
    let res = push(AxiomPure::Ternary(held, agree, vmir::TRUE));

    let locs = application(func, (1..binders).map(PreparedTerm::Bound));
    let restricted = application(maps.restrict, [PreparedTerm::Bound(0), locs].into_iter());
    let close = |p| closed(p, &patterns, binders);
    let groups = match loc_pattern {
        Some(loc) => {
            let read = application(maps.lookup, [restricted, close(loc)].into_iter());
            vec![vec![PreparedTrigger::any(read)]]
        }
        // No `lookup` can name the binding: where the set's own triggers do.
        None => {
            let group = |g: Vec<PreparedTrigger>| {
                let set = g.into_iter().map(|t| PreparedTrigger {
                    term: close(t.term),
                    ..t
                });
                set.chain([PreparedTrigger::any(restricted.clone())])
                    .collect()
            };
            set.groups.into_iter().map(group).collect()
        }
    };
    let mut table = table.write().expect("recipe table lock");
    Ok(table.push_fresh(QuantRecipe {
        n_caps: 0,
        bound: bound.into(),
        n_tys: 0,
        own_tys: vec![],
        groups,
        insts,
        res,
        guard: None,
    }))
}

/// The pattern `p` of a set with the patterns `captures` for its captures and its
/// binders from `binders` on.
fn closed(p: PreparedTerm, captures: &[PreparedTerm], binders: usize) -> PreparedTerm {
    match p {
        PreparedTerm::Capture(i) => captures[i].clone(),
        PreparedTerm::Bound(j) => PreparedTerm::Bound(binders + j),
        PreparedTerm::App { head, args } => PreparedTerm::App {
            head,
            args: (args.into_iter())
                .map(|a| closed(a, captures, binders))
                .collect(),
        },
        p @ (PreparedTerm::Lit(_) | PreparedTerm::Wild) => p,
    }
}

/// `func(args)`, with its recipe in a certificate walk where every argument has one.
fn apply(ctx: &mut VerifyContext<'_>, func: FuncId, args: &[Value]) -> Value {
    let ids = args.iter().map(|v| v.id).collect();
    let id = ctx.add(Symbolic::FuncApp(func, Box::new([]), ids));
    let recipes = args.iter().map(|v| v.recipe.clone());
    let recipe = match recipes.collect::<Option<Vec<Val>>>() {
        Some(args) if ctx.recipe.is_some() => Some(emit(
            ctx,
            AxiomPure::App {
                func,
                type_args: Vec::new(),
                args,
            },
        )),
        _ => None,
    };
    Value { id, recipe }
}

/// What one footprint slot of a frame-only exhale's snapshot was built from,
/// for [`relate_call_snapshot`].
#[derive(Clone)]
pub(crate) enum SnapSlot {
    /// A single location: its member is compared as a term.
    Single,
    /// A chunk set of `q` at the captures `caps`, whose locations are `locs`, framed by `map`.
    /// `present` says where the snapshot has a member for it.
    Set {
        q: Rc<vmir::QuantChunks>,
        caps: Captures,
        locs: Id,
        map: Id,
        present: Id,
    },
    /// Not a frame-only exhale's slot.
    Untracked,
}

/// A heap-dependent call's snapshot, as [`relate_call_snapshot`] keeps it.
#[derive(Clone)]
pub(crate) struct CallSnap {
    pub(crate) resource: MemberId,
    pub(crate) args: Vec<Id>,
    pub(crate) snap: Id,
    pub(crate) members: Vec<Id>,
    pub(crate) slots: Vec<SnapSlot>,
}

/// How many earlier calls a call's snapshot is compared with: each comparison
/// that fails costs a proof per differing slot.
const EARLIER_CALLS: usize = 4;

/// Relate the snapshot of a call to those of earlier calls of the same
/// resource on the same arguments (see the module docs): the first that
/// agrees with it on every footprint is assumed equal to it under `pc`.
/// Otherwise the call is kept for later calls to compare with.
pub(crate) fn relate_call_snapshot(
    ctx: &mut VerifyContext<'_>,
    new: CallSnap,
    pc: &[(Id, Polarity)],
) {
    let same_args = |ctx: &VerifyContext<'_>, a: &[Id], b: &[Id]| {
        a.len() == b.len()
            && a.iter()
                .zip(b)
                .all(|(&x, &y)| ctx.egraph.find(x) == ctx.egraph.find(y))
    };
    let earlier: Vec<CallSnap> = ctx
        .call_snaps
        .iter()
        .rev()
        .filter(|old| old.resource == new.resource && same_args(ctx, &old.args, &new.args))
        .take(EARLIER_CALLS)
        .cloned()
        .collect();
    for old in earlier {
        if ctx.egraph.find(old.snap) == ctx.egraph.find(new.snap) {
            return;
        }
        if agree_on_footprints(ctx, &old, &new, pc) {
            crate::verify::qp_trace::note(|| {
                "call snapshot: agrees with an earlier call's on every footprint".to_string()
            });
            if pc.is_empty() {
                ctx.union(old.snap, new.snap);
            } else {
                let (a, b) = (old.snap, new.snap);
                let eq = expr!(ctx, { a } == { b });
                ctx.assume_guarded(eq, pc.iter().rev().copied());
            }
            return;
        }
    }
    ctx.call_snaps.push(new);
}

/// Whether every member in which `old` and `new` differ is a quantified slot
/// that is present in both alike and whose two maps provably agree on its locations under
/// `pc`.
///
/// The locations of a slot can depend on the values of the slots before it. So the slots are
/// compared in order, and those that agree already count as equal for the ones after them.
fn agree_on_footprints(
    ctx: &mut VerifyContext<'_>,
    old: &CallSnap,
    new: &CallSnap,
    pc: &[(Id, Polarity)],
) -> bool {
    let mut agreed: Vec<[Id; 2]> = Vec::new();
    let slots = old.slots.iter().zip(&new.slots);
    let members = old.members.iter().zip(&new.members);
    slots.zip(members).all(|((old, new), (&a, &b))| {
        if ctx.egraph.find(a) == ctx.egraph.find(b) {
            return true;
        }
        let (
            &SnapSlot::Set {
                locs: old_locs,
                map: old_map,
                present: was_present,
                ..
            },
            SnapSlot::Set {
                q,
                caps,
                locs,
                map,
                present,
            },
        ) = (old, new)
        else {
            return false;
        };
        let present_alike = expr!(ctx, { was_present } == { *present });
        let agree = equal_after(ctx, [old_locs, *locs], &agreed)
            && ctx.prove_under_pc(
                present_alike,
                pc,
                Effort::Probe,
                crate::verify::origin::Obligation::ValueAgree,
            )
            && agree_on_footprint(ctx, q, caps, old_map, *map, pc);
        if agree {
            let kind = LocationKind::from_addr_type(&q.loc_ty).expect("QP loc_ty must be Addr");
            let values = [(old_map, old_locs), (*map, *locs)].map(|(map, locs)| {
                restricted(ctx, &kind, &Value::plain(map), &Value::plain(locs)).id
            });
            agreed.extend([values, [a, b]]);
        }
        agree
    })
}

/// Whether the terms `a` and `b` are equal if both of each pair in `equal` are.
fn equal_after(ctx: &mut VerifyContext<'_>, [a, b]: [Id; 2], equal: &[[Id; 2]]) -> bool {
    if ctx.egraph.find(a) == ctx.egraph.find(b) {
        return true;
    }
    !equal.is_empty()
        && ctx.with_scratch_graph(|ctx| {
            for &[l, r] in equal {
                ctx.union(l, r);
            }
            ctx.egraph.rebuild();
            ctx.egraph.find(a) == ctx.egraph.find(b)
        })
}

/// Whether `m1` and `m2` agree on the footprint of `q` at `caps` under `pc`:
/// at a fresh binding, where it holds a positive amount.
fn agree_on_footprint(
    ctx: &mut VerifyContext<'_>,
    q: &vmir::QuantChunks,
    caps: &Captures,
    m1: Id,
    m2: Id,
    pc: &[(Id, Polarity)],
) -> bool {
    let kind = LocationKind::from_addr_type(&q.loc_ty).expect("QP loc_ty must be Addr");
    ctx.with_scratch_graph(|ctx| {
        let xs = fresh_binders(ctx, q);
        // An instance the walk cannot evaluate proves nothing here.
        let Ok(inst) = eval_qp_instance(ctx, caps, q, &xs, pc) else {
            return false;
        };
        let p = inst.perm.to_id(ctx);
        let held = expr!(ctx, (0 / 1) < r { p });
        let map = Map(&kind);
        let (v1, v2) = (
            map.read_at(ctx, m1, inst.addr),
            map.read_at(ctx, m2, inst.addr),
        );
        let eq = expr!(ctx, { v1 } == { v2 });
        let mut pc = pc.to_vec();
        pc.push((held, Polarity::Positive));
        ctx.prove_under_pc(
            eq,
            &pc,
            Effort::Obligation,
            crate::verify::origin::Obligation::ValueAgree,
        )
    })
}
