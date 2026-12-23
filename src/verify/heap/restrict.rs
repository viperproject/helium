//! A heap-dependent function's snapshot names each quantified footprint slot
//! by its values **on the slot's footprint only**, and two calls whose
//! snapshots agree there share one snapshot.
//!
//! # The restricted member
//!
//! Slot `i` of resource `P`, framed by the map `m` at the slot's captures
//! `cs`, is the member `R(cs, m)` rather than `m` itself, with `R` minted once
//! per `(P, i)` ([`restriction`]) and defined by a closed quantifier:
//!
//! ```text
//! forall cs, m, xs :: {lookup(R(cs, m), f(e(cs, xs)))}
//!     0 < p'(cs, xs)  ==>  lookup(R(cs, m), f(e(cs, xs))) == lookup(m, f(e(cs, xs)))
//! ```
//!
//! where `f(e(cs, xs))` is the slot's location at the binding `xs` and `p'` its
//! amount with a `wildcard` read as positive (a function's precondition is
//! read-only: every amount is a positive share). Nothing is said about `R(cs, m)`
//! off the footprint: it stands for the map that agrees with `m` on the
//! footprint and is fixed elsewhere, so `R(cs, m1) == R(cs, m2)` holds exactly
//! when `m1` and `m2` agree on the footprint. With the bare map as member, two
//! snapshots are equal only where their maps are equal everywhere, which no
//! change of holders preserves (a debit changes a spread map's arguments, a
//! dropped holder changes which map covers the set).
//!
//! The function and its definition are global (the [`FuncRegistry`]), since a
//! certificate built in one unit and a call in another must name a slot alike;
//! every unit starts from a graph that states every definition minted before it
//! (`declaration::grow_base`), and a unit that mints one assumes it then.
//!
//! A slot is left **bare** when the definition cannot be stated: its body reads
//! the heap or calls a heap-dependent function (its captures would include
//! stand-ins that differ per heap), or its location is no trigger pattern.
//!
//! [`FuncRegistry`]: crate::verify::func_registry::FuncRegistry
//!
//! # Relating two calls
//!
//! The terms alone never make two snapshots equal when their maps differ.
//! [`relate_call_snapshot`] does: a call's snapshot is compared with the
//! snapshots of earlier calls of the same resource on the same arguments, and
//! where every member that differs is a quantified slot whose maps agree on
//! its footprint (proven at a fresh binding, so the goal is ground), the two
//! snapshots are assumed equal under the call's path condition. A bare slot
//! must agree everywhere (proven at a fresh location) for that.

use crate::verify::egraph::Id;
use std::rc::Rc;
use std::sync::Arc;

use crate::verify::cert::BodyRecipe;
use crate::verify::context::{Effort, VerifyContext};
use crate::verify::error::VerifyError;
use crate::verify::func_registry::Restriction;
use crate::verify::heap::LocationKind;
use crate::verify::heap::amount::{application, assume_definition, types_of};
use crate::verify::heap::interface::Captures;
use crate::verify::heap::quantified_permissions::{eval_qp_instance, fresh_binders, positive};
use crate::verify::heap::value::Map;
use crate::verify::lang::{FuncId, Symbolic};
use crate::verify::quant::{Canonical, QuantRecipe, Resolved};
use crate::verify::rewrite::{AxiomPure, PreparedTerm, PreparedTrigger, TermHead};
use crate::vmir::{self, BinOp, InstKind, MemberId, PermInst, Polarity, Type, Val};

/// How snapshots name slot `slot` of `resource`, a chunk set of `q` whose
/// captures are built from `caps_r` and are `cap_ids` at this call: decided
/// (and, restricted, minted) on the slot's first framing anywhere. The
/// definition of a restriction is assumed in this unit.
pub(crate) fn restriction(
    ctx: &mut VerifyContext<'_>,
    resource: MemberId,
    slot: usize,
    q: &vmir::QuantChunks,
    caps_r: &[(usize, BodyRecipe)],
    cap_ids: &[Id],
) -> Result<Restriction, VerifyError> {
    let r = match ctx.alloc.restriction(resource, slot) {
        Some(r) => r,
        None => {
            let r = mint(ctx, q, caps_r, cap_ids)?;
            ctx.alloc.set_restriction(resource, slot, r);
            r
        }
    };
    if let Restriction::Map { def, .. } = r {
        assume_definition(ctx, def, &[]);
    }
    Ok(r)
}

/// The snapshot member's map of a slot framed by `map` at the captures
/// `cap_ids`, named per `r`.
pub(crate) fn member_map(
    ctx: &mut VerifyContext<'_>,
    r: Restriction,
    cap_ids: &[Id],
    map: Id,
) -> Id {
    match r {
        Restriction::Bare => map,
        Restriction::Map { func, .. } => {
            let args: Box<[Id]> = cap_ids.iter().copied().chain([map]).collect();
            ctx.add(Symbolic::FuncApp(func, Box::new([]), args))
        }
    }
}

/// Assume the definition of every restriction minted so far. After a walk on a
/// scratch graph that may have minted one there (`quant::ReadResolver::finish`).
pub(crate) fn assume_restriction_defs(ctx: &mut VerifyContext<'_>) {
    for def in ctx.alloc.restriction_defs() {
        assume_restriction_def(ctx, def);
    }
}

/// Assume one definition of a restriction function: closed and true on every path.
pub(crate) fn assume_restriction_def(
    ctx: &mut VerifyContext<'_>,
    def: crate::verify::lang::RecipeId,
) {
    assume_definition(ctx, def, &[]);
}

/// Decide how snapshots name a slot of `q` (see the module docs), minting its
/// restriction function and definition when it can be restricted.
fn mint(
    ctx: &mut VerifyContext<'_>,
    q: &vmir::QuantChunks,
    caps_r: &[(usize, BodyRecipe)],
    cap_ids: &[Id],
) -> Result<Restriction, VerifyError> {
    if !(q.heap_reads().is_empty() && q.heap_calls().is_empty()) {
        return Ok(Restriction::Bare);
    }
    assert_eq!(
        caps_r.len(),
        cap_ids.len(),
        "a slot without heap reads captures exactly its temps"
    );
    let kind = LocationKind::from_addr_type(&q.loc_ty).expect("QP loc_ty must be Addr");
    let map_ty = Type::ValueMap(Box::new(q.loc_ty.clone()));
    let mut params =
        types_of(ctx, cap_ids).expect("the captures of a footprint slot have inferable types");
    params.push(map_ty.clone());

    // The map is one more capture after the slot's temps, named by a temp no
    // body names, so the body's temps rename exactly as for its inverse axiom.
    let n = cap_ids.len();
    let mut free: Vec<usize> = caps_r.iter().map(|&(k, _)| k).collect();
    free.push(usize::MAX);
    let (interner, decls) = (ctx.interner, ctx.decls);
    let names = move |m| crate::verify::context::member_name_in(interner, decls, m);
    let table = Arc::clone(ctx.alloc.quant_table());
    let shape = Resolved::default().shape();
    let mut c = Canonical::new(
        ctx.alloc,
        &table.read().expect("recipe table lock"),
        &names,
        ctx.certs,
        q.binder_base,
        q.bound.len(),
        &free,
        &[],
        &shape,
        &[],
        &q.body.insts,
    )?;
    assert_eq!(c.n_caps(), n + 1, "the captures are the temps and the map");
    let loc = c.rename(&q.body.loc);
    let Some(pattern) = c.pattern_of(&loc, q.bound.len()) else {
        crate::verify::qp_trace::note(|| {
            "restriction: none (the location is not a trigger pattern)".to_string()
        });
        return Ok(Restriction::Bare);
    };
    let perms: Vec<&PermInst> = q
        .body
        .insts
        .iter()
        .filter_map(|i| match &i.kind {
            InstKind::Perm(p) => Some(p),
            _ => None,
        })
        .collect();
    let held = positive(&mut c, &q.body.perm, &perms);

    let func = ctx.alloc.qp_restrict(params.clone(), map_ty.clone());
    let lookup = ctx.alloc.value_map(&kind).lookup;
    let map = Val::Temp(n);
    let restricted = c.push(AxiomPure::App {
        func,
        type_args: Vec::new(),
        args: (0..=n).map(Val::Temp).collect(),
    });
    let read_r = c.push(AxiomPure::App {
        func: lookup,
        type_args: Vec::new(),
        args: vec![restricted, loc.clone()],
    });
    let read_m = c.push(AxiomPure::App {
        func: lookup,
        type_args: Vec::new(),
        args: vec![map, loc],
    });
    let agree = c.push(AxiomPure::Binary(BinOp::Eq, read_r, read_m));
    let res = c.push(AxiomPure::Ternary(held, agree, vmir::TRUE));

    // Closed: the captures become the first bound variables, the temps keep
    // their numbers (captures, then binders, then steps).
    let trigger = PreparedTerm::App {
        head: TermHead::Func {
            func: lookup,
            type_args: Box::new([]),
        },
        args: vec![
            application(func, (0..=n).map(PreparedTerm::Bound)),
            closed(pattern, n + 1),
        ],
    };
    let mut bound = params;
    bound.extend(q.bound.iter().cloned());
    let def = table
        .write()
        .expect("recipe table lock")
        .push_fresh(QuantRecipe {
            n_caps: 0,
            bound: bound.into(),
            n_tys: 0,
            own_tys: vec![],
            groups: vec![vec![PreparedTrigger::any(trigger)]],
            insts: c.insts,
            res,
            guard: None,
        });
    crate::verify::qp_trace::note(|| format!("restriction: {}", ctx.func_name(func)));
    Ok(Restriction::Map { func, def })
}

/// A pattern over `n_caps` captures and binders, with its captures bound
/// first: capture `i` is bound variable `i`, binder `j` is `n_caps + j`.
fn closed(p: PreparedTerm, n_caps: usize) -> PreparedTerm {
    match p {
        PreparedTerm::Capture(i) => PreparedTerm::Bound(i),
        PreparedTerm::Bound(j) => PreparedTerm::Bound(n_caps + j),
        PreparedTerm::App { head, args } => PreparedTerm::App {
            head,
            args: args.into_iter().map(|a| closed(a, n_caps)).collect(),
        },
        p @ (PreparedTerm::Lit(_) | PreparedTerm::Wild) => p,
    }
}

/// What one footprint slot of a frame-only exhale's snapshot was built from,
/// for [`relate_call_snapshot`].
#[derive(Clone)]
pub(crate) enum SnapSlot {
    /// A single location: its member is compared as a term.
    Single,
    /// A chunk set of `q` at the captures `caps`, framed by `map` and named
    /// per `restriction`. `present` says where the snapshot has a member for it,
    /// `cap_recipes` names the captures in a certificate.
    Set {
        q: Rc<vmir::QuantChunks>,
        caps: Captures,
        map: Id,
        present: Id,
        restriction: Restriction,
        cap_recipes: Option<Rc<[Val]>>,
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
/// that is present in both alike and whose two maps provably agree under `pc`: on its
/// footprint, restricted; at every location where the slot is present, bare.
///
/// The snapshots differ whenever the heap did, so these fail routinely, and a
/// `false` only leaves the call unrelated. Agreement at every location is
/// therefore asked as an [`Effort::Probe`]; agreement on a footprint is not,
/// since it holds through the slot's positive amount, which the e-graph tiers
/// alone do not reach (`passing/qp/call_snapshot_after_*.vpr`).
fn agree_on_footprints(
    ctx: &mut VerifyContext<'_>,
    old: &CallSnap,
    new: &CallSnap,
    pc: &[(Id, Polarity)],
) -> bool {
    for (k, (&a, &b)) in old.members.iter().zip(&new.members).enumerate() {
        if ctx.egraph.find(a) == ctx.egraph.find(b) {
            continue;
        }
        let (
            SnapSlot::Set {
                caps: caps_a,
                map: m1,
                present: p1,
                restriction: r1,
                ..
            },
            SnapSlot::Set {
                q,
                caps,
                map: m2,
                present: p2,
                restriction: r2,
                ..
            },
        ) = (&old.slots[k], &new.slots[k])
        else {
            return false;
        };
        assert_eq!(r1, r2, "a slot's restriction is decided once");
        let present_alike = expr!(ctx, { *p1 } == { *p2 });
        if !ctx.prove_under_pc(
            present_alike,
            pc,
            Effort::Probe,
            crate::verify::origin::Obligation::ValueAgree,
        ) {
            return false;
        }
        let agree = match r2 {
            Restriction::Map { .. } => {
                let same_caps = caps_a.cap_ids().len() == caps.cap_ids().len()
                    && caps_a
                        .cap_ids()
                        .iter()
                        .zip(caps.cap_ids())
                        .all(|(&x, y)| ctx.egraph.find(x) == ctx.egraph.find(y));
                same_caps && agree_on_footprint(ctx, q, caps, *m1, *m2, pc)
            }
            Restriction::Bare => {
                let mut pc = pc.to_vec();
                pc.push((*p2, Polarity::Positive));
                agree_everywhere(ctx, q, *m1, *m2, &pc)
            }
        };
        if !agree {
            return false;
        }
    }
    true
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

/// Whether `m1` and `m2` agree at every location under `pc`: at a fresh one.
fn agree_everywhere(
    ctx: &mut VerifyContext<'_>,
    q: &vmir::QuantChunks,
    m1: Id,
    m2: Id,
    pc: &[(Id, Polarity)],
) -> bool {
    let kind = LocationKind::from_addr_type(&q.loc_ty).expect("QP loc_ty must be Addr");
    ctx.with_scratch_graph(|ctx| {
        let at = ctx.fresh_symbolic_value(kind.addr_type());
        let map = Map(&kind);
        let (v1, v2) = (map.read_at(ctx, m1, at), map.read_at(ctx, m2, at));
        let eq = expr!(ctx, { v1 } == { v2 });
        ctx.prove_under_pc(
            eq,
            pc,
            Effort::Probe,
            crate::verify::origin::Obligation::ValueAgree,
        )
    })
}

/// The member of a quantified slot in a snapshot's certificate recipe:
/// `R(cs, v)` over the captures' recipes for a restricted slot, `v` for a bare
/// one. `None` where a restricted slot's captures have no recipe.
pub(crate) fn member_recipe(
    slot: &SnapSlot,
    v: Val,
    emit: impl FnOnce(FuncId, Vec<Val>) -> Val,
) -> Option<Val> {
    match slot {
        SnapSlot::Set {
            restriction: Restriction::Map { func, .. },
            cap_recipes,
            ..
        } => {
            let mut args = cap_recipes.as_ref()?.to_vec();
            args.push(v);
            Some(emit(*func, args))
        }
        _ => Some(v),
    }
}
