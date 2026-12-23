//! Well-formedness of a quantified permission, and the chunk set it denotes.
//!
//! `forall xs :: c(xs) ==> acc(f(e(xs)), p(xs))` reaches the verifier with `c`
//! folded into the amount: its body denotes `f(e(xs)) @ p'(xs)` with
//! `p'(xs) = c(xs) ? p(xs) : 0` (see [`QuantChunks`]). It is well-formed when,
//! for every binding (checked in this order, as Silicon does):
//!
//! 1. its body is **well-defined**: `c` everywhere, `e` and `p` where `c` holds
//!    (divisors, indices, map keys, callees' preconditions), which the body
//!    instructions' own `pc` says;
//! 2. its amount `p'` is **non-negative**, checked per arm of its branches;
//! 3. distinct instances that hold permission name distinct locations
//!    (**receiver injectivity**):
//!
//! ```text
//! forall xs1, xs2 ::
//!     0 < p'(xs1) ∧ 0 < p'(xs2) ∧ f(e(xs1)) = f(e(xs2))  ==>  xs1 = xs2
//! ```
//!
//! Injectivity is what later licenses the inverse-function view of the chunk
//! set (one binding per location). Without it, an inhale could split one
//! location's permission across several bindings and the inverse axiom would
//! assume `false`. Well-definedness is what lets every later instance of the
//! body (`eval_qp_instance`) skip its side conditions.
//!
//! With `assume_injectivity_on_inhale`, the encoding supplies (3) as a
//! premise on inhale. A consume always requires a proof of (3).
//!
//! The required checks use **skolemization** in one scratch graph
//! ([`check_qp_well_formed`]): the binder tuples are fresh constants, the
//! antecedents go into the path condition, and the side conditions, the sign
//! and the binder equalities are the goals.
//!
//! The injectivity antecedent compares the **addresses**, as Viper does.
//! Address functions are injective (`address-injectivity`), so
//! the prover gets the arguments' equality (`e(xs)`, the receiver of a field,
//! the argument tuple of a predicate) from it.

use crate::dhash::HashMap;
use crate::verify::egraph::Id;
use std::rc::Rc;
use std::sync::Arc;

use crate::verify::eval::{
    BodyReads, EvalState, InstPc, body_call_snapshot, eval_body_checked, eval_perm_inst,
    eval_perm_structural, eval_pure_inst,
};
use crate::verify::heap::QpCheck;
use crate::verify::heap::algebra::{PermSum, WildcardAsks, prove_sufficient_aligned};
use crate::verify::heap::amount::types_of;
use crate::verify::heap::cond::Cube;
use crate::verify::heap::interface::{Captures, Value};
use crate::verify::heap::spread::spread_value;
use crate::verify::heap::value::Map;
use crate::verify::heap::view::HolderAt;
use crate::verify::heap::{Heap, LocationKind, QuantChunk, SetId, Taken, holder::SetBody};
use crate::vmir;

use crate::verify::context::{Effort, VerifyContext};
use crate::verify::declaration::{SlotFrame, SnapshotFrom, frame_snapshot};
use crate::verify::error::VerifyError;
use crate::verify::heap::ChunkPerm;
use crate::verify::lang::{FuncId, RecipeId, Symbolic};
use crate::verify::origin::Obligation;
use crate::verify::quant::{
    Canonical, QuantRecipe, Resolved, ResolvedCall, ResolvedRead, ResolvedSlot, Stand,
};
use crate::verify::rewrite::{AxiomPure, PreparedTrigger};
use crate::vmir::{BinOp, InstKind, PermInst, PermVal, Polarity, PureInst, QuantChunks, Val};

/// One instance of a quantified permission's body at given binder values: what
/// the injectivity check reads off it.
pub(super) struct QpInstance {
    /// The location's address `f(e(xs))`: the address call applied to its
    /// arguments (the receiver of `e.f`, the argument tuple of `P(..)`).
    pub(crate) addr: Id,
    /// `p(xs)`, with the binding's condition and the enclosing branch
    /// conditions folded in: `0` where the binding contributes no chunk.
    pub(crate) perm: ChunkPerm,
}

/// Evaluate the body of `q` at the given binder values. Supplied by the caller,
/// which owns the evaluation state the body's captured temps resolve against.
type Instantiate<'s> =
    dyn FnMut(&mut VerifyContext<'_>, &[Id]) -> Result<QpInstance, VerifyError> + 's;

/// Prove that `q` (captured temps resolved through `caps`) is well-formed under
/// the path condition `pc`, as far as `check` asks (see the module docs and
/// [`QpCheck`]), or fail with the side condition that does not hold.
///
/// Runs on a scratch e-graph: the fresh binders and the body instances exist
/// only for this proof and must not leak into the live graph. The certificate
/// recipe (if one is being built) is paused for the same reason, exactly as for
/// a pure `forall`'s well-definedness check.
fn check_qp_well_formed(
    ctx: &mut VerifyContext<'_>,
    q: &QuantChunks,
    caps: &Captures,
    pc: &[(Id, Polarity)],
    check: QpCheck,
) -> Result<(), VerifyError> {
    if check == QpCheck::Established {
        return Ok(());
    }
    ctx.pause_recipe(|ctx| {
        ctx.with_scratch_graph(|ctx| check_well_formed_in_scratch(ctx, q, caps, pc, check))
    })
}

fn check_well_formed_in_scratch(
    ctx: &mut VerifyContext<'_>,
    q: &QuantChunks,
    caps: &Captures,
    pc: &[(Id, Polarity)],
    check: QpCheck,
) -> Result<(), VerifyError> {
    // The first instance is evaluated with its side conditions discharged
    // (well-definedness for an arbitrary binding); the second, for
    // injectivity only, then needs none.
    let x1 = fresh_binders(ctx, q);
    let i1 = if matches!(check, QpCheck::Body | QpCheck::InhaleAssumingInjectivity) {
        let i1 = eval_qp_instance_checked(ctx, caps, q, &x1, pc)?;
        // Non-negative, per arm: `path ==> not(p < 0)` for each leaf `p`.
        for (p, path) in i1.perm.arms() {
            let lits: Vec<_> = pc.iter().chain(&path).copied().collect();
            let zero = expr!(ctx, 0 / 1);
            let goal = expr!(ctx, not({ p } < r { zero }));
            if !ctx.prove_under_pc(goal, &lits, Effort::Obligation, Obligation::QpNonNegative) {
                return Err(VerifyError::SideCondition("permission may be negative"));
            }
        }
        if check == QpCheck::InhaleAssumingInjectivity {
            return Ok(());
        }
        i1
    } else {
        eval_qp_instance(ctx, caps, q, &x1, pc)?
    };
    let x2 = fresh_binders(ctx, q);
    let i2 = eval_qp_instance(ctx, caps, q, &x2, pc)?;

    // Same location: the address functions are injective
    // (`address-injectivity`), so this gives the arguments' equality.
    let same = expr!(ctx, { i1.addr } == { i2.addr });
    // `0 < p'(xs)` can hold only on an arm with a non-zero leaf, so the
    // antecedent is split into one case per pair of arms. pc ++ antecedents:
    // the order `prove_under_pc` (and the block scratch's cube prefix test)
    // expects, as in a pure `forall`'s WD check.
    let (arms1, arms2) = (i1.perm.arms(), i2.perm.arms());
    for (p1, path1) in &arms1 {
        for (p2, path2) in &arms2 {
            let mut lits = pc.to_vec();
            for (p, path) in [(*p1, path1), (*p2, path2)] {
                lits.extend(path.iter().copied());
                lits.push((expr!(ctx, (0 / 1) < r { p }), Polarity::Positive));
            }
            lits.push((same, Polarity::Positive));

            // One goal per binder: `xs1 = xs2` component-wise.
            for (&b1, &b2) in x1.iter().zip(&x2) {
                let goal = expr!(ctx, { b1 } == { b2 });
                if !ctx.prove_under_pc(goal, &lits, Effort::Obligation, Obligation::QpInjective) {
                    return Err(VerifyError::SideCondition(
                        "quantified permission might not be injective",
                    ));
                }
            }
        }
    }
    Ok(())
}

/// The permission held at an address, guards folded in. Supplied by the caller,
/// which owns the lookup (`qp_perm_at`, or a sum over all holders).
type HeldAt<'s> = dyn FnMut(&mut VerifyContext<'_>, Id) -> Result<PermSum, VerifyError> + 's;

/// Whether the exhaled quantified permission `q` is covered by a held chunk set
/// under the exhale's path condition `pc`: every location it names has at least
/// the amount it wants available there (own permission minus what was already
/// taken),
///
/// ```text
/// forall ys ::  p'(ys) <= perm_held(e'(ys))
/// ```
///
/// Proven by skolemization, as the injectivity check: `ys` are fresh constants
/// on a scratch graph (nothing leaks into the live one; the certificate recipe
/// is paused likewise), and the comparison is discharged per branch
/// by [`prove_sufficient_aligned`] (where the binding's condition fails, `p'` is `0`). This is what makes recording the
/// exhaled set as taken from the held one sound: no location goes negative.
fn check_qp_contained(
    ctx: &mut VerifyContext<'_>,
    q: &QuantChunks,
    pc: &[(Id, Polarity)],
    instantiate: &mut Instantiate<'_>,
    held_at: &mut HeldAt<'_>,
    wildcard: WildcardAsks,
    effort: Effort,
) -> Result<bool, VerifyError> {
    ctx.pause_recipe(|ctx| {
        ctx.with_scratch_graph(|ctx| {
            let ys = fresh_binders(ctx, q);
            let inst = instantiate(ctx, &ys)?;
            let avail = held_at(ctx, inst.addr)?;
            Ok(prove_sufficient_aligned(
                ctx, &avail, &inst.perm, wildcard, pc, effort,
            ))
        })
    })
}

/// One fresh constant per binder of `q`.
pub(super) fn fresh_binders(ctx: &mut VerifyContext<'_>, q: &QuantChunks) -> Vec<Id> {
    q.bound
        .iter()
        .map(|ty| ctx.fresh_symbolic_value(ty.clone()))
        .collect()
}

/// The inverse functions of an inhaled chunk set, with its inverse axiom
/// assumed under the inhale's path condition `pc`. Returns the inverses, one
/// per binder, for the chunk to carry (a lookup at an address applies them to
/// the captures and it).
///
/// With `cs` the captures and `f(e(cs, xs))` the location's address, the axiom is
///
/// ```text
/// forall xs :: {triggers}   0 < p'(cs, xs)  ==>  ⋀_j inv_j(cs, f(e(cs, xs))) = xs_j
/// ```
///
/// The inverses and the axiom's recipe are minted once per shape (up to the
/// inverses) and capture types, and the axiom is assumed for this set's
/// captures. One shape over the same captures is one proposition, licensed by
/// each set's own injectivity premise or proof. Other captures constrain other
/// points of the inverses. So a certificate that names `inv_j(cs, ..)` is
/// constrained wherever it is grafted by the sets produced or framed there.
/// Sharing also keeps a run of loops linear: each loop's invariant set would
/// otherwise add its own forall, which keeps firing on every later trigger.
///
/// Its antecedent is the injectivity check's, which is what makes it
/// consistent; so it must only be assumed once [`check_qp_well_formed`] passed
/// under the same `pc`. Silicon's second axiom `f(e(inv(r))) = r` is left to the
/// lookup, which conjoins it into the chunk's condition at the address it asks
/// about.
///
/// The body is canonicalized exactly as a pure `forall`'s ([`Canonical`]) and
/// the axiom's steps are appended to it. `caps` is [`QuantChunks::free_temps`],
/// resolved.
fn mint_and_assume_inverse_axiom(
    ctx: &mut VerifyContext<'_>,
    q: &QuantChunks,
    caps: &Captures,
    pc: &[(Id, Polarity)],
) -> Result<Rc<[FuncId]>, VerifyError> {
    let cap_ids = caps.cap_ids();
    let cap_tys =
        types_of(ctx, &cap_ids).expect("the captures of a chunk set have inferable types");
    // Without a trigger the axiom could never fire; assuming nothing is sound.
    if q.triggers.is_empty() && caps.reads.is_empty() {
        crate::verify::qp_trace::note(|| "inverse axiom: none (no trigger)".to_string());
        return Ok(mint_inverses(ctx, q, cap_tys));
    }

    let free: Vec<usize> = caps.temps.iter().map(|&(k, _)| k).collect();
    let shape = caps.reads.shape();
    let (interner, decls) = (ctx.interner, ctx.decls);
    let names = move |m| crate::verify::context::member_name_in(interner, decls, m);
    let table = Arc::clone(ctx.alloc.quant_table());
    let mut c = Canonical::new(
        ctx.alloc,
        &table.read().expect("recipe table lock"),
        &names,
        ctx.certs,
        q.binder_base,
        q.bound.len(),
        &free,
        &q.heap_reads(),
        &shape,
        &q.triggers,
        &q.body.insts,
    )?;
    // A receiver that reads the heap has no VMIR location trigger (typecheck's
    // `location_can_trigger`): the compiled location, which reads the stand-ins,
    // triggers instead.
    if c.groups.is_empty() {
        let loc = c.rename(&q.body.loc);
        match c.pattern_of(&loc, q.bound.len()) {
            Some(pattern) => c.groups = vec![vec![PreparedTrigger::any(pattern)]],
            None => {
                crate::verify::qp_trace::note(|| {
                    "inverse axiom: none (the location is not a trigger pattern)".to_string()
                });
                return Ok(mint_inverses(ctx, q, cap_tys));
            }
        }
    }

    // `0 < p'(xs)  ==>  ⋀_j inv_j(f(e(xs))) = xs_j`
    let perms: Vec<&PermInst> = q
        .body
        .insts
        .iter()
        .filter_map(|i| match &i.kind {
            InstKind::Perm(p) => Some(p),
            _ => None,
        })
        .collect();
    let ante = positive(&mut c, &q.body.perm, &perms);
    let loc = c.rename(&q.body.loc);

    let shape = InverseShape {
        bound: q.bound.clone(),
        groups: c.groups.clone(),
        insts: c.insts.clone(),
        calls: c.calls.clone(),
        ante: ante.clone(),
        loc: loc.clone(),
    };
    let key = (shape, cap_tys);
    let found = table
        .read()
        .expect("recipe table lock")
        .inverse_axioms
        .get(&key)
        .cloned();
    let (rid, inv) = match found {
        Some((rid, inv)) => {
            crate::verify::qp_trace::note(|| "inverse axiom: reused".to_string());
            (rid, inv.into())
        }
        None => {
            let inv = mint_inverses(ctx, q, key.1.clone());
            // The captures are the recipe's first temps (`Canonical`'s slots).
            let mut args: Vec<Val> = (0..c.n_caps()).map(Val::Temp).collect();
            args.push(loc.clone());
            let mut concl = crate::vmir::TRUE;
            for (j, &func) in inv.iter().enumerate() {
                let binder = c.rename(&Val::Temp(q.binder_base + j));
                let args = args.clone();
                let app = c.push(AxiomPure::App {
                    func,
                    type_args: vec![],
                    args,
                });
                let eq = c.push(AxiomPure::Binary(BinOp::Eq, app, binder));
                concl = and(&mut c, eq, concl);
            }
            let res = c.push(AxiomPure::Ternary(ante, concl, crate::vmir::TRUE));
            // Ground (a QP cannot be generic) and fresh, so pushed without dedup.
            let mut table = table.write().expect("recipe table lock");
            let rid = table.push_fresh(QuantRecipe {
                n_caps: c.n_caps(),
                bound: q.bound.clone(),
                n_tys: 0,
                own_tys: vec![],
                groups: c.groups,
                insts: c.insts,
                res,
                guard: None,
            });
            table.set_calls(ctx.alloc, rid, c.calls);
            table
                .inverse_axioms
                .insert(key, (rid, inv.iter().copied().collect()));
            (rid, inv)
        }
    };
    if crate::verify::qp_trace::active() {
        let names: Vec<String> = inv.iter().map(|&f| ctx.func_name(f)).collect();
        let what = format!("inverse axiom (inverses {})", names.join(", "));
        crate::verify::qp_trace::recipe(ctx, &what, rid, &cap_ids);
    }
    ctx.assume_calls_checked(rid, &[], &cap_ids, &[pc, &caps.guards].concat());
    let node = ctx.add(Symbolic::Forall(rid, Box::new([]), cap_ids.into()));
    ctx.assume_guarded(node, pc.iter().rev().copied());
    Ok(inv)
}

/// One fresh inverse per binder of `q`, over captures of the types `params`
/// and its location's address type.
fn mint_inverses(
    ctx: &mut VerifyContext<'_>,
    q: &QuantChunks,
    mut params: Vec<vmir::Type>,
) -> Rc<[FuncId]> {
    params.push(q.loc_ty.clone());
    q.bound
        .iter()
        .map(|ret| ctx.alloc.qp_inverse(params.clone(), ret.clone()))
        .collect()
}

/// An inverse axiom with its inverses left out: everything
/// [`mint_and_assume_inverse_axiom`] canonicalizes before it names them. Two
/// chunk sets of one shape over the same captures state the same axiom up to
/// the inverses, so they can share them.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) struct InverseShape {
    bound: Box<[vmir::Type]>,
    groups: Vec<Vec<PreparedTrigger>>,
    insts: Vec<crate::verify::rewrite::AxiomInst>,
    calls: Vec<crate::verify::rewrite::Call>,
    ante: Val,
    loc: Val,
}

/// The inverse axiom of each [`InverseShape`] over captures of the given
/// types, with its inverses `inv_j(cs, r)`: shared by every chunk set of that
/// shape, in every member (see [`mint_and_assume_inverse_axiom`]).
pub(crate) type InverseAxioms = HashMap<(InverseShape, Vec<vmir::Type>), (RecipeId, Box<[FuncId]>)>;

/// `a ∧ b`, as `a ? b : false` (the shape the e-graph's `ite` rule splits).
pub(super) fn and(c: &mut Canonical, a: Val, b: Val) -> Val {
    c.push(AxiomPure::Ternary(a, b, crate::vmir::FALSE))
}

/// `0 < p` as a boolean, pushed through the permission's `ite`s; a `wildcard`
/// is positive by definition.
pub(super) fn positive(c: &mut Canonical, p: &PermVal, perms: &[&PermInst]) -> Val {
    match p {
        PermVal::Amount(v) => {
            let v = c.rename(v);
            c.push(AxiomPure::Binary(BinOp::LtR, crate::vmir::none(), v))
        }
        PermVal::Wildcard => crate::vmir::TRUE,
        PermVal::Temp(i) => {
            let PermInst::Ite(cond, t, e) = perms[*i];
            let (t, e) = (positive(c, t, perms), positive(c, e, perms));
            let cond = c.rename(cond);
            c.push(AxiomPure::Ternary(cond, t, e))
        }
    }
}

/// Evaluate a quantified permission's body at `binders`, with its captured
/// temps resolved through `caps` (the values fixed at the inhale, see
/// [`EvalState::frame_from_caps`]), never the live state: a lookup may run in
/// another temp space or after the captured variables were reassigned. Body
/// permission temps count from 0, so the frame starts with no permissions.
///
/// The body holds `Pure` and `Perm` instructions, and the `Assert` of a call to
/// a function with a precondition; its location is an address call
/// (both guaranteed by `lower_quant_chunks`). Anything else is a lowering bug
/// and panics. Its side conditions and `Assert`s are not checked here: a set
/// exists only once [`check_qp_well_formed`] showed them for an arbitrary
/// binding (or its resource's own check did, see [`QpCheck`]).
pub(super) fn eval_qp_instance(
    ctx: &mut VerifyContext<'_>,
    caps: &Captures,
    q: &vmir::QuantChunks,
    binders: &[Id],
    host_pc: &[(Id, Polarity)],
) -> Result<QpInstance, VerifyError> {
    // The instance only feeds proofs (well-formedness, containment, a lookup's
    // permission); its terms never enter a certificate, and its temps carry no
    // recipes. A read's certificate term is `lookup(seed, addr)`, built by the
    // `Deref` itself.
    ctx.pause_recipe(|ctx| {
        let state = eval_body_at(ctx, caps, q, binders, host_pc, None)?;
        Ok(instance_of(ctx, caps, &state, q))
    })
}

/// [`eval_qp_instance`]'s walk: the body's state at `binders`. A `Deref` or a
/// call goes to `hook` when one is given, else to the resolved
/// [`Captures::reads`].
fn eval_body_at(
    ctx: &mut VerifyContext<'_>,
    caps: &Captures,
    q: &vmir::QuantChunks,
    binders: &[Id],
    host_pc: &[(Id, Polarity)],
    mut hook: Option<&mut dyn BodyReads>,
) -> Result<EvalState, VerifyError> {
    let mut state = instance_frame(caps, q, binders);
    let host_pc = [host_pc, &caps.guards].concat();
    for inst in &q.body.insts {
        let pc_lits = InstPc::new(ctx, &state, &host_pc, inst);
        match &inst.kind {
            InstKind::Pure(ty, PureInst::Deref(heap, addr)) if let Some(h) = &mut hook => {
                let id = h.read(ctx, &state, heap, addr, &pc_lits)?;
                state.push_val(id, ty.clone(), None);
            }
            InstKind::Heap(hi) if let Some((heap, call)) = hi.frame_exhale() => {
                let id = body_call_snapshot(ctx, &state, hook.as_mut(), heap, call, &pc_lits)?;
                state.push_val(id, vmir::Type::Snap(call.resource), None);
            }
            InstKind::Pure(ty, pi) => {
                let (id, _) = eval_pure_inst(ctx, &state, ty, pi, &pc_lits)?;
                state.push_val(id, ty.clone(), None);
            }
            InstKind::Perm(pi) => {
                let p = eval_perm_inst(ctx, &state, pi);
                state.push_perm(p, pi.clone());
            }
            // A callee's precondition: shown by the well-formedness check.
            InstKind::Assert(_) => {}
            other => panic!("quantified permission body holds a non-pure inst: {other:?}"),
        }
    }
    Ok(state)
}

/// Resolves the heap reads of a quantifier body ([`vmir::HeapRead`]) to the
/// value maps that stand in for their heaps ([`ResolvedRead`]). Shared by
/// quantified permissions ([`resolve_reads`]) and pure `forall`s
/// (`eval::check_forall_wd`).
///
/// A read must be framed, for every binding that reaches it, by **one** holder
/// of its heap. That is shown as the well-formedness checks show their goals:
/// a walk of the body at fresh binders on a scratch graph meets each read
/// under its own pc ([`Self::on_read`]), and the holder's value there stands
/// for the read for the rest of the walk. After the walk, in the live graph,
/// [`Self::finish`] hands back what stands for each read ([`Stand`]): a chunk
/// set's value map, or a single chunk's value, which the read is for every
/// binding since every address it names is that chunk's. Only e-classes that
/// predate the scratch graph are kept across it: a set's map, a chunk's value.
/// A read only several holders frame together stands for their spread map
/// ([`spread_value`]), whose definitions the walk assumes on the scratch graph,
/// so [`Self::finish`] builds it again in the live one.
///
/// A heap-dependent call is checked per binding by the same walk, and each
/// footprint slot of it is resolved like a read ([`BodyReads::call`]).
pub(crate) struct ReadResolver<F> {
    /// The heap a body `Deref` names, as it is at the quantifier.
    heap_of: F,
    /// Per read in body order: what resolves it.
    covers: Vec<ResolvedRead>,
    /// Per call in body order: what resolves its footprint slots.
    calls: Vec<ResolvedCall>,
    /// The reads (`covers` index, `None`) and call slots (`calls` index, slot)
    /// that stand for a spread map of their heap.
    spreads: Vec<(usize, Option<usize>, Heap)>,
}

impl<F> ReadResolver<F>
where
    F: FnMut(&mut VerifyContext<'_>, &vmir::HeapVal) -> Result<Heap, VerifyError>,
{
    pub(crate) fn new(heap_of: F) -> Self {
        ReadResolver {
            heap_of,
            covers: Vec::new(),
            calls: Vec::new(),
            spreads: Vec::new(),
        }
    }

    /// The read `Deref(heap, addr)` met by the walk in `state` under `pc`: its
    /// value at the walked binding.
    pub(crate) fn on_read(
        &mut self,
        ctx: &mut VerifyContext<'_>,
        state: &EvalState,
        heap: &vmir::HeapVal,
        addr: &Val,
        pc: &[(Id, Polarity)],
    ) -> Result<Id, VerifyError> {
        let loc = state
            .loc(ctx, addr)
            .expect("a read's operand is an address");
        let h = (self.heap_of)(ctx, heap)?;
        let (stand, recipe) = match h.covering_holder(ctx, &loc, pc)? {
            Some((at, value)) => stand_of(&h, &loc.kind, at, value),
            None => {
                self.spreads.push((self.covers.len(), None, h.clone()));
                (spread_stand(ctx, &h, &loc.kind, pc)?.0, None)
            }
        };
        let value = match stand {
            Stand::Value(v) => v,
            Stand::Map(m) => Map(&loc.kind).read_at(ctx, m, loc.addr),
        };
        self.covers.push(ResolvedRead {
            temp: state.vals.len(),
            heap: *heap,
            addr: addr.clone(),
            kind: loc.kind,
            stand,
            recipe,
        });
        Ok(value)
    }

    /// The reads met, and the calls, resolved, in the live graph under the
    /// quantifier's `pc`.
    pub(crate) fn finish(
        mut self,
        ctx: &mut VerifyContext<'_>,
        pc: &[(Id, Polarity)],
    ) -> Result<Resolved, VerifyError> {
        for (i, slot, h) in std::mem::take(&mut self.spreads) {
            match slot {
                None => {
                    let read = &mut self.covers[i];
                    (read.stand, read.recipe) = spread_stand(ctx, &h, &read.kind, pc)?;
                }
                Some(j) => {
                    let mut slots = self.calls[i].slots.to_vec();
                    let s = &mut slots[j];
                    (s.stand, s.recipe) = spread_stand(ctx, &h, &s.kind, pc)?;
                    self.calls[i].slots = slots.into();
                }
            }
        }
        Ok(Resolved {
            reads: self.covers.into(),
            calls: self.calls.into(),
        })
    }
}

/// What stands for a location of `kind` only several holders of `h` frame
/// together under `pc`: their spread map, and its recipe in a certificate walk.
fn spread_stand(
    ctx: &mut VerifyContext<'_>,
    h: &Heap,
    kind: &LocationKind,
    pc: &[(Id, Polarity)],
) -> Result<(Stand, Option<Val>), VerifyError> {
    let v = spread_value(ctx, h, kind, pc)?;
    Ok((Stand::Map(v.id), v.recipe))
}

/// What stands for a location framed by the one holder `at` of `h`, with its
/// value `value` there: a chunk set's map, or a single chunk's value, which
/// the location's is for every binding. Its recipe in a certificate walk.
fn stand_of(h: &Heap, kind: &LocationKind, at: HolderAt, value: Id) -> (Stand, Option<Val>) {
    match at {
        HolderAt::Set(i) => set_stand(h, kind, i),
        HolderAt::Chunk(at) => {
            let chunk = h.chunks_of(kind).iter().find(|c| c.addr == at);
            (Stand::Value(value), chunk.and_then(|c| c.recipe().cloned()))
        }
    }
}

/// What stands for locations the held set `i` of `h` frames by itself: its
/// value map, with its recipe in a certificate walk.
fn set_stand(h: &Heap, kind: &LocationKind, i: usize) -> (Stand, Option<Val>) {
    let set = &h.qp_chunks_of(kind)[i];
    (Stand::Map(set.value_map.id), set.value_map.recipe.clone())
}

impl<F> BodyReads for ReadResolver<F>
where
    F: FnMut(&mut VerifyContext<'_>, &vmir::HeapVal) -> Result<Heap, VerifyError>,
{
    fn read(
        &mut self,
        ctx: &mut VerifyContext<'_>,
        state: &EvalState,
        heap: &vmir::HeapVal,
        addr: &Val,
        pc: &[(Id, Polarity)],
    ) -> Result<Id, VerifyError> {
        self.on_read(ctx, state, heap, addr, pc)
    }

    /// The call's frame-only exhale at the walked binding: framing and the
    /// precondition checked under the call's pc, as at a call outside a
    /// quantifier. Its snapshot is rebuilt from the holders that frame its
    /// slots, each resolved like a read, so it reads the same locations of the
    /// same heap as the check. A call that names no binder is no different:
    /// its slots are framed by the same holders for every binding.
    fn call(
        &mut self,
        ctx: &mut VerifyContext<'_>,
        state: &EvalState,
        heap: vmir::HeapVal,
        call: &vmir::ResourceCall,
        pc: &[(Id, Polarity)],
    ) -> Result<Id, VerifyError> {
        let temp = state.vals.len();
        let h = (self.heap_of)(ctx, &heap)?;
        let args: Vec<Id> = call.args.iter().map(|v| state.get_val(ctx, v)).collect();
        let here = frame_snapshot(
            ctx,
            call.resource,
            &args,
            SnapshotFrom::Check(h.clone()),
            pc,
        )?;
        let mut slots = Vec::with_capacity(here.frames.len());
        for frame in &here.frames {
            let frame = frame
                .as_ref()
                .expect("a checked frame-only exhale frames every slot");
            // The one holder that frames the slot for every binding: of its
            // location for a single slot, of its whole set for a quantified
            // one (whose value is then that holder's map, not a lookup in it).
            let (kind, one) = match frame {
                SlotFrame::Single(loc) => (
                    &loc.kind,
                    h.covering_holder(ctx, loc, pc)?
                        .map(|(at, value)| stand_of(&h, &loc.kind, at, value)),
                ),
                SlotFrame::Set { kind, cover } => (kind, cover.0.map(|i| set_stand(&h, kind, i))),
            };
            let (stand, recipe) = match one {
                Some(stand) => stand,
                None => {
                    let at = Some(slots.len());
                    self.spreads.push((self.calls.len(), at, h.clone()));
                    spread_stand(ctx, &h, kind, pc)?
                }
            };
            slots.push(ResolvedSlot {
                kind: kind.clone(),
                stand,
                recipe,
            });
        }
        let slots: Rc<[ResolvedSlot]> = slots.into();
        let snap = frame_snapshot(
            ctx,
            call.resource,
            &args,
            SnapshotFrom::Stands(slots.clone()),
            pc,
        )?
        .snap;
        self.calls.push(ResolvedCall { temp, slots });
        if ctx.egraph.find(here.snap) != ctx.egraph.find(snap) {
            let here = here.snap;
            let eq = expr!(ctx, { here } == { snap });
            ctx.assume_guarded(eq, pc.iter().rev().copied());
        }
        Ok(snap)
    }
}

/// The captures of `q`'s body: the captured `temps`, and its heap reads
/// resolved by one walk at fresh binders ([`ReadResolver`]). `guards` as in
/// [`Captures::guards`].
pub(crate) fn resolve_reads(
    ctx: &mut VerifyContext<'_>,
    q: &vmir::QuantChunks,
    temps: Rc<[(usize, Id)]>,
    temp_recipes: Option<Rc<[Val]>>,
    heap_of: &mut dyn FnMut(&mut VerifyContext<'_>, &vmir::HeapVal) -> Result<Heap, VerifyError>,
    pc: &[(Id, Polarity)],
) -> Result<Captures, VerifyError> {
    let mut caps = Captures {
        temps,
        temp_recipes,
        reads: Resolved::default(),
        guards: Rc::default(),
        wildcard: None,
        scale: None,
        locs: None,
    };
    if q.heap_reads().is_empty() && q.heap_calls().is_empty() {
        return Ok(caps);
    }
    let mut resolver = ReadResolver::new(heap_of);
    ctx.pause_recipe(|ctx| {
        ctx.with_scratch_graph(|ctx| {
            let xs = fresh_binders(ctx, q);
            eval_body_at(ctx, &caps, q, &xs, pc, Some(&mut resolver)).map(|_| ())
        })
    })?;
    caps.reads = resolver.finish(ctx, pc)?;
    Ok(caps)
}

/// [`eval_qp_instance`] with the body's side conditions discharged as it is
/// evaluated ([`eval_body_checked`]): the instance at fresh `binders` that
/// shows the body well-defined for every binding. The receiver and amount are
/// checked only where the binding's condition holds, which is among the guards of
/// their instructions.
fn eval_qp_instance_checked(
    ctx: &mut VerifyContext<'_>,
    caps: &Captures,
    q: &vmir::QuantChunks,
    binders: &[Id],
    host_pc: &[(Id, Polarity)],
) -> Result<QpInstance, VerifyError> {
    assert!(
        caps.guards.is_empty(),
        "a set of a contract or a definition was checked there, under its guards"
    );
    let mut state = instance_frame(caps, q, binders);
    eval_body_checked(ctx, &mut state, &q.body.insts, host_pc, None)?;
    Ok(instance_of(ctx, caps, &state, q))
}

/// The body's frame at `binders`: the captures, then the binders.
fn instance_frame(caps: &Captures, q: &vmir::QuantChunks, binders: &[Id]) -> EvalState {
    debug_assert_eq!(binders.len(), q.bound.len());
    let mut state = EvalState::frame_from_caps(q.binder_base, &caps.temps);
    state.read_maps = caps.reads.clone();
    state.wildcard = caps.wildcard;
    for (&id, ty) in binders.iter().zip(q.bound.iter()) {
        state.push_val(id, ty.clone(), None);
    }
    state
}

/// The instance an evaluated body `state` denotes, its amount scaled by the
/// set's [`Captures::scale`].
fn instance_of(
    ctx: &mut VerifyContext<'_>,
    caps: &Captures,
    state: &EvalState,
    q: &vmir::QuantChunks,
) -> QpInstance {
    let perm = eval_perm_structural(ctx, state, &q.body.perm);
    let perm = match caps.scale {
        Some(s) => perm.scaled(ctx, s),
        None => perm,
    };
    QpInstance {
        addr: state.get_val(ctx, &q.body.loc),
        perm,
    }
}

/// The permission a quantified chunk set holds at `addr`, gated by its presence
/// guard `chunk.guard` exactly as a [`Chunk`]'s.
///
/// The binding that names `addr` is `x_j = inv_j(cs, addr)`, with the inverses
/// minted at the inhale (whose axiom, once it fires on `addr`, lets the prover
/// reduce them). The body is evaluated at that binding from the chunk's
/// captures (its permission already `0` where `c(xs)` fails), and gated by the
/// rebuilt address being `addr` (Silicon's `f(e(inv(r))) = r`). That gate is what makes the
/// answer sound for any inverse, even an unconstrained one: the permission
/// counts only where the instance really names `addr`.
pub(super) fn qp_perm_at(
    ctx: &mut VerifyContext<'_>,
    chunk: &QuantChunk,
    addr: Id,
) -> Result<ChunkPerm, VerifyError> {
    let mut args = chunk.caps.cap_ids();
    args.push(addr);
    let binders: Vec<Id> = chunk
        .inv
        .iter()
        .map(|&inv| ctx.add(Symbolic::FuncApp(inv, Box::new([]), args.clone().into())))
        .collect();
    let inst = eval_qp_instance(ctx, &chunk.caps, &chunk.q, &binders, &chunk.eval_pc())?;

    let mut perm = gate_at(ctx, inst.perm, inst.addr, addr);
    // What was exhaled from this set, each gated by its debit's presence.
    for debit in chunk.taken.iter() {
        let p = match &debit.what {
            // A set, held under the debit's presence: `qp_perm_at` gates it.
            Taken::Set(_) => {
                let set = debit
                    .as_set()
                    .expect("a whole-set take reads back as a set");
                let taken = qp_perm_at(ctx, &set, addr)?;
                if set.caps.is_wildcard() {
                    let before = perm.to_id(ctx);
                    bound_wildcard_take(ctx, &taken, before, &set.eval_pc());
                }
                taken
            }
            // A single location counts only where it is `addr`.
            Taken::Single { addr: at, perm: p } => {
                let p = debit.gate(ctx, p.clone());
                gate_at(ctx, p, *at, addr)
            }
            Taken::Share {
                demand,
                before,
                holder,
                pc,
                ..
            } => {
                let at_pc: Vec<_> = pc.iter().chain(debit.presence().iter()).copied().collect();
                let take = share_at(ctx, demand, before, HolderAt::Set(*holder), addr, &at_pc)?;
                debit.gate(ctx, ChunkPerm::leaf(take))
            }
        };
        perm = crate::verify::heap::algebra::perm_sub_aligned(ctx, &perm, &p);
    }
    Ok(chunk.gate(ctx, perm))
}

/// The bound on a wildcard take at one address: where it took something, it
/// took less than the set held there before it, `0 < taken ==> taken < before`
/// (the remainder stays positive, Silicon's rule for a wildcard). `taken` is
/// `w · p(addr)` for one unknown `w`, and the exhale proved `0 < before` wherever
/// it took. So assuming this at each address read is consistent if one `w` is
/// small enough for all addresses: [`one_amount_is_enough`].
///
/// Only under `pc`, the exhale's path condition: `0 < before` was proven only
/// there. `taken` alone does not confine it, since the exhaled set may share
/// inverses with a set held on every path, so it is the debit there too
/// (`failing/qp/wildcard_exhale_bound_off_path.vpr`).
fn bound_wildcard_take(
    ctx: &mut VerifyContext<'_>,
    taken: &ChunkPerm,
    before: Id,
    pc: &[(Id, Polarity)],
) {
    let t = taken.to_id(ctx);
    let took = expr!(ctx, (0 / 1) < r { t });
    let below = expr!(ctx, { t } < r { before });
    let guards = std::iter::once((took, Polarity::Positive)).chain(pc.iter().rev().copied());
    ctx.assume_guarded(below, guards);
}

/// Whether one `wildcard` can be small enough for every location of `demand`, given that
/// each has something to give, and `givers` are all sets that give. It can where finitely
/// many amounts are given and asked for: among the positive ones there is a smallest. It
/// also can where a multiple of what is asked for is held at every location, as after
/// `unfold acc(P())` for `fold acc(P(), wildcard)` ([`is_multiple`]).
/// From `acc(Q(p), p)` at every `p > 0` no one amount can be taken
/// (`failing/qp/wildcard_is_one_amount.vpr`).
pub(super) fn one_amount_is_enough(
    ctx: &mut VerifyContext<'_>,
    demand: &QuantChunk,
    givers: &[QuantChunk],
    pc: &[(Id, Polarity)],
) -> bool {
    takes_finitely_many_amounts(ctx, demand, givers, pc) || are_multiples(ctx, givers, demand, pc)
}

/// Whether all that is given of `demand` is finitely many different amounts.
fn takes_finitely_many_amounts(
    ctx: &mut VerifyContext<'_>,
    demand: &QuantChunk,
    givers: &[QuantChunk],
    pc: &[(Id, Polarity)],
) -> bool {
    is_finite(ctx, demand, pc, |finite| finite.locations)
        || (is_finite(ctx, demand, pc, |finite| finite.amounts)
            && finitely_many_amounts(ctx, givers, pc))
}

fn are_multiples(
    ctx: &mut VerifyContext<'_>,
    sets: &[QuantChunk],
    demand: &QuantChunk,
    pc: &[(Id, Polarity)],
) -> bool {
    sets.iter().all(|set| is_multiple(ctx, set, demand, pc))
}

/// Whether `set` has the same multiple of the amount of `demand` at every location, with the
/// exception of finitely many: it is the same quantified permission at another scale, from
/// the same predicate, and so is what was taken from it.
fn is_multiple(
    ctx: &mut VerifyContext<'_>,
    set: &QuantChunk,
    demand: &QuantChunk,
    pc: &[(Id, Polarity)],
) -> bool {
    let same_captures = |ctx: &VerifyContext<'_>| {
        let (a, b) = (set.caps.cap_ids(), demand.caps.cap_ids());
        a.len() == b.len()
            && a.iter()
                .zip(&b)
                .all(|(a, b)| ctx.egraph.find(*a) == ctx.egraph.find(*b))
    };
    Rc::ptr_eq(&set.q, &demand.q)
        && !set.q.body.contains_wc_permission()
        && same_captures(ctx)
        && set.taken.iter().all(|debit| match &debit.what {
            Taken::Set(_) => {
                let taken = debit
                    .as_set()
                    .expect("a whole-set take reads back as a set");
                is_finite(ctx, &taken, pc, |finite| finite.locations)
                    || is_multiple(ctx, &taken, demand, pc)
            }
            Taken::Single { .. } => true,
            Taken::Share {
                demand: taken,
                multiples,
                ..
            } => {
                is_finite(ctx, taken, pc, |finite| finite.locations)
                    || (*multiples && is_multiple(ctx, taken, demand, pc))
            }
        })
}

/// Whether `what` of `set` is finite. If its body alone does not say so, because it has a
/// condition `b` from around the quantifier (`b ==> forall ..`), `b` is asked for under `pc`.
fn is_finite(
    ctx: &mut VerifyContext<'_>,
    set: &QuantChunk,
    pc: &[(Id, Polarity)],
    what: impl Fn(vmir::Finite) -> bool,
) -> bool {
    if what(set.q.finite(&|_| None)) {
        return true;
    }
    let conditions = set.q.captured_conditions();
    let mut known = HashMap::default();
    for &(temp, value) in set.caps.temps.iter() {
        if !conditions.contains(&temp) {
            continue;
        }
        for (truth, goal) in [(true, value), (false, expr!(ctx, not({ value })))] {
            if ctx.prove_under_pc(goal, pc, Effort::Probe, Obligation::PcLiteral) {
                known.insert(temp, truth);
                break;
            }
        }
    }
    !known.is_empty() && what(set.q.finite(&|temp| known.get(&temp).copied()))
}

/// Whether each of `sets` has only finitely many different amounts, over all of
/// its locations. Then so have their sums and differences.
fn finitely_many_amounts(
    ctx: &mut VerifyContext<'_>,
    sets: &[QuantChunk],
    pc: &[(Id, Polarity)],
) -> bool {
    sets.iter().all(|set| {
        is_finite(ctx, set, pc, |finite| finite.amounts)
            && set.taken.iter().all(|debit| match &debit.what {
                Taken::Set(_) => {
                    let taken = debit
                        .as_set()
                        .expect("a whole-set take reads back as a set");
                    finitely_many_amounts(ctx, &[taken], pc)
                }
                Taken::Single { .. } => true,
                Taken::Share {
                    finitely_many_amounts,
                    ..
                } => *finitely_many_amounts,
            })
    })
}

/// `perm` where the address `at` is `addr`, `0` elsewhere; no gate when they are
/// one e-class. Address functions are injective
/// (`address-injectivity`), so the gate reduces to the arguments.
fn gate_at(ctx: &mut VerifyContext<'_>, perm: ChunkPerm, at: Id, addr: Id) -> ChunkPerm {
    if ctx.egraph.find(at) == ctx.egraph.find(addr) {
        return perm;
    }
    let eq = expr!(ctx, { at } == { addr });
    ChunkPerm::select(ctx, eq, perm, ChunkPerm::Zero)
}

/// Whether the set `sub` is within what `held_at` says is held: at every
/// location `sub` names, its amount is at most that ([`check_qp_contained`]).
/// Proven under `sub`'s own evaluation pc and `extra_pc`. Every containment
/// question about chunk sets is this one, with a different `held_at`. A *held* set's
/// wildcard is a real amount (`Captures::wildcard`), so comparing two held sets
/// asks for [`WildcardAsks::ItsAmount`]; a consume's demand, which a frame checks,
/// for [`WildcardAsks::AnyShare`].
fn set_within(
    ctx: &mut VerifyContext<'_>,
    sub: &QuantChunk,
    extra_pc: &[(Id, Polarity)],
    held_at: &mut HeldAt<'_>,
    wildcard: WildcardAsks,
    effort: Effort,
) -> Result<bool, VerifyError> {
    let pc: Vec<_> = sub
        .eval_pc()
        .into_iter()
        .chain(extra_pc.iter().copied())
        .collect();
    check_qp_contained(
        ctx,
        &sub.q,
        &pc,
        &mut |ctx, binders| eval_qp_instance(ctx, &sub.caps, &sub.q, binders, &pc),
        held_at,
        wildcard,
        effort,
    )
}

/// [`set_within`] the set `held`.
fn set_within_set(
    ctx: &mut VerifyContext<'_>,
    sub: &QuantChunk,
    extra_pc: &[(Id, Polarity)],
    held: &QuantChunk,
    wildcard: WildcardAsks,
    effort: Effort,
) -> Result<bool, VerifyError> {
    set_within(
        ctx,
        sub,
        extra_pc,
        &mut |ctx, addr| Ok(PermSum::of(&qp_perm_at(ctx, held, addr)?)),
        wildcard,
        effort,
    )
}

/// Index of the first held set of `kind` that covers `exhaled` by itself.
///
/// Each set is asked as an [`Effort::Probe`]: all but the covering one are
/// expected to fail, and with none [`covered_by_sum`] decides. If one amount is to be taken
/// from all locations (`one_amount`, with the path condition of the take), a set for which
/// [there may be none](one_amount_is_enough) is passed over.
pub(super) fn find_covering_qp(
    ctx: &mut VerifyContext<'_>,
    heap: &Heap,
    kind: &LocationKind,
    exhaled: &QuantChunk,
    one_amount: Option<&[(Id, Polarity)]>,
) -> Result<Option<usize>, VerifyError> {
    for (i, held) in heap.qp_chunks_of(kind).iter().enumerate() {
        if let Some(pc) = one_amount
            && !one_amount_is_enough(ctx, exhaled, std::slice::from_ref(held), pc)
        {
            continue;
        }
        if set_within_set(
            ctx,
            exhaled,
            &[],
            held,
            WildcardAsks::AnyShare,
            Effort::Probe,
        )? {
            return Ok(Some(i));
        }
    }
    Ok(None)
}

/// Whether every location of which the set `q` at `caps` has a positive amount is one of
/// which the set that `held` was produced as has one, too. What was taken from it, its scale
/// and where it is held do not count. The calls of `q` are checked under `pc`.
///
/// The graph alone is asked: a caller goes on without the answer.
pub(super) fn lies_within(
    ctx: &mut VerifyContext<'_>,
    q: &QuantChunks,
    caps: &Captures,
    pc: &[(Id, Polarity)],
    held: &QuantChunk,
) -> Result<bool, VerifyError> {
    let unscaled = |caps: &Captures| Captures {
        scale: None,
        ..caps.clone()
    };
    let whole = QuantChunk::unconditional(SetBody {
        caps: unscaled(&held.caps),
        pc: Cube::from(&held.eval_pc()[..]),
        taken: Rc::from([]),
        ..(**held).clone()
    });
    let caps = unscaled(caps);
    ctx.pause_recipe(|ctx| {
        ctx.with_scratch_graph(|ctx| {
            let ys = fresh_binders(ctx, q);
            let part = eval_qp_instance(ctx, &caps, q, &ys, pc)?;
            let holds = |ctx: &mut VerifyContext<'_>, there: &ChunkPerm| {
                let there = PermSum::of(there);
                let asks = WildcardAsks::AnyShare;
                prove_sufficient_aligned(ctx, &there, &part.perm, asks, &[], Effort::Probe)
            };
            // Mostly the two go over the same things, and the binding is the same.
            // The inverses are known only where the set is held.
            if q.bound == whole.q.bound {
                let at = eval_qp_instance(ctx, &whole.caps, &whole.q, &ys, &whole.pc)?;
                let there = gate_at(ctx, at.perm, at.addr, part.addr);
                if holds(ctx, &there) {
                    return Ok(true);
                }
            }
            let there = qp_perm_at(ctx, &whole, part.addr)?;
            Ok(holds(ctx, &there))
        })
    })
}

/// Whether `a` and `b` name the same locations with the same amounts, each
/// within the other. What was taken from either counts, so a set that gave
/// something away is not the same as its origin.
pub(super) fn same_footprint(
    ctx: &mut VerifyContext<'_>,
    a: &QuantChunk,
    b: &QuantChunk,
    effort: Effort,
) -> bool {
    let within = |ctx: &mut VerifyContext<'_>, sub, held| {
        set_within_set(ctx, sub, &[], held, WildcardAsks::ItsAmount, effort)
            // The bodies evaluated once already, at their inhales.
            .unwrap_or_else(|e| panic!("chunk set body failed to re-evaluate: {e:?}"))
    };
    within(ctx, a, b) && within(ctx, b, a)
}

/// Whether the exhaled set is covered by everything `heap` holds together: at
/// each location it names, its amount is at most the total of all holders
/// there ([`View::all_shares`]). The fallback when no single held set covers it.
pub(super) fn covered_by_sum(
    ctx: &mut VerifyContext<'_>,
    heap: &Heap,
    kind: &LocationKind,
    exhaled: &QuantChunk,
) -> Result<bool, VerifyError> {
    let pc = exhaled.eval_pc();
    let mut held_at =
        |ctx: &mut VerifyContext<'_>, addr| Ok(heap.view(&pc).all_shares(ctx, kind, addr)?.total());
    set_within(
        ctx,
        exhaled,
        &[],
        &mut held_at,
        WildcardAsks::AnyShare,
        Effort::Obligation,
    )
}

/// What the holder `at` of `before` gives up at `addr` when `demand` is split
/// greedily over all holders there (`Shares::greedy_takes`); `0` when `demand` does
/// not name `addr` or `at` does not hold it. Evaluated under `guard`, the
/// exhale's path condition.
///
/// A wildcard demand's amount is unknown: it is bounded here by
/// what all holders held together ([`bound_wildcard_take`]), so the greedy
/// split covers it and the location keeps a positive remainder. Consistent
/// because [`covered_by_sum`] proved that total positive wherever something is
/// demanded, under the exhale's path condition, which `guard` extends.
fn share_at(
    ctx: &mut VerifyContext<'_>,
    demand: &QuantChunk,
    before: &Heap,
    at: HolderAt,
    addr: Id,
    guard: &[(Id, Polarity)],
) -> Result<Id, VerifyError> {
    let zero = expr!(ctx, 0 / 1);
    let d = qp_perm_at(ctx, demand, addr)?;
    let kind = LocationKind::from_addr_type(&demand.q.loc_ty).expect("QP loc_ty must be Addr");
    let shares = before.view(guard).all_shares(ctx, &kind, addr)?;
    if demand.caps.is_wildcard() {
        let total = shares.total().to_id(ctx);
        bound_wildcard_take(ctx, &d, total, guard);
    }
    let d = d.to_id(ctx);
    let takes = shares.greedy_takes(ctx, d);
    Ok(shares
        .iter()
        .position(|h| h.at == at)
        .map_or(zero, |i| takes[i]))
}

/// Take the exhaled set from all holders together, after [`covered_by_sum`]
/// proved they hold enough. The split is greedy in `View::all_shares` order: a
/// single chunk gives up its share at its own address at once; a held set
/// records a [`Taken::Share`], evaluated at each later lookup.
pub(super) fn take_spread(
    ctx: &mut VerifyContext<'_>,
    heap: &Heap,
    kind: &LocationKind,
    exhaled: QuantChunk,
) -> Result<Heap, VerifyError> {
    let pc = exhaled.eval_pc();
    let mut out = heap.clone();
    for c in heap.chunks_of(kind) {
        let take = share_at(ctx, &exhaled, heap, HolderAt::Chunk(c.addr), c.addr, &pc)?;
        let take = exhaled.gate(ctx, ChunkPerm::leaf(take));
        // Taken from the bare amount, the remainder keeping the chunk's presence.
        let rest =
            c.map_perm(|held| crate::verify::heap::algebra::perm_sub_aligned(ctx, held, &take));
        out = out.with_chunk(kind, rest);
    }
    let sets = heap.qp_chunks_of(kind);
    let finitely_many_amounts = takes_finitely_many_amounts(ctx, &exhaled, sets, pc.as_slice());
    let multiples = are_multiples(ctx, sets, &exhaled, pc.as_slice());
    for (i, set) in sets.iter().enumerate() {
        let set = set.with_taken_by(
            ctx,
            &exhaled,
            Taken::Share {
                demand: exhaled.clone(),
                before: heap.clone(),
                holder: i,
                pc: pc.as_slice().into(),
                finitely_many_amounts,
                multiples,
            },
        );
        out = out.with_qp_chunk_replaced(kind, i, set);
    }
    Ok(out)
}

/// `heap` after `exhaled` was taken from the `i`th chunk set of `kind`, which is known to
/// cover it ([`find_covering_qp`]).
///
/// When the exhale takes everything the set still holds (the usual hand-off
/// of a whole set to a loop or a callee), the set is dropped instead: it holds
/// no permission, so nothing can be read through it, and later unions and
/// reads do not have to look past it. This has to be so wherever the heap exists,
/// not only under the exhale's own path condition: `exhale b ==> (forall ..)` takes
/// nothing where `b` is false, and the heap goes on there, too.
pub(super) fn take_from_qp(
    ctx: &mut VerifyContext<'_>,
    heap: &Heap,
    kind: &LocationKind,
    i: usize,
    exhaled: QuantChunk,
) -> Heap {
    let held = &heap.qp_chunks_of(kind)[i];
    // A probe: on `false` the set stays, with the take recorded.
    let emptied = set_within_set(
        ctx,
        held,
        &heap.region,
        &exhaled,
        WildcardAsks::ItsAmount,
        Effort::Probe,
    )
    // The body evaluated once already, at its inhale.
    .unwrap_or_else(|e| panic!("chunk set body failed to re-evaluate: {e:?}"));
    if emptied {
        return heap.with_qp_chunk_removed(kind, i);
    }
    let mut exhaled = exhaled;
    // The exhaled set's values are the held set's. Recorded as taken, it is
    // never read by its recipe.
    exhaled.value_map = Value::plain(held.value_map.id);
    let held = held.with_taken_by(ctx, &exhaled, Taken::Set(SetBody::clone(&exhaled)));
    heap.with_qp_chunk_replaced(kind, i, held)
}

/// The chunk set of `q` with its captured temps already resolved to `caps`:
/// either from the live state (an inhale or exhale of the set) or rebuilt from
/// a resource footprint slot's recipes at a call site (`walk_footprint`).
/// Proves what `check` asks of it under `pc_lits` ([`check_qp_well_formed`])
/// and assumes the inverse axiom that injectivity licenses. It holds the value
/// map `value_map`, with its recipe.
pub(super) fn quant_chunk_from_caps(
    ctx: &mut VerifyContext<'_>,
    q: &Rc<vmir::QuantChunks>,
    caps: Captures,
    pc_lits: &[(Id, Polarity)],
    value_map: Value,
    check: QpCheck,
) -> Result<QuantChunk, VerifyError> {
    if let Err(e) = check_qp_well_formed(ctx, q, &caps, pc_lits, check) {
        crate::verify::qp_trace::note(|| format!("well-formedness: FAILED ({e:?})"));
        return Err(e);
    }
    crate::verify::qp_trace::note(|| match check {
        QpCheck::Established => "well-formedness: established, not checked".to_string(),
        QpCheck::InhaleAssumingInjectivity => {
            "body checked, receiver injectivity assumed on inhale".to_string()
        }
        _ => format!("well-formedness ({check:?}): proven"),
    });
    // One binding per location: assume the inverse axiom that names it.
    let inv = mint_and_assume_inverse_axiom(ctx, q, &caps, pc_lits)?;
    Ok(QuantChunk::unconditional(SetBody {
        origin: SetId::fresh(ctx),
        q: q.clone(),
        caps,
        inv,
        pc: pc_lits.into(),
        taken: Rc::from([]),
        value_map,
    }))
}
