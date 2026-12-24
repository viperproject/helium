//! Verified-body **definitions**: a function's or resource's body captured once
//! as an add-only **term recipe** and rebuilt at each call site with
//! [`build_instance_releasing_tokens`](crate::verify::rewrite::build_instance_releasing_tokens) (formal params →
//! actual args). Unlike the earlier e-graph certificates these import **no
//! e-classes**, so a merge proven during the body's own verification (e.g. a
//! precondition equality) never rides along into a caller — the caller re-derives
//! whatever it needs itself. See the plan's Findings B/C.

use crate::dhash::HashMap;
use crate::verify::context::VerifyContext;
use crate::verify::egraph::Id;
use crate::verify::error::VerifyError;
use crate::verify::func_registry::FuncRegistry;
use crate::verify::heap::{LocationKind, Locations};
use crate::verify::lang::{FuncId, RecipeId, Symbolic};
use crate::verify::quant::Resolution;
use crate::verify::rewrite::{AxiomInst, AxiomPure};
use crate::vmir;
use crate::vmir::{MemberId, PermInst, PermVal, Polarity, Type, Val};
use std::collections::BTreeSet;
use std::rc::Rc;

/// A (non-recursive) function's verified body as a **pure term recipe** — the
/// definition `f(params) == <steps>[res]`, add-only. Unlike a certificate this
/// imports **no e-classes**: the function unfold rule rebuilds `steps` at each
/// call site with [`build_instance_releasing_tokens`](crate::verify::rewrite::build_instance_releasing_tokens)
/// (params → args), so precondition-derived merges from the body's verification
/// never ride along (Finding B). `steps` is in dense recipe-temp space (params at
/// `Val::Temp(0..n_params)`, one slot per step); `res` is the result Val.
#[derive(Clone)]
pub(crate) struct FunctionDefinition {
    pub(crate) n_params: usize,
    pub(crate) steps: Vec<AxiomInst>,
    /// The body's result value — `None` for an **abstract** function, whose
    /// synthesized definition carries only `facts` (its guarded post axiom)
    /// and installs no definitional union.
    pub(crate) res: Option<Val>,
    /// The function's limited-twin id `f'`, `Some` iff the function is
    /// (mutually) recursive. When set, its unfold rule additionally frames
    /// `f(x) == f'(x)` at every full occurrence, and the recipe's own in-SCC
    /// recursive calls already target `f'` (uninterpreted) so unfolding halts
    /// after one level. `None` for a non-recursive function (unchanged behavior).
    pub(crate) limited: Option<FuncId>,
    /// Temps holding a nested callee's `g%pre(gargs)` token — Silicon's
    /// `bodyPreconditionPropagation`, emitted as an ordinary `App` step whose
    /// value is never read (see [`RecipeBuilder::token_steps`]). Rebuilding a step
    /// only *adds* the node, which makes `g` materializable here; the unfold rule
    /// additionally releases each of these under the enclosing `f%pre` truth, so a
    /// nested callee's axioms activate exactly when this body's own do, and onlyg
    /// under the body-internal condition guarding the nested call.
    pub(crate) token_steps: Vec<TokenStep>,
    /// The **only** thing this function publishes to a caller:
    /// `f#ensures(params, f(params))` (`f'` when recursive), built from the
    /// declaration's `ensures` link — never from the body. `None` when the
    /// function declares no `ensures`.
    ///
    /// Replayed as `f%pre(args) ⟹ post` at every occurrence of `f(args)`
    /// (Silicon's `post` axiom), and at limited-twin occurrences too, which is
    /// what makes induction over a recursive call work. Carries no guards of its
    /// own: the call-site token is minted exactly where the precondition was
    /// checked, so a second conjunct restating it would add nothing.
    pub(crate) post: Option<PostRecipe>,
}

/// A function's exported postcondition as a **standalone** recipe over the
/// params alone: `Temp(0..n_params)` are the args, then one temp per step, and
/// `res` is `f#ensures(params, f(params))`.
///
/// Standalone, and not a slice of [`FunctionDefinition::steps`], is the whole
/// point: it mentions no body temp, so it can be replayed at an occurrence where
/// no body was materialized. That is what lets the definitional union's presence
/// gate actually gate — an occurrence no call produced pays for the post and
/// nothing else.
#[derive(Clone)]
pub(crate) struct PostRecipe {
    pub(crate) steps: Vec<AxiomInst>,
    pub(crate) res: Val,
    /// The `#ensures` member's own presence token,
    /// `f#ensures%pre(link_args, f(params))` — one more step of `steps`, so
    /// replaying the recipe *adds* the node, and the unfold rule additionally
    /// releases its truth under the call-site `f%pre`.
    ///
    /// A `#ensures` is an ordinary function whose only occurrence is here: no
    /// call ever mints its token, so without this it would never unfold and the
    /// callees it names would stay opaque at the caller. Silicon's
    /// `postPreconditionPropagationAxiom` (`FunctionData.scala:311`),
    /// `f%pre ⟹ tr(post)`, is the same release — our post *is* one opaque call,
    /// so `tr` of it is exactly this token.
    ///
    /// Presence, not knowledge: it licenses unfolding, it does not state that the
    /// postcondition holds. That is [`PostRecipe::res`], released beside it.
    /// `None` only for a declaration whose `ensures` link has no member.
    pub(crate) token: Option<Val>,
}

/// One propagated token: a nested callee's `g%pre(gargs)`, or the token of a
/// quantifier that makes calls ([`Calls`](crate::verify::rewrite::Calls)), plus
/// the **callee-internal** path condition guarding what produced it.
/// Released as `guards ==> token` (and, in a function definition, additionally
/// under the enclosing `f%pre` — see `rewrite::function`), giving
/// `f_pre(a) ==> (b[x:=a] ==> g_pre(gargs[x:=a]))` for a body
/// `f(x) { b ? g(x) : .. }`. Without the guards the release is too eager: `g`'s
/// own axioms would fire at args where this body never calls it.
///
/// Distinct from [`FunctionDefinition::post`]: that is a *fact* about the
/// callee's value, released once on the first build; this is a *presence* stamp,
/// re-released on every (re-)union so a propagation-minted token can still
/// reach a call that was first built without one.
///
/// `guards` is outermost-first and folded innermost-first at release.
#[derive(Clone)]
pub(crate) struct TokenStep {
    pub(crate) token: Val,
    pub(crate) guards: Vec<(Val, Polarity)>,
}

/// One seed slot of a [`BodyRecipe`]: resolved at graft time to an actual arg or
/// an earlier footprint slot's (caller-supplied) value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SeedRef {
    Param(usize),
    /// The value of footprint slot `i` — supplied at graft time (read from the heap
    /// on an exhale, fresh or projected from a snapshot on an inhale). A
    /// value-dependent inner address (`list(this.next)`) references an earlier
    /// slot's value this way.
    SlotValue(usize),
    /// Step `i` of those that this walk of the resource has built already, for earlier
    /// conditions and tokens. Only in [`SlotRecipe::front`] and [`ResourceDefinition::rest`].
    Built(usize),
}

impl SeedRef {
    /// The seed at a graft site: a param resolves to `args`, a slot
    /// value to the values `slots` supplied so far, a step to those `built` so far.
    pub(crate) fn resolve<T: Clone>(&self, args: &[T], slots: &[T], built: &[T]) -> T {
        match self {
            SeedRef::Param(k) => args[*k].clone(),
            SeedRef::SlotValue(j) => slots[*j].clone(),
            SeedRef::Built(i) => built[*i].clone(),
        }
    }
}

/// A self-contained pure recipe rebuilt at a call site with
/// [`build_instance_releasing_tokens`](crate::verify::rewrite::build_instance_releasing_tokens). Its `steps` live
/// in dense recipe-temp space: `Val::Temp(0..seed_refs.len())` are the seed
/// (resolved per `seed_refs`), then one temp per step. `res` is the output Val.
#[derive(Clone)]
pub(crate) struct BodyRecipe {
    pub(crate) seed_refs: Vec<SeedRef>,
    pub(crate) steps: Vec<AxiomInst>,
    pub(crate) res: Val,
    /// Temps holding the token of a call or a quantifier, kept by
    /// [`RecipeBuilder::slice_with_tokens`] (their values are never read, so the
    /// backward closure would otherwise prune them). Rebuilding a step only *adds*
    /// the node; [`Self::build`] additionally releases each token's truth, which is
    /// what lets a contract-introduced function application unfold at a client.
    /// Released under the **graft site's** path condition, which the caller passes
    /// to [`Self::build`]: a resource has no enclosing `f%pre` to inherit, but a
    /// graft on one arm of a branch must no more release its callees' axioms on the
    /// other arm than a function call's own token may. Each token's body-internal
    /// guards apply inside that (see [`TokenStep`]).
    pub(crate) token_steps: Vec<TokenStep>,
}

impl BodyRecipe {
    /// Rebuild this recipe in `ctx`, resolving each seed slot via `resolve`. It is
    /// built in every graph of `ctx`: it releases tokens, and its new terms trigger
    /// rules.
    ///
    /// `pc` is the graft site's path condition (outermost-first), applied to the
    /// [`Self::token_steps`] releases — the built terms themselves need no guard,
    /// being terms rather than facts.
    pub(crate) fn build(
        &self,
        ctx: &mut VerifyContext<'_>,
        resolve: impl Fn(&SeedRef) -> Id,
        pc: &[(Id, Polarity)],
    ) -> Id {
        self.build_steps(ctx, resolve, pc).1
    }

    /// [`Self::build`], with the classes of the steps.
    pub(crate) fn build_steps(
        &self,
        ctx: &mut VerifyContext<'_>,
        resolve: impl Fn(&SeedRef) -> Id,
        pc: &[(Id, Polarity)],
    ) -> (Vec<Id>, Id) {
        let seed: Vec<Id> = self.seed_refs.iter().map(resolve).collect();
        let (steps, res) = ctx.state(&seed, pc, |graph, seed, pc| {
            crate::verify::rewrite::build_instance_releasing_tokens(
                graph,
                &self.steps,
                &self.res,
                seed,
                &self.token_steps,
                pc,
            )
        });
        // A spread map means nothing without its definition, so state it with the map.
        for inst in &self.steps {
            for (definition, caps) in definitions_named_by(ctx.alloc, inst) {
                let caps: Vec<Id> = caps
                    .iter()
                    .map(|v| match v {
                        Val::Temp(i) if *i < seed.len() => seed[*i],
                        Val::Temp(i) => steps[i - seed.len()],
                        Val::Literal(l) => ctx.add(Symbolic::Lit(l.clone())),
                    })
                    .collect();
                crate::verify::heap::assume_definition(ctx, definition, &caps);
            }
        }
        (steps, res)
    }
}

/// The definitions of the function that `inst` applies, if that is a spread map, each with
/// its captures ([`FuncRegistry::spread_definitions`]).
fn definitions_named_by(alloc: &FuncRegistry, inst: &AxiomInst) -> Vec<(RecipeId, Vec<Val>)> {
    let AxiomInst::Val(AxiomPure::App { func, args, .. }) = inst else {
        return Vec::new();
    };
    let definitions = alloc.spread_definitions(*func).iter();
    definitions
        .map(|(definition, of)| (*definition, of.iter().map(|&i| args[i].clone()).collect()))
        .collect()
}

/// A footprint slot's permission in recipe space: the IR's `p`-temp steps with
/// every operand replaced by its own recipe. `res` names the result — an inline
/// leaf, or `PermVal::Temp(i)` indexing `steps`, which live in their own dense
/// space (`Temp(i)` refers to `steps[i]`, and a step only ever names earlier
/// ones).
///
/// Deliberately **not** flattened into [`AxiomInst`] steps. A permission amount
/// is a pure function of the params and earlier slot values, so it belongs in a
/// recipe — but a `wildcard` is not an amount, it is a symbolic picked when the
/// slot is grafted. Flattening used to force an `AxiomPure::Wildcard` *step* to
/// exist, and a step is rebuilt wherever the recipe is rebuilt — including inside
/// a rule's action, which has no `VerifyContext` and so minted from a
/// process-global counter. Keeping the permission in its own space means
/// `build_perm` does the picking, at a site that holds `ctx`.
#[derive(Clone)]
pub(crate) struct PermRecipe<A = BodyRecipe> {
    pub(crate) steps: Vec<PermInst<A>>,
    pub(crate) res: PermVal<A>,
}

impl<A> PermRecipe<A> {
    /// Whether any leaf of this permission is a `wildcard`. Shape-only, so it
    /// serves both spaces — the same predicate the IR side asks.
    pub(crate) fn has_wildcard(&self) -> bool {
        self.res.is_wildcard() || self.steps.iter().any(PermInst::has_wildcard_arm)
    }

    /// Rebuild with every operand mapped through `f` (one `slice` per operand
    /// when going from body temps to standalone recipes), shape preserved.
    pub(crate) fn try_map<B, E>(
        &self,
        f: &mut impl FnMut(&A) -> Result<B, E>,
    ) -> Result<PermRecipe<B>, E> {
        Ok(PermRecipe {
            steps: self
                .steps
                .iter()
                .map(|st| st.try_map(f))
                .collect::<Result<Vec<_>, E>>()?,
            res: self.res.try_map(f)?,
        })
    }
}

/// One footprint slot of a [`ResourceDefinition`]: its location kind and the
/// type of the slot's value, plus how to rebuild the slot at a call site.
#[derive(Clone)]
pub(crate) struct SlotRecipe {
    pub(crate) kind: LocationKind,
    /// The type of `SlotValue(i)`: the field/predicate value for a single
    /// slot, `ValueMap(loc_ty)` for a quantified one.
    pub(crate) elem: Type,
    pub(crate) shape: SlotShape<BodyRecipe, PermRecipe>,
    /// The conditions between the previous slot and this one, as one boolean (`true` if there
    /// are none). Its `token_steps` are the tokens of the calls there and in this slot. A walk
    /// builds it before the slot, so it states each token of the resource once.
    pub(crate) front: BodyRecipe,
}

/// What distinguishes a single `acc(e.f, p)` from a quantified
/// `forall xs :: c ==> acc(e.f, p)`. Generic so that `RecipeBuilder` can hold
/// the same shape over `Val`s while the walk is still running.
#[derive(Clone)]
pub(crate) enum SlotShape<R, P> {
    /// One location: its address and permission.
    Single { addr: R, perm: P },
    /// A chunk set: the quantifier body (in vmir temp space) and a recipe for
    /// each value it captures from the resource body (`q.free_temps()`),
    /// keyed by the captured temp's index.
    Quant {
        q: Rc<vmir::QuantChunks>,
        caps: Vec<(usize, R)>,
        /// What stands for the body's heap reads and calls. Decided where the
        /// resource is checked, in the heap the body names there and with proof
        /// that it frames them; a use rebuilds the stand-ins and proves nothing.
        reads: (Resolution, Vec<R>),
        /// The conditions in front of the set, branches and earlier conjuncts:
        /// the calls of the body were checked under them.
        guards: Vec<(R, Polarity)>,
        /// Which locations it holds something of, as a snapshot names them. Only for a
        /// predicate and a function's precondition: no other snapshot is compared.
        locs: Option<Locations>,
    },
}

/// A resource's verified body as a **pure term recipe**. Each call site rebuilds
/// the footprint addresses, permissions, and conditions from these recipes
/// (params → args, slot values supplied by the caller), importing no e-classes;
/// the caller re-derives any merge it needs via its own `heap_union` (Finding C).
#[derive(Clone)]
pub(crate) struct ResourceDefinition {
    pub(crate) footprint: Vec<SlotRecipe>,
    /// What stands behind the last slot, as [`SlotRecipe::front`].
    pub(crate) rest: BodyRecipe,
}

impl ResourceDefinition {
    /// Whether the locations of a later slot are named by the value of the slot `i`.
    pub(crate) fn is_named_later(&self, i: usize) -> bool {
        self.footprint[i + 1..].iter().any(|slot| {
            matches!(&slot.shape, SlotShape::Quant { locs: Some(locs), .. } if locs.names_slot(i))
        })
    }
}

/// One step of a [`RecipeBuilder`] stream: either a **seed** (a footprint
/// slot's value placeholder, resolved at graft time — resources only) or an
/// ordinary pure step. Temps are dense over the combined stream, so a seed can
/// be introduced mid-body without renumbering.
enum RecipeStep {
    Seed(SeedRef),
    Inst(AxiomInst),
}

impl SlotShape<BodyRecipe, PermRecipe> {
    /// Whether the slot holds something wherever its resource does
    /// ([`crate::verify::quant::slot_presence`]).
    pub(crate) fn is_always_present(&self) -> bool {
        match self {
            SlotShape::Single { perm, .. } => matches!(perm.res, PermVal::Wildcard),
            SlotShape::Quant { guards, .. } => guards.is_empty(),
        }
    }
}

/// A footprint slot in the temps of a [`RecipeBuilder`], the conditions between the slot
/// before it and this one, and how many tokens were emitted before it.
struct PendingSlot {
    kind: LocationKind,
    elem: Type,
    shape: SlotShape<Val, PermRecipe<Val>>,
    front: Val,
    tokens_before: usize,
}

/// The recipe under construction during a function's or resource's **single**
/// eval walk: pure steps are mirrored into this stream as the body is
/// evaluated, so the certificate falls out of verification itself (no second
/// purify walk to keep in arm-parity). Recipe-temp space: `Temp(0..n_params)`
/// are the params (identity), then one temp per step.
///
/// Equal steps are one step, as equal terms are one e-class. So a term that is written out
/// again, such as the address of a slot at each of its uses, adds nothing, and what is
/// recorded stays as small as the terms are with their sharing.
pub(crate) struct RecipeBuilder {
    n_params: usize,
    steps: Vec<RecipeStep>,
    /// The temp of each `Inst` among the steps.
    temps: HashMap<AxiomInst, Val>,
    /// In-SCC callees (a recursion cycle's members), lowered to their limited
    /// twin so a downstream unfold halts after one level.
    recursive_scc: Option<crate::dhash::HashSet<MemberId>>,
    /// Set when the walked body is a postcondition (`f#ensures`). A recursive
    /// call there propagates no `f%pre` token (see
    /// [`Self::propagates_recursive_token`]).
    post_contract: bool,
    /// Footprint slots recorded by a resource body's `acc`s, in body order:
    /// the slot's location kind, element type, and the recipe temps of its
    /// address and permission (sliced into standalone [`SlotRecipe`]s at the
    /// end of the walk).
    pending_slots: Vec<PendingSlot>,
    /// The conditions behind the last of these slots ([`Self::emit_condition`]).
    front: Val,
    /// Steps that no result is computed from: the tokens of the calls and
    /// quantifiers. [`Self::slice_with_tokens`] keeps them. Without them a resource
    /// recipe replayed at a client mints the callee application without its token,
    /// leaving the callee's body permanently un-unfolded at that occurrence
    /// (function bodies are unaffected: they keep every step via
    /// `into_function_parts`). Each carries the callee-internal pc of the call it
    /// accompanies (see [`TokenStep`]).
    token_steps: Vec<TokenStep>,
}

impl RecipeBuilder {
    pub(crate) fn new(
        n_params: usize,
        recursive_scc: Option<crate::dhash::HashSet<MemberId>>,
    ) -> Self {
        Self {
            n_params,
            steps: Vec::new(),
            temps: HashMap::default(),
            recursive_scc,
            post_contract: false,
            pending_slots: Vec::new(),
            front: vmir::TRUE,
            token_steps: Vec::new(),
        }
    }

    /// Mark the walked body as a postcondition (`f#ensures`).
    pub(crate) fn post_contract(mut self) -> Self {
        self.post_contract = true;
        self
    }

    /// Emit the token `func(args)` of a call or a quantifier (see
    /// [`Self::token_steps`]), together with the callee-internal path condition it
    /// holds under (see [`TokenStep`]).
    pub(crate) fn emit_token(
        &mut self,
        func: FuncId,
        type_args: Vec<Type>,
        args: Vec<Val>,
        guards: Vec<(Val, Polarity)>,
    ) {
        let token = self.emit(AxiomPure::App {
            func,
            type_args,
            args,
        });
        self.token_steps.push(TokenStep { token, guards });
    }

    /// Record `fact`, a definition that holds for any arguments (a recipe
    /// temp of `Bool`), to be released wherever the recipe is instantiated: an
    /// orphan step like a `g%pre` token, with no guard.
    pub(crate) fn record_definition(&mut self, fact: Val) {
        self.token_steps.push(TokenStep {
            token: fact,
            guards: Vec::new(),
        });
    }

    /// The resource states here that `v` holds where all of `pc` do.
    pub(crate) fn emit_condition(&mut self, v: Val, pc: &[(Val, Polarity)]) {
        let holds = pc.iter().rev().fold(v, |holds, (c, p)| {
            let (then, els) = match p {
                Polarity::Positive => (holds, vmir::TRUE),
                Polarity::Negative => (vmir::TRUE, holds),
            };
            self.emit(AxiomPure::Ternary(c.clone(), then, els))
        });
        self.front = match std::mem::replace(&mut self.front, vmir::TRUE) {
            vmir::TRUE => holds,
            front => self.emit(AxiomPure::Ternary(front, holds, vmir::FALSE)),
        };
    }

    fn next_temp(&self) -> Val {
        Val::Temp(self.n_params + self.steps.len())
    }

    pub(crate) fn emit(&mut self, p: AxiomPure) -> Val {
        self.emit_inst(AxiomInst::Val(p))
    }

    fn emit_inst(&mut self, inst: AxiomInst) -> Val {
        if let Some(v) = self.temps.get(&inst) {
            return v.clone();
        }
        let v = self.next_temp();
        self.temps.insert(inst.clone(), v.clone());
        self.steps.push(RecipeStep::Inst(inst));
        v
    }

    /// The recipe of `0 < perm` for a permission already in this walk's temp
    /// space (`eval::perm_recipe`): `0 < v` for an amount, `true` for a
    /// `wildcard` (positive by definition), and an `ite` through each branch.
    /// The walk-space counterpart of `quant::presence`.
    pub(crate) fn emit_positive(&mut self, perm: &PermRecipe<Val>) -> Val {
        fn go(rb: &mut RecipeBuilder, p: &PermVal<Val>, steps: &[PermInst<Val>]) -> Val {
            match p {
                PermVal::Amount(v) => {
                    rb.emit(AxiomPure::Binary(vmir::BinOp::LtR, vmir::none(), v.clone()))
                }
                PermVal::Wildcard => vmir::TRUE,
                PermVal::Temp(i) => {
                    let PermInst::Ite(c, t, e) = &steps[*i];
                    let (t, e) = (go(rb, t, steps), go(rb, e, steps));
                    rb.emit(AxiomPure::Ternary(c.clone(), t, e))
                }
            }
        }
        go(self, &perm.res, &perm.steps)
    }

    /// The index from which the temps of steps that are prepared elsewhere have to count
    /// ([`Self::emit_steps`]).
    pub(crate) fn next_index(&self) -> usize {
        self.n_params + self.steps.len()
    }

    /// Emit `steps`, whose temps count from [`Self::next_index`]. Returns their result `res`.
    pub(crate) fn emit_steps(&mut self, steps: &[AxiomInst], res: &Val) -> Val {
        let first = self.next_index();
        let mut emitted: Vec<Val> = Vec::with_capacity(steps.len());
        let moved = |emitted: &[Val], v: &Val| match v {
            Val::Temp(i) if *i >= first => emitted[*i - first].clone(),
            v => v.clone(),
        };
        for step in steps {
            let step = map_operands(step, |v| moved(&emitted, v));
            emitted.push(self.emit_inst(step));
        }
        moved(&emitted, res)
    }

    /// An unspecified value of type `ty`, `unwrap(None)`: for a read that no path reaches.
    pub(crate) fn emit_unspecified(&mut self, alloc: &FuncRegistry, ty: Type) -> Val {
        let none = self.emit(AxiomPure::App {
            func: alloc.option_none(),
            type_args: vec![ty.clone()],
            args: Vec::new(),
        });
        self.emit(AxiomPure::App {
            func: alloc.option_value(),
            type_args: vec![ty],
            args: vec![none],
        })
    }

    pub(crate) fn emit_forall(
        &mut self,
        recipe: crate::verify::lang::RecipeId,
        type_args: Vec<crate::vmir::Type>,
        caps: Vec<Val>,
    ) -> Val {
        self.emit_inst(AxiomInst::Forall {
            recipe,
            type_args,
            caps,
        })
    }

    pub(crate) fn emit_seed(&mut self, s: SeedRef) -> Val {
        let v = self.next_temp();
        self.steps.push(RecipeStep::Seed(s));
        v
    }

    pub(crate) fn is_recursive_callee(&self, m: MemberId) -> bool {
        self.recursive_scc.as_ref().is_some_and(|s| s.contains(&m))
    }

    /// Whether a recursive call in this body propagates its `f%pre` token.
    ///
    /// In a function body it must: that token is what gates the post the
    /// limited twin's rule replays at the recursive unroll (Silicon's
    /// `bodyPreconditionPropagation` covers recursive calls too). In a
    /// postcondition it must not: the posts of an SCC whose members mention each
    /// other in their `ensures` (Prusti's `make_generic_s_T`/`make_concrete_s_T`)
    /// would then mint each other's tokens without end, building ever deeper
    /// `g'(f'(g'(..)))` terms wherever the path condition keeps the equalities
    /// that would collapse them undecided.
    pub(crate) fn propagates_recursive_token(&self) -> bool {
        !self.post_contract
    }

    /// Consume the builder into a function definition's parts. A function
    /// stream contains no `Seed` steps (params are pre-seeded), so it converts
    /// 1:1 — `token_steps` index into the same shared stream, as does the post
    /// fact the caller appends afterwards.
    ///
    /// The definitions of the spread maps it names are stated wherever it unfolds, as
    /// [`BodyRecipe::build`] does for a resource.
    pub(crate) fn into_function_parts(
        mut self,
        alloc: &FuncRegistry,
    ) -> Result<(Vec<AxiomInst>, Vec<TokenStep>), VerifyError> {
        let steps = self.steps.iter().filter_map(|step| match step {
            RecipeStep::Inst(inst) => Some(definitions_named_by(alloc, inst)),
            RecipeStep::Seed(_) => None,
        });
        for (definition, caps) in steps.flatten().collect::<Vec<_>>() {
            let stated = self.emit_forall(definition, Vec::new(), caps);
            self.record_definition(stated);
        }
        let steps = self
            .steps
            .into_iter()
            .map(|s| match s {
                RecipeStep::Inst(i) => Ok(i),
                RecipeStep::Seed(_) => Err(VerifyError::Unimplemented(
                    "purify: seed step in a function recipe",
                )),
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok((steps, self.token_steps))
    }

    /// Record a slot of the footprint, after the ones before it; its value.
    pub(crate) fn push_slot(
        &mut self,
        kind: LocationKind,
        elem: Type,
        shape: SlotShape<Val, PermRecipe<Val>>,
    ) -> Val {
        let value = self.emit_seed(SeedRef::SlotValue(self.pending_slots.len()));
        self.pending_slots.push(PendingSlot {
            kind,
            elem,
            shape,
            front: std::mem::replace(&mut self.front, vmir::TRUE),
            tokens_before: self.token_steps.len(),
        });
        value
    }

    /// The types of the values of the slots recorded so far.
    pub(crate) fn slot_types(&self) -> Vec<Type> {
        self.pending_slots.iter().map(|s| s.elem.clone()).collect()
    }

    /// The definition of the resource whose body was walked.
    pub(crate) fn into_resource(self) -> Result<ResourceDefinition, VerifyError> {
        let (mut stated, mut built) = (0, HashMap::default());
        let mut footprint = Vec::with_capacity(self.pending_slots.len());
        for slot in &self.pending_slots {
            let shape = match &slot.shape {
                SlotShape::Single { addr, perm } => SlotShape::Single {
                    addr: self.slice(addr)?,
                    // One `slice` per operand, shape preserved. Permission step
                    // lists are short (a `PermInst::Ite` only arises from a
                    // branch gate or a read-only weakening — see
                    // `Sink::gate_perm`).
                    perm: perm.try_map(&mut |v: &Val| self.slice(v))?,
                },
                SlotShape::Quant {
                    q,
                    caps,
                    reads: (resolution, stands),
                    guards,
                    locs,
                } => SlotShape::Quant {
                    q: q.clone(),
                    reads: (
                        resolution.clone(),
                        (stands.iter())
                            .map(|v| self.slice(v))
                            .collect::<Result<_, _>>()?,
                    ),
                    locs: locs.clone(),
                    caps: (caps.iter())
                        .map(|(k, v)| Ok((*k, self.slice(v)?)))
                        .collect::<Result<_, VerifyError>>()?,
                    guards: (guards.iter())
                        .map(|(v, p)| Ok((self.slice(v)?, *p)))
                        .collect::<Result<_, VerifyError>>()?,
                },
            };
            let tokens = &self.token_steps[stated..slot.tokens_before];
            stated = slot.tokens_before;
            footprint.push(SlotRecipe {
                kind: slot.kind.clone(),
                elem: slot.elem.clone(),
                shape,
                front: self.slice_with_tokens(&slot.front, tokens, &mut built)?,
            });
        }
        Ok(ResourceDefinition {
            footprint,
            rest: self.slice_with_tokens(&self.front, &self.token_steps[stated..], &mut built)?,
        })
    }

    /// A standalone recipe for `out`: the steps it is computed from, without the tokens
    /// of its calls.
    pub(crate) fn slice(&self, out: &Val) -> Result<BodyRecipe, VerifyError> {
        self.slice_with_tokens(out, &[], &mut HashMap::default())
    }

    /// Slice the self-contained [`BodyRecipe`] computing `out` from the shared
    /// stream: backward closure over the step DAG, reached params/seeds become
    /// `seed_refs`, reached steps re-emit densely in original (topological)
    /// order. Shared subterms stay shared.
    ///
    /// `tokens` are kept as well, and stated where the recipe is built. `built` has the
    /// steps of the recipes that are built before this one, numbered in that order. They
    /// become seeds, and the steps of this one are added.
    fn slice_with_tokens(
        &self,
        out: &Val,
        tokens: &[TokenStep],
        built: &mut HashMap<usize, usize>,
    ) -> Result<BodyRecipe, VerifyError> {
        // Token steps are roots in their own right (see `token_steps`), and so
        // is each token's guard: a guard's *defining* steps are not reachable
        // from the result either, so without seeding them the backward closure
        // prunes them and the remap below finds no translation.
        fn temp(v: &Val) -> Option<usize> {
            match v {
                Val::Temp(i) => Some(*i),
                Val::Literal(_) => None,
            }
        }
        let mut stack: Vec<usize> = Vec::new();
        let mut visit = |v: &Val| stack.extend(temp(v));
        visit(out);
        for t in tokens {
            visit(&t.token);
            t.guards.iter().for_each(|(g, _)| visit(g));
        }
        let mut reached = BTreeSet::new();
        while let Some(i) = stack.pop() {
            if !reached.insert(i) || i < self.n_params || built.contains_key(&i) {
                continue;
            }
            if let RecipeStep::Inst(inst) = &self.steps[i - self.n_params] {
                for_each_operand(inst, |v| stack.extend(temp(v)));
            }
        }
        // Seeds first (ascending stream order), then reached steps.
        let mut seed_refs: Vec<SeedRef> = Vec::new();
        let mut new_val: HashMap<usize, Val> = HashMap::default();
        let mut insts: Vec<(usize, &AxiomInst)> = Vec::new();
        for &i in &reached {
            let seed = if let Some(&k) = built.get(&i) {
                SeedRef::Built(k)
            } else if i < self.n_params {
                SeedRef::Param(i)
            } else {
                match &self.steps[i - self.n_params] {
                    RecipeStep::Seed(s) => *s,
                    RecipeStep::Inst(inst) => {
                        insts.push((i, inst));
                        continue;
                    }
                }
            };
            new_val.insert(i, Val::Temp(seed_refs.len()));
            seed_refs.push(seed);
        }
        let mut steps: Vec<AxiomInst> = Vec::with_capacity(insts.len());
        for (i, inst) in insts {
            // Operands precede their use (the stream is topologically sorted),
            // so they are translated before this step's slot is assigned.
            let translated = map_operands(inst, |v| match v {
                Val::Temp(j) => new_val[j].clone(),
                Val::Literal(l) => Val::Literal(l.clone()),
            });
            new_val.insert(i, Val::Temp(seed_refs.len() + steps.len()));
            built.insert(i, built.len());
            steps.push(translated);
        }
        let res = match out {
            Val::Temp(root) => new_val[root].clone(),
            Val::Literal(_) => out.clone(),
        };
        // Remap the tokens into the sliced temp space so `BodyRecipe::build` can
        // release each one's truth. A *guard* that does not remap must never be
        // dropped — that would strengthen the release, which is the unsound
        // direction — so it is an error instead, since the root seeding above is what
        // makes it impossible.
        let mut token_steps: Vec<TokenStep> = Vec::with_capacity(tokens.len());
        for t in tokens {
            let Val::Temp(i) = t.token else { continue };
            let token = new_val[&i].clone();
            let guards =
                t.guards
                    .iter()
                    .map(|(g, pol)| match g {
                        Val::Temp(j) => new_val.get(j).map(|v| (v.clone(), *pol)).ok_or(
                            VerifyError::Unimplemented("purify: token guard pruned by slice"),
                        ),
                        Val::Literal(l) => Ok((Val::Literal(l.clone()), *pol)),
                    })
                    .collect::<Result<Vec<_>, _>>()?;
            token_steps.push(TokenStep { token, guards });
        }
        Ok(BodyRecipe {
            seed_refs,
            steps,
            res,
            token_steps,
        })
    }
}

/// Visit every `Val` operand of a pure recipe step **in place**.
///
/// The mutating traversal is the one [`map_operands`] is built on: rebuilding a
/// step is a `clone` with its operands overwritten, never a re-construction of
/// every variant. That is what makes it impossible to silently drop a
/// *non*-operand field (`func`, `type_args`, `recipe`, a guard's `Polarity`) when
/// a step shape gains one — the old reconstructing form had to restate each of
/// them by hand at every arm.
fn for_each_operand_mut(inst: &mut AxiomInst, mut f: impl FnMut(&mut Val)) {
    match inst {
        AxiomInst::Val(p) => match p {
            AxiomPure::Binary(_, l, r) => {
                f(l);
                f(r);
            }
            AxiomPure::Ternary(c, t, e) => {
                f(c);
                f(t);
                f(e);
            }
            AxiomPure::RealCast(v) => f(v),
            AxiomPure::App { args, .. } => args.iter_mut().for_each(f),
            AxiomPure::Coll { args, .. } => args.iter_mut().for_each(f),
            AxiomPure::CollLit { elem, .. } => f(elem),
        },
        AxiomInst::Forall { caps, .. } => caps.iter_mut().for_each(f),
    }
}

/// Visit each `Val` operand of a pure recipe step.
///
/// Read-only mirror of [`for_each_operand_mut`]: Rust cannot abstract one
/// traversal over mutability without a macro, so the two are kept adjacent and
/// arm-for-arm identical. A step shape that gains an operand must be added to
/// both — but only to the *walk*, never to a rebuild.
fn for_each_operand(inst: &AxiomInst, mut f: impl FnMut(&Val)) {
    match inst {
        AxiomInst::Val(p) => match p {
            AxiomPure::Binary(_, l, r) => {
                f(l);
                f(r);
            }
            AxiomPure::Ternary(c, t, e) => {
                f(c);
                f(t);
                f(e);
            }
            AxiomPure::RealCast(v) => f(v),
            AxiomPure::App { args, .. } => args.iter().for_each(f),
            AxiomPure::Coll { args, .. } => args.iter().for_each(f),
            AxiomPure::CollLit { elem, .. } => f(elem),
        },
        AxiomInst::Forall { caps, .. } => caps.iter().for_each(f),
    }
}

/// Rebuild a pure recipe step with each `Val` operand translated by `tr`.
pub(crate) fn map_operands(inst: &AxiomInst, tr: impl Fn(&Val) -> Val) -> AxiomInst {
    let mut out = inst.clone();
    for_each_operand_mut(&mut out, |v| {
        let mapped = tr(v);
        *v = mapped;
    });
    out
}
