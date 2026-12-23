use crate::dhash::HashMap;
use crate::verify::egraph::Id;
use crate::verify::eval::{
    EvalState, InstPc, OPERAND_RECIPE, check_forall_wd, collect_pc_lits, display_heaps, eval_perm,
    eval_perm_inst, eval_perm_structural, eval_pure_inst, format_inst, get_heap,
    get_heap_unrehomed, pc_lits_raw, perm_recipe, pure_obligations,
};
use crate::verify::heap::{
    Access, ConsumeMode, HeldRecipe, Loc, Locations, QpCheck, QuantSpec, ReadRecipe, SnapSlot,
    Value,
};
use std::rc::Rc;

use crate::verify::cert::{BodyRecipe, PermRecipe, SeedRef, SlotShape};
use crate::verify::func_registry::FuncPreToken;
use crate::verify::lang::FuncId;
use crate::verify::rewrite::PublishedDef;
use crate::vmir::CollKind;
use crate::{
    verify::{
        cert::{FunctionDefinition, ResourceDefinition},
        context::{Effort, ProgramBase, VerifyContext},
        error::VerifyError,
        heap::{ChunkPerm, Heap, LocationKind, Scale},
        lang::Symbolic,
        stats,
        viz::Snapshotter,
    },
    vmir::{
        self, Assign, Bind, Function, HeapInst, Inst, InstKind, Literal, MemberId, Method,
        PathConds, Polarity, PureInst, Resource, Type, Val,
    },
};

/// What a `wildcard` leaf becomes when a footprint slot's permission is grafted.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum WildcardAs {
    /// A freshly minted positive share (`0 < w` assumed) — the real permission.
    Fresh,
    /// Full permission `1`, so a gated wildcard builds the slot's **presence**
    /// indicator `ite(guard, 1, 0)` whose `0 < …` folds to `guard`. Used by a
    /// frame-only exhale, which needs presence but no amount: building the wildcard
    /// would leave un-collapsible `ite` residue in the persistent graph.
    One,
}

/// Graft a footprint slot's permission: [`eval_perm_structural`]'s descent, over a
/// slot recipe instead of an [`EvalState`]. One wildcard is picked per `wildcard`
/// **leaf** reached, eagerly — a leaf under a false guard still mints, and the
/// enclosing `ite` discards it.
///
/// Keeps the **branch structure** as a [`ChunkPerm`] rather than flattening it into
/// one `Ite` term.
///
/// The structure is what lets a consume align the demand's arms against the held
/// permission's (see `heap_subtract`): `ChunkPerm::restrict` takes the matching arm
/// when both branch on the same condition and carries the whole term in otherwise, so
/// precision falls out of the shapes agreeing rather than out of any case analysis
/// here. Flattened into an `Ite`, that structure survives only inside the e-graph term
/// and the consume cannot see it.
///
/// `ChunkPerm::select` is the smart constructor: it flattens arms branching on the
/// same condition, collapses `then ≡ els`, and drops an arm whose condition
/// const-folds — so a wildcard-free program still builds exactly what it did before.
fn build_perm(
    ctx: &mut VerifyContext<'_>,
    perm: &PermRecipe,
    resolve: &impl Fn(&crate::verify::cert::SeedRef) -> Id,
    pc: &[(Id, Polarity)],
    wildcard_as: WildcardAs,
) -> ChunkPerm {
    fn leaf(
        ctx: &mut VerifyContext<'_>,
        pv: &vmir::PermVal<crate::verify::cert::BodyRecipe>,
        built: &[ChunkPerm],
        resolve: &impl Fn(&crate::verify::cert::SeedRef) -> Id,
        pc: &[(Id, Polarity)],
        wildcard_as: WildcardAs,
    ) -> ChunkPerm {
        match pv {
            vmir::PermVal::Amount(r) => ChunkPerm::leaf(r.build(ctx, resolve, pc)),
            // `WildcardAs::One` builds a **presence** indicator, not a share: it is
            // the literal `1`, with no wildcard left in it, so the leaf is concrete.
            vmir::PermVal::Wildcard => match wildcard_as {
                WildcardAs::Fresh => ChunkPerm::wild_leaf(ctx.fresh_wildcard()),
                WildcardAs::One => ChunkPerm::leaf(
                    ctx.add(Symbolic::Lit(Literal::Real(num::BigInt::from(1).into()))),
                ),
            },
            // A step only names earlier ones, so this is always already built.
            vmir::PermVal::Temp(i) => built[*i].clone(),
        }
    }
    let mut built: Vec<ChunkPerm> = Vec::with_capacity(perm.steps.len());
    for step in &perm.steps {
        let vmir::PermInst::Ite(c, t, e) = step;
        let c = c.build(ctx, resolve, pc);
        let t = leaf(ctx, t, &built, resolve, pc, wildcard_as);
        let e = leaf(ctx, e, &built, resolve, pc, wildcard_as);
        built.push(ChunkPerm::select(ctx, c, t, e));
    }
    leaf(ctx, &perm.res, &built, resolve, pc, wildcard_as)
}

/// Invariant 6 of the two-egraph block model (`design/block-vmir/82-*.md`):
/// statement-level heap instructions operate at the **block-PC level only** — their
/// effective pc is exactly the block cube, never a cube plus a suffix — because they
/// cannot appear as sub-expressions. Expression-embedded obligations (a function
/// precondition, a division check) are the only things allowed an extra suffix.
///
/// A violation means a heap effect landing under a condition the block model does
/// not know about.
///
/// Since `Inst.pc` became a **delta** over the phase's ambient cube, the "is the
/// cube" half of this is by construction: the body phase elides the ambient at
/// emission ([`Sink::with_ambient_cube`](crate::translate::sink)), so there is no
/// representation in which a statement inst could restate or contradict it. What is
/// left to check is the *suffix* half, and that is a plain emptiness test on the
/// delta — no e-graph, no `cube_eq`.
///
/// Still gated on `HELIUM_ASSERT_BLOCK_PC` rather than promoted to an
/// always-on `debug_assert`, because the suffix half has a **known, deliberate
/// counterexample**: `unfolding p in e` is a Viper *expression* that lowers to
/// statement-level instructions, so under a ternary it legitimately carries a
/// suffix (`tests/cases/passing/predicates/unfolding_expr_scoped_read.vpr`, and
/// `tests/cases/failing/functions/predicate_graft_token_guard.vpr`). Plan 82
/// proposed rejecting that construct; measurement says the lowering re-folds and
/// fabricates no permission, so it is the invariant that is too strong. Until
/// `unfolding` becomes a scoped node, this stays an opt-in corpus check.
fn assert_statement_pc_is_block_cube(ctx: &mut VerifyContext<'_>, inst: &Inst) {
    if !ctx.in_block() || std::env::var_os("HELIUM_ASSERT_BLOCK_PC").is_none() {
        return;
    }
    let statement_level = matches!(
        inst.kind,
        InstKind::Heap(HeapInst::Inhale { .. } | HeapInst::Exhale { .. } | HeapInst::Assign(..))
    );
    if !statement_level {
        return;
    }
    assert!(
        inst.pc.conds.is_empty(),
        "invariant 6: statement-level inst carries a pc suffix beyond the block cube \
         ({} extra literals) — kind {:?}",
        inst.pc.conds.len(),
        std::mem::discriminant(&inst.kind),
    );
}

/// Evaluate a heap inst. `Sub` may fail with `InsufficientPermission`.
fn eval_heap_inst(
    ctx: &mut VerifyContext<'_>,
    state: &EvalState,
    inst: &HeapInst,
    pc: &PathConds,
) -> Result<Heap, VerifyError> {
    match inst {
        // Heap SUM: both heaps are held at once, so permissions at a shared
        // location add and values there must agree. Contrast `Merge`, which
        // selects between mutually exclusive predecessor states.
        HeapInst::Union { a, b } => {
            let region = state.region(ctx);
            let ha = get_heap(ctx, state, a, &region)?;
            let hb = get_heap(ctx, state, b, &region)?;
            // The block cube is load-bearing here, not decorative: a loop exit's
            // union runs under `<!guard>`, and both the positivity decision and the
            // guarded value equality have to be relative to it.
            let pc_lits: Vec<(Id, Polarity)> = pc
                .conds
                .iter()
                .map(|(v, p)| (state.get_val(ctx, v), *p))
                .collect();
            Ok(ha.union(ctx, &hb, &pc_lits))
        }
        // The heap at a `label`: unchanged, but defined in the label's block,
        // so its region is that block's cube (see `HeapInst::Label`).
        HeapInst::Label { base } => {
            let region = state.region(ctx);
            get_heap(ctx, state, base, &region)
        }
        // Block-IR heap join: structural per-chunk SELECT of the two predecessor
        // exit heaps. Emitted at every CFG join by the block lowering.
        HeapInst::Merge {
            cond,
            then_h,
            els_h,
        } => {
            // An unreachable predecessor arm (its cube refuted, e.g. the enum
            // `bb_unreach` after `inhale false`) is dropped outright — selecting
            // a `0`-leaf against it would need an exhaustiveness case split.
            match state.join_arms_dead.unwrap_or((false, false)) {
                (false, true) => {
                    let region = state.region(ctx);
                    return get_heap(ctx, state, then_h, &region);
                }
                (true, false) => {
                    let region = state.region(ctx);
                    return get_heap(ctx, state, els_h, &region);
                }
                _ => {}
            }
            let cond_id = state.get_val(ctx, cond);
            // Unrehomed: the merge rehomes each arm itself, appending the arm
            // literal to every chunk that arm holds.
            let h_then = get_heap_unrehomed(state, then_h);
            let h_els = get_heap_unrehomed(state, els_h);
            let region = state.region(ctx);
            Ok(Heap::merge(ctx, cond_id, &h_then, &h_els, &region))
        }
        // `base + acc(loc, perm)` / `base - acc(loc, perm)`.
        HeapInst::Add {
            base, loc, perm, ..
        }
        | HeapInst::Sub {
            base, loc, perm, ..
        } => {
            // `Add` carries a `Bind`; `Sub` is read-shaped and carries none.
            let bind = match inst {
                HeapInst::Add { bind, .. } => Some(bind),
                _ => None,
            };
            let region = state.region(ctx);
            let base_h = get_heap(ctx, state, base, &region)?;
            let l = state
                .loc(ctx, loc)
                .expect("acc location must be Addr-typed");
            let mut access = Access::Single {
                loc: l.clone(),
                perm: eval_perm_structural(ctx, state, perm),
                held: None,
            };
            let pc_lits = pc_lits_raw(ctx, state, pc);
            let Some(bind) = bind else {
                if ctx.recipe.is_some() {
                    return Err(VerifyError::Unimplemented(
                        "purify: unsupported heap inst in a resource body",
                    ));
                }
                return Ok(base_h.consume(ctx, access, ConsumeMode::Take, &pc_lits)?.0);
            };
            // The bind selects the value source.
            let mut value = match bind {
                // A resource body's footprint slot: a placeholder value, named
                // by the seed recorded below.
                Bind::SelfSlot => {
                    debug_assert!(
                        ctx.recipe.is_some(),
                        "`with self` outside a resource-body (certificate) walk"
                    );
                    Value::plain(ctx.fresh_symbolic_value(l.kind.value.clone()))
                }
                // A method-body produce: an unconstrained value, and no
                // certificate is under construction to record it in.
                Bind::Fresh => {
                    debug_assert!(
                        ctx.recipe.is_none(),
                        "`with fresh` inside a resource body — a body that \
                         mints an observable value is not deterministic"
                    );
                    Value::plain(ctx.fresh_symbolic_value(l.kind.value.clone()))
                }
                // The produce half of a desugared `fold`: the chunk holds the
                // snapshot the paired `exhale` handed back, rather than a fresh
                // value. That shared term IS the equation `snap(P(x)) =
                // cons(body)`.
                Bind::Bound(v) => Value {
                    id: state.get_val(ctx, v),
                    recipe: state.recipe_of(v),
                },
            };
            // A resource body's `acc` records a footprint slot in the
            // certificate under construction: its value is the seed placeholder
            // `SlotValue(i)` (supplied at graft time), its address/permission
            // recipes are sliced at the end of the walk. The seed doubles as the
            // chunk's recipe provenance, so a later `Deref` purifies to the slot
            // value.
            if ctx.recipe.is_some() {
                let addr_r = state.require_recipe(loc, OPERAND_RECIPE)?;
                let perm_r = perm_recipe(state, perm)?;
                let rb = ctx.recipe.as_mut().unwrap();
                // The chunk keeps the recipe of its amount's positivity, so a
                // second `acc` at its location can name the summed value.
                if let Access::Single { held, .. } = &mut access {
                    *held = Some(Box::new(HeldRecipe {
                        addr: addr_r.clone(),
                        positive: rb.emit_positive(&perm_r),
                    }));
                }
                value.recipe = Some(rb.push_slot(
                    l.kind.clone(),
                    l.kind.value.clone(),
                    SlotShape::Single {
                        addr: addr_r,
                        perm: perm_r,
                    },
                ));
            }
            let out = base_h.produce(ctx, access, value, &pc_lits)?;
            Ok(out.settled(ctx, [&l.kind]))
        }
        HeapInst::AddForall { base, q, bind } => {
            let map_ty = Type::ValueMap(Box::new(q.loc_ty.clone()));
            let spec = quant_spec_of(ctx, state, q, pc)?;
            let value = match bind {
                Bind::Fresh => {
                    debug_assert!(ctx.recipe.is_none(), "`with fresh` inside a resource body");
                    Value::plain(ctx.fresh_symbolic_value(map_ty))
                }
                Bind::Bound(v) => Value {
                    id: state.get_val(ctx, v),
                    recipe: state.recipe_of(v),
                },
                // A resource body's footprint slot: record the chunk set in the
                // certificate under construction. Its value map is the seed
                // `SlotValue(i)`, supplied at graft time; the captured values
                // are kept as recipes so a call site can re-evaluate the body.
                Bind::SelfSlot => {
                    let caps = q
                        .free_temps()
                        .into_iter()
                        .map(|k| Ok((k, state.require_recipe(&Val::Temp(k), OPERAND_RECIPE)?)))
                        .collect::<Result<Vec<_>, VerifyError>>()?;
                    let guards = state.recipe_pc(pc)?;
                    let stands = spec.caps.reads.cap_recipes().into_iter();
                    let stands =
                        stands
                            .collect::<Option<Vec<Val>>>()
                            .ok_or(VerifyError::Unimplemented(
                                "purify: quantified permission reads a value without a recipe",
                            ))?;
                    let locs = (ctx.amounts == vmir::Amounts::PerShare)
                        .then(|| {
                            let captured = caps.iter().map(|(_, v)| v).chain(&stands);
                            Locations::new(ctx, q, &spec.caps, captured, &state.val_types)
                        })
                        .transpose()?;
                    let reads = (spec.caps.reads.clone().into(), stands);
                    let rb = ctx
                        .recipe
                        .as_mut()
                        .expect("`with self` outside a resource-body (certificate) walk");
                    let seed = rb.push_slot(
                        spec.kind(),
                        map_ty.clone(),
                        SlotShape::Quant {
                            q: spec.q.clone(),
                            caps,
                            reads,
                            guards,
                            locs,
                        },
                    );
                    Value {
                        id: ctx.fresh_symbolic_value(map_ty),
                        recipe: Some(seed),
                    }
                }
            };
            let pc_lits = pc_lits_raw(ctx, state, pc);
            let region = state.region(ctx);
            let (kind, base_h) = (spec.kind(), get_heap(ctx, state, base, &region)?);
            let out = base_h.produce(ctx, Access::Set(spec), value, &pc_lits)?;
            Ok(out.settled(ctx, [&kind]))
        }
        // Exhale a chunk set: one held set must cover it.
        HeapInst::SubForall { base, q } => {
            if ctx.recipe.is_some() {
                return Err(VerifyError::Unimplemented(
                    "quantified permission in a resource footprint",
                ));
            }
            let spec = quant_spec_of(ctx, state, q, pc)?;
            let pc_lits = pc_lits_raw(ctx, state, pc);
            let region = state.region(ctx);
            let base_h = get_heap(ctx, state, base, &region)?;
            Ok(base_h
                .consume(ctx, Access::Set(spec), ConsumeMode::Take, &pc_lits)?
                .0)
        }
        // Resource inhale/exhale need the program + certificates; method-only.
        HeapInst::Inhale { .. } | HeapInst::Exhale { .. } => Err(VerifyError::Unimplemented(
            "resource inhale/exhale outside method body",
        )),
        // Field assignment `loc := val`: write permission at `loc`, then every
        // holder of `loc` takes the new value (permissions unchanged).
        HeapInst::Assign(heap, Assign { loc, val }) => {
            let l = state
                .loc(ctx, loc)
                .expect("assign location must be Addr-typed");
            let new_val = state.get_val(ctx, val);
            let pc_lits = pc_lits_raw(ctx, state, pc);
            let region = state.region(ctx);
            get_heap(ctx, state, heap, &region)?.write(ctx, &l, new_val, &pc_lits)
        }
    }
}

/// Evaluate one instruction of a resource body (well-formedness pass). Resource
/// bodies emit `Pure`/`Heap`; `unfold` is the one heap op handled specially
/// (shared with method bodies), the rest go through `eval_heap_inst`. An `Assert` is an
/// obligation of the body itself, such as the precondition of a call, and is proven here. An
/// `Assume` is a condition of the resource and only recorded. `Refute` does not occur.
fn eval_resource_body_inst(
    ctx: &mut VerifyContext<'_>,
    state: &mut EvalState,
    inst: &Inst,
    certs: &HashMap<MemberId, ResourceDefinition>,
) -> Result<(), VerifyError> {
    match &inst.kind {
        InstKind::Pure(ty, pi) => {
            let pc_lits = collect_pc_lits(ctx, state, inst);
            let (id, recipe) = eval_pure_inst(ctx, state, ty, pi, &pc_lits)?;
            state.push_val(id, ty.clone(), recipe);
        }
        // The consume half of a desugared `unfold`: yields what it removed.
        InstKind::Heap(HeapInst::Sub {
            yields_value: true, ..
        }) => {
            eval_sub_yield(ctx, state, inst)?;
        }
        // The two resource operations of a contract or a definition. A
        // heap-dependent function call checks the callee's precondition, and takes
        // nothing. A *bound* inhale opens a snapshot: the pre-state at the entry of a
        // two-state body, or what an `unfolding` took from the heap.
        InstKind::Heap(
            HeapInst::Exhale {
                outputs: vmir::ExhaleOutputs::Snapshot,
                ..
            }
            | HeapInst::Inhale {
                bind: Bind::Bound(_),
                ..
            },
        ) => {
            eval_resource_op(ctx, state, inst, certs)?;
        }
        InstKind::Heap(hi) => {
            let heap = eval_heap_inst(ctx, state, hi, &inst.pc)?;
            state.push_heap(heap);
        }
        InstKind::Perm(pi) => {
            let p = eval_perm_inst(ctx, state, pi);
            state.push_perm(p, pi.clone());
        }
        InstKind::Assert(val) => {
            let id = state.get_val(ctx, val);
            let pc_lits: Vec<(Id, Polarity)> = inst
                .pc
                .conds
                .iter()
                .map(|(v, p)| (state.get_val(ctx, v), *p))
                .collect();
            if !ctx.prove_under_pc(
                id,
                &pc_lits,
                Effort::Obligation,
                crate::verify::origin::Obligation::Assert,
            ) {
                if std::env::var_os("HELIUM_TRACE_ASSERT").is_some() {
                    eprintln!(
                        "[assert-fail] Assert inst, pc={} lits:\n{}",
                        pc_lits.len(),
                        crate::verify::viz::dump_term(ctx, id, 40),
                    );
                }
                return Err(VerifyError::AssertionFailed);
            }
        }
        // A condition of the resource, where it stands. Whoever exhales the resource has to
        // prove it before anything behind it is taken. It is only recorded: what stands
        // behind it has it as a path condition. Were it a fact of this graph, a certificate
        // could say something that rests on it (`restrict::within`) without that condition.
        InstKind::Assume(val) => {
            let v =
                state.require_recipe(val, "purify: a condition of a resource without a recipe")?;
            let conds = state.recipe_pc(&inst.pc)?;
            let rb = ctx.recipe.as_mut().expect("resource walk builds a recipe");
            rb.emit_condition(v, &conds);
        }
        InstKind::Refute(_) => {
            return Err(VerifyError::Unimplemented(
                "effectful inst in resource body",
            ));
        }
    }
    Ok(())
}

fn eval_method_inst(
    ctx: &mut VerifyContext<'_>,
    state: &mut EvalState,
    inst: &Inst,
    certs: &HashMap<MemberId, ResourceDefinition>,
) -> Result<(), VerifyError> {
    match &inst.kind {
        InstKind::Pure(ty, pi) => {
            let pc_lits = collect_pc_lits(ctx, state, inst);
            let (id, recipe) = eval_pure_inst(ctx, state, ty, pi, &pc_lits)?;
            state.push_val(id, ty.clone(), recipe);
        }
        // The consume half of a desugared `unfold`: yields what it removed.
        InstKind::Heap(HeapInst::Sub {
            yields_value: true, ..
        }) => {
            eval_sub_yield(ctx, state, inst)?;
        }
        InstKind::Heap(HeapInst::Inhale { .. } | HeapInst::Exhale { .. }) => {
            eval_resource_op(ctx, state, inst, certs)?;
        }
        InstKind::Heap(hi) => {
            let heap = eval_heap_inst(ctx, state, hi, &inst.pc)?;
            state.push_heap(heap);
        }
        InstKind::Perm(pi) => {
            let p = eval_perm_inst(ctx, state, pi);
            state.push_perm(p, pi.clone());
        }
        InstKind::Assume(val) => {
            let id = state.get_val(ctx, val);
            // Guard by the path condition: an `assume` inside a branch holds only
            // on that branch (rev to match `implication`'s innermost-first fold).
            let pc_lits = collect_pc_lits(ctx, state, inst);
            ctx.assume_guarded(id, pc_lits.iter().rev().copied());
        }
        InstKind::Assert(val) => {
            // TODO(heap-consolidation): `inst.heap` carries the heap this obligation
            // is checked in — once wired, consolidate it (materialise aliasing/
            // perm-sum facts into the e-graph) before `prove_under_pc`. Unused today.
            let id = state.get_val(ctx, val);
            let pc_lits: Vec<(Id, Polarity)> = inst
                .pc
                .conds
                .iter()
                .map(|(v, p)| (state.get_val(ctx, v), *p))
                .collect();
            // For an opaque heap-free `#requires` token this proves the callee-cert
            // formula and releases the token (mirrors `eval_snap`); otherwise a
            // plain `prove_under_pc`.
            if !ctx.prove_under_pc(
                id,
                &pc_lits,
                Effort::Obligation,
                crate::verify::origin::Obligation::Assert,
            ) {
                if std::env::var_os("HELIUM_TRACE_ASSERT").is_some() {
                    eprintln!(
                        "[assert-fail] Assert inst, pc={} lits:\n{}",
                        pc_lits.len(),
                        crate::verify::viz::dump_term(ctx, id, 40),
                    );
                }
                return Err(VerifyError::AssertionFailed);
            }
            // An assert in a body **publishes nothing**. `ensures` is a
            // function's single export mechanism (`post_fact`, built from the
            // declaration link), and this assert — the exit `f#ensures(..)`, or a
            // heap-free callee's `g#requires(gargs)` — is a pure obligation:
            // discharged here and dropped. Silicon likewise hands a caller the
            // nested `g%precondition` *stamp* (our propagated `TokenStep`), never
            // the precondition formula.
        }
        InstKind::Refute(val) => {
            // `refute A` succeeds iff `A` is NOT provable in this state.
            let id = state.get_val(ctx, val);
            let pc_lits: Vec<(Id, Polarity)> = inst
                .pc
                .conds
                .iter()
                .map(|(v, p)| (state.get_val(ctx, v), *p))
                .collect();
            if ctx.prove_under_pc(
                id,
                &pc_lits,
                Effort::Obligation,
                crate::verify::origin::Obligation::Refute,
            ) {
                return Err(VerifyError::RefuteFailed);
            }
        }
    }
    Ok(())
}

/// Where a footprint slot's value comes from (see [`walk_footprint`]).
enum ValueSource {
    /// Read the chunk value at the slot's address from this heap (fresh if
    /// absent). Used by `fold`/`snap`/`exhale`, which read a heap they hold.
    /// A certificate walk propagates the hit chunk's recipe provenance.
    ReadHeap(Heap),
    /// Recover it from the snapshot `s` as `unwrap(proj_i(s))`. Used by a bound
    /// `inhale`, which opens a snapshot.
    /// The second field is `s`'s recipe term (certificate walks only) — each
    /// slot's recipe mirrors the projection: `unwrap(proj_i(s_recipe))`.
    ProjectSnap(Id, Option<Val>),
    /// A fresh unconstrained value per slot. Used by `inhale`, which produces a
    /// resource's footprint with unknown location values.
    Fresh,
    /// What stands for each slot of a quantifier body's call: a single slot's
    /// value is `lookup(map, addr)` or the captured value, a quantified slot's
    /// is the captured map itself (see [`frame_snapshot`]).
    Stands(std::rc::Rc<[crate::verify::quant::ResolvedSlot]>),
}

/// The direction of a footprint walk: consume a held footprint and **assert** the
/// resource's conditions (`fold`/`snap`), or produce one and **assume** them
/// (`inhale`). `Build` only builds the snapshot a frame-only exhale
/// yields, with no heap effect and no check (see [`frame_snapshot`]).
enum Direction {
    Consume,
    Produce,
    Build,
}

/// The result of a footprint walk: the accumulator heap after all slot effects,
/// the snapshot members `present ? Some(v) : None` per slot, and — during a
/// certificate walk — each slot value's recipe term. Members are filled for
/// **both** directions: the `members.push` in the slot loop is unconditional, so
/// a `Produce` walk conses a snapshot exactly as a `Consume` walk does.
struct FootprintResult {
    heap: Heap,
    members: Vec<Id>,
    /// Recipe provenance of each slot value, in slot order (certificate walks
    /// only; all `None` otherwise).
    slot_recipes: Vec<Option<Val>>,
    /// The recipe of what each slot's member has where the slot is present
    /// ([`SlotOut::named`]), in slot order.
    slot_named: Vec<Option<Val>>,
    /// How a frame-only walk framed each slot, in slot order; `None` for a
    /// quantified slot of any other walk.
    slot_frames: Vec<Option<SlotFrame>>,
    /// What each slot's snapshot member was built from, in slot order
    /// (frame-only walks; [`SnapSlot::Untracked`] otherwise).
    slot_snaps: Vec<SnapSlot>,
}

/// How a frame-only exhale framed one footprint slot: the location of a single
/// slot, or the kind of a quantified one and which holders cover it.
pub(crate) enum SlotFrame {
    Single(Loc),
    Set {
        kind: LocationKind,
        cover: crate::verify::heap::SetCover,
    },
}

/// The single per-slot footprint loop behind `inhale`, `exhale` and a function
/// call's precondition check. For each footprint slot of `resource(args)`: graft
/// the slot's `(addr, perm)`, obtain the slot value from `source`, apply the
/// slot's heap effect to the `base` accumulator (subtract for `Consume`, union
/// for `Produce`; permission scaled by `scale` when `Some`), and thread the
/// actual value through `subst` so a value-dependent inner address (e.g.
/// `P(this.next)`) resolves. The conditions of the resource are proven where they
/// stand (`Consume`, see [`SlotWalk::between_slots`]) or assumed at the end (`Produce`).
///
/// The caller owns everything *around* the slots: the predicate-chunk add/remove
/// (bracketing differs — `fold` adds after, `unfold` removes before) and what to
/// do with `heap` (`snap` discards it — functions frame, they don't consume).
#[allow(clippy::too_many_arguments)]
fn walk_footprint(
    ctx: &mut VerifyContext<'_>,
    certs: &HashMap<MemberId, ResourceDefinition>,
    resource: MemberId,
    args: &[Id],
    // See `SlotWalk::call_r`.
    call_r: Option<&CallRecipe>,
    base: Heap,
    source: ValueSource,
    direction: Direction,
    scale: Option<Scale>,
    pc_lits: &[(Id, Polarity)],
    // The guard under which the conditions are discharged (asserted for
    // `Consume`, assumed for `Produce`). Usually `pc_lits`; an `inhale` passes
    // `[0 < scale]` since it carries no path condition.
    bool_guard: &[(Id, Polarity)],
    // A **frame-only** exhale (a heap-dependent function call's implicit
    // precondition check): a bare-wildcard footprint slot skips building the
    // wildcard perm and subtracting — sufficiency becomes a "holds a positive
    // share" prove, presence is unconditional. Keeps the wildcard `ite` residue
    // out of the persistent e-graph. `false` for
    // the consuming/producing walks.
    //
    // This was `is_snap` while `PureInst::Snap` existed. Stage 3b turned that
    // into a frame-only exhale and the flag became a second name for the same
    // bit — its one `true` caller passes `frame_only` — so it is now that bit.
    frame_only: bool,
) -> Result<FootprintResult, VerifyError> {
    let def = certs.get(&resource).ok_or(VerifyError::DependencyFailed)?;

    let mut heap = base;
    let mut values: Vec<Id> = Vec::with_capacity(def.footprint.len());
    let mut built: Vec<Id> = Vec::new();
    let mut assumed: Vec<Id> = Vec::new();
    let mut recipes: Vec<Option<Val>> = Vec::with_capacity(def.footprint.len());
    let mut slot_named: Vec<Option<Val>> = Vec::with_capacity(def.footprint.len());
    // What the locations of later slots name of each slot.
    let mut named: Vec<Value> = Vec::with_capacity(def.footprint.len());
    let mut frames: Vec<Option<SlotFrame>> = Vec::with_capacity(def.footprint.len());
    let mut snaps: Vec<SnapSlot> = Vec::with_capacity(def.footprint.len());
    let mut members = Vec::with_capacity(def.footprint.len());
    let walk = SlotWalk {
        resource,
        args,
        call_r,
        source: &source,
        direction: &direction,
        scale,
        pc_lits,
        bool_guard,
        frame_only,
    };
    for (i, slot) in def.footprint.iter().enumerate() {
        walk.between_slots(ctx, &slot.front, &values, &mut built, &mut assumed)?;
        let SlotOut {
            value,
            recipe,
            named: in_member,
            present,
            member,
            frame,
            snap,
        } = match &slot.shape {
            SlotShape::Single { addr, perm } => walk_single_slot(
                ctx, &walk, i, &slot.kind, &slot.elem, addr, perm, &values, &recipes, &mut heap,
            )?,
            SlotShape::Quant { .. } => {
                // The amount the set holds (produce: `unfold acc(P(..), s)`,
                // an `unfolding` at `wildcard`) or demands (consume:
                // `fold acc(P(..), s)`) per binding is scaled by `qp_scale`:
                // `None` where the walk's scale is provably `1`. A wildcard
                // body's `W(l)` is scaled like a fixed amount: `s · W(l)` is
                // again an unknown positive amount. A consume at a `wildcard`
                // scale demands a positive share (`Heap::consume`).
                let qp_scale = walk.scale.filter(|s| {
                    if s.is_wildcard() {
                        return true;
                    }
                    let pm = s.amount();
                    match ctx.egraph.known(pm).as_ref() {
                        Some(Literal::Real(r)) => !num::One::is_one(r),
                        Some(Literal::Int(i)) => !num::One::is_one(i),
                        Some(lit @ (Literal::Null | Literal::Bool(_))) => {
                            unreachable!("a permission scale must be a number, got {lit:?}")
                        }
                        None => {
                            let is_one = expr!(ctx, { pm } == (1 / 1));
                            !ctx.prove_under_pc(
                                is_one,
                                walk.pc_lits,
                                Effort::Obligation,
                                crate::verify::origin::Obligation::QpScale,
                            )
                        }
                    }
                });
                walk_qp_slot(
                    ctx, &walk, i, slot, qp_scale, &values, &recipes, &named, &mut heap,
                )?
            }
        };
        members.push(member);
        values.push(value);
        recipes.push(recipe);
        slot_named.push(in_member.recipe.clone());
        named.push(match def.is_named_later(i) {
            true => {
                let args = call_r.map(|call| &call.args[..]);
                snapshot_value(
                    ctx, &source, slot, in_member, present, member, args, &recipes,
                )
            }
            false => in_member,
        });
        frames.push(frame);
        snaps.push(snap);
    }
    walk.between_slots(ctx, &def.rest, &values, &mut built, &mut assumed)?;
    // A produce assumes all conditions as one, since each fact repeats the path condition. They
    // hold only where this walk is reached.
    if let Some(all) = assumed
        .into_iter()
        .rev()
        .reduce(|rest, v| expr!(ctx, if {v} then {rest} else false))
    {
        ctx.assume_guarded(all, bool_guard.iter().rev().copied());
    }
    // Two slots that may hold one location need no fact here: the heap ties
    // their values itself, at a read that meets both or at an exhale that
    // takes from one (`Heap::consume`), as it does for any two holders.
    Ok(FootprintResult {
        heap,
        members,
        slot_recipes: recipes,
        slot_named,
        slot_frames: frames,
        slot_snaps: snaps,
    })
}

/// The call-site inputs shared by every slot of one [`walk_footprint`] (see
/// its parameters).
struct SlotWalk<'a> {
    resource: MemberId,
    args: &'a [Id],
    /// The call in recipe space: in a certificate walk where every argument has a
    /// recipe, else `None`.
    call_r: Option<&'a CallRecipe>,
    source: &'a ValueSource,
    direction: &'a Direction,
    scale: Option<Scale>,
    pc_lits: &'a [(Id, Polarity)],
    /// `pc_lits`, and for a produce that its amount is positive.
    bool_guard: &'a [(Id, Polarity)],
    frame_only: bool,
}

impl SlotWalk<'_> {
    /// State what stands between two slots, or behind the last one: the calls, each behind the
    /// conditions in front of it, and the conditions. A produce adds these to `assumed`. A
    /// consume proves them, before the next slot is taken. Where a condition fails, the amount
    /// of that slot can be anything. What a take says of the heap (there is room for what stays,
    /// two holders have one value) would then be wrong, and prove `b` in
    /// `b && acc(x.f, b ? p : -q)`.
    fn between_slots(
        &self,
        ctx: &mut VerifyContext<'_>,
        front: &BodyRecipe,
        values: &[Id],
        built: &mut Vec<Id>,
        assumed: &mut Vec<Id>,
    ) -> Result<(), VerifyError> {
        if front.token_steps.is_empty() && front.res == vmir::TRUE {
            return Ok(());
        }
        let resolve = |r: &SeedRef| r.resolve(self.args, values, built);
        let (steps, holds) = front.build_steps(ctx, resolve, self.pc_lits);
        built.extend(steps);
        match self.direction {
            _ if front.res == vmir::TRUE => {}
            Direction::Consume => {
                let what = crate::verify::origin::Obligation::ResourceBool;
                if !ctx.prove_under_pc(holds, self.bool_guard, Effort::Obligation, what) {
                    if std::env::var_os("HELIUM_TRACE_ASSERT").is_some() {
                        eprintln!(
                            "[assert-fail] resource-bool consume, pc={} lits:\n{}",
                            self.bool_guard.len(),
                            crate::verify::viz::dump_term(ctx, holds, 40),
                        );
                    }
                    return Err(VerifyError::AssertionFailed);
                }
            }
            Direction::Produce => assumed.push(holds),
            Direction::Build => {}
        }
        Ok(())
    }
}

/// What one walked footprint slot contributes: its value (seen by later slots
/// and conditions), that value's recipe (certificate walks only), and its
/// snapshot member `present ? Some(value) : None`.
struct SlotOut {
    value: Id,
    recipe: Option<Val>,
    /// The value as the snapshot has it: a quantified slot's map on the slot's
    /// locations only (`heap::restrict`).
    named: Value,
    /// Where the member has it.
    present: Id,
    member: Id,
    /// How a frame-only walk framed the slot; always the location of a single
    /// slot (see [`FootprintResult::slot_frames`]).
    frame: Option<SlotFrame>,
    /// What the member was built from (see [`FootprintResult::slot_snaps`]).
    snap: SnapSlot,
}

/// The value of `slot` as the locations of later slots name it: a function of the snapshot,
/// so that two calls with one snapshot have one name. Where the slot is `present`, that is
/// `in_member`. Elsewhere the member is `None`, and what the heap has there is not part of the
/// call: no later set depends on it, but its name must not either.
#[allow(clippy::too_many_arguments)]
fn snapshot_value(
    ctx: &mut VerifyContext<'_>,
    source: &ValueSource,
    slot: &crate::verify::cert::SlotRecipe,
    in_member: Value,
    present: Id,
    member: Id,
    args: Option<&[Val]>,
    recipes: &[Option<Val>],
) -> Value {
    // A snapshot that is opened: the value was read from it.
    if let ValueSource::ProjectSnap(..) = source {
        return in_member;
    }
    let id = match ctx.egraph.known(present) {
        Some(Literal::Bool(true)) => in_member.id,
        _ => ctx.option_unwrap(slot.elem.clone(), member),
    };
    let recipe = match slot.shape.is_always_present() {
        true => in_member.recipe,
        false => in_member.recipe.and_then(|value| {
            let values = recipes.iter().cloned().collect::<Option<Vec<Val>>>()?;
            let rb = ctx.recipe.as_mut()?;
            let mut steps = Vec::new();
            let first = rb.next_index();
            let value = crate::verify::quant::snapshot_value(
                ctx.alloc, &mut steps, first, slot, args?, &values, value,
            )
            .ok()?;
            Some(rb.emit_steps(&steps, &value))
        }),
    };
    Value { id, recipe }
}

/// Walk footprint slot `i`, a single `acc(addr, perm)`: rebuild its address and
/// permission from their recipes, take its value from `w.source`, and apply its
/// effect to `heap` (subtract for `Consume`, union for `Produce`, or only prove
/// a positive share for a wildcard slot at a frame-only exhale).
#[allow(clippy::too_many_arguments)]
fn walk_single_slot(
    ctx: &mut VerifyContext<'_>,
    w: &SlotWalk<'_>,
    i: usize,
    kind: &LocationKind,
    elem: &Type,
    addr_r: &BodyRecipe,
    perm_r: &PermRecipe,
    values: &[Id],
    recipes: &[Option<Val>],
    heap: &mut Heap,
) -> Result<SlotOut, VerifyError> {
    // Rebuild the slot's address and permission from their recipes, resolving
    // params to `args` and any earlier-slot value refs to `values` (so a
    // value-dependent inner address like `list(this.next)` resolves).
    // Heap framing is a *syntactic* e-class match (`heap_subtract`,
    // `ValueSource::ReadHeap`), so a slot address has to be in normal form
    // before we look it up: an address reaching through a snapshot
    // (`Pt(f(r, cons(Some(unwrap(proj_0(s))))))`) only becomes e-class-equal to
    // the held chunk's address once `proj∘cons` / `unwrap∘Some` have fired.
    //
    // Reduce only when the rebuild actually introduced something to reduce: the
    // recipe is add-only, so if `build` added no e-node then every term it named
    // was already present, hence already normalized. Reducing unconditionally
    // per slot re-runs the ADT rule set over the whole graph and costs ~3.5x.
    // A wildcard slot at a frame-only exhale (bare or gated): build its
    // **presence** indicator rather than the wildcard perm — the same shape with
    // the wildcard leaf built as full permission `1`, so `ite(guard, 1, 0)`
    // whose `0 < …` folds to the gating guard (see [`frame_wildcard_slot`]).
    let resolve = |r: &SeedRef| r.resolve(w.args, values, &[]);
    let wc_slot = w.frame_only && perm_r.has_wildcard();
    let before = ctx.egraph.len();
    let addr = addr_r.build(ctx, resolve, w.pc_lits);
    let wildcard_as = if wc_slot {
        WildcardAs::One
    } else {
        WildcardAs::Fresh
    };
    let perm = build_perm(ctx, perm_r, &resolve, w.pc_lits, wildcard_as);
    if ctx.egraph.len() != before {
        ctx.reduce();
    }
    let addr = ctx.egraph.find(addr);
    // Values are read from the *original* heap (aliased slots agree); the hit
    // chunk's recipe provenance rides along. With a chunk set of this kind the
    // location is read through all its holders, as a `Deref` is, and the read
    // names a set's value by the slot address's recipe.
    let read_r = ReadRecipe {
        addr: slot_term_recipe(ctx, w, addr_r, recipes),
    };
    let loc = Loc {
        kind: kind.clone(),
        addr,
    };
    let slot_loc = loc.clone();
    // Where the slot is there. At a frame check of a wildcard that is the gating guard.
    let present = perm.is_held(ctx);
    // The slot's value matters only where it is present: the member is
    // `present ? Some(v) : None`, and a later slot whose address goes through the
    // value is not present elsewhere. So it is read under the pc extended by
    // presence: a conditional slot (`x != null ==> acc(P(x))`) reached where the
    // pc leaves `x != null` open is then still read from the chunk that holds it
    // wherever it is present.
    let mut read_pc = w.pc_lits.to_vec();
    if ctx.egraph.truth(present) != Some(true) {
        read_pc.push((present, Polarity::Positive));
    }
    let (value, recipe) = match w.source {
        ValueSource::Stands(slots) => (stand_value(ctx, &slots[i], addr), None),
        _ => slot_value(ctx, w, i, elem, |ctx, h| {
            // The bodies of its chunk sets evaluated once already, at their inhales.
            let read = h
                .read(ctx, &loc, &read_pc, Some(&read_r))
                .unwrap_or_else(|e| panic!("quantified chunk body failed to re-evaluate: {e:?}"));
            match read {
                Some(v) => (v.id, v.recipe),
                None => (ctx.fresh_symbolic_value(elem.clone()), None),
            }
        }),
    };
    if wc_slot {
        // A frame check: no heap effect.
        if !matches!(w.direction, Direction::Build) {
            let access = Access::Single {
                loc,
                perm,
                held: None,
            };
            heap.consume(ctx, access, ConsumeMode::Frame, w.pc_lits)?;
        }
    } else {
        // A function's precondition is read-only: every amount is a wildcard.
        assert!(
            !matches!(w.direction, Direction::Build),
            "a snapshot is built only for a function precondition, whose slots are wildcards"
        );
        let value = Value {
            id: value,
            recipe: recipe.clone(),
        };
        let held = slot_held_recipe(ctx, w, perm_r, recipes);
        let held = read_r.addr.zip(held);
        let held = held.map(|(addr, positive)| Box::new(HeldRecipe { addr, positive }));
        apply_slot_perm(ctx, w, loc, perm, present, held, value, heap)?;
    }
    let member = ctx.option_member(elem.clone(), present, value);
    let named = Value {
        id: value,
        recipe: recipe.clone(),
    };
    Ok(SlotOut {
        value,
        recipe,
        named,
        present,
        member,
        frame: Some(SlotFrame::Single(slot_loc)),
        snap: if w.frame_only {
            SnapSlot::Single
        } else {
            SnapSlot::Untracked
        },
    })
}

fn walk_qp_slot(
    ctx: &mut VerifyContext<'_>,
    w: &SlotWalk<'_>,
    i: usize,
    slot: &crate::verify::cert::SlotRecipe,
    // The set's `Captures::scale`.
    scale: Option<Scale>,
    values: &[Id],
    recipes: &[Option<Val>],
    named: &[Value],
    heap: &mut Heap,
) -> Result<SlotOut, VerifyError> {
    let elem = &slot.elem;
    let SlotShape::Quant {
        q,
        caps: caps_r,
        reads,
        guards,
        locs,
    } = &slot.shape
    else {
        unreachable!("a single slot is walked by `walk_single_slot`")
    };
    debug_assert!(
        matches!(elem, Type::ValueMap(..)),
        "element type of a qp must be a value map"
    );
    let resolve = |r: &SeedRef| r.resolve(w.args, values, &[]);
    let before = ctx.egraph.len();
    let caps = caps_r
        .iter()
        .map(|(k, recipe)| (*k, recipe.build(ctx, resolve, w.pc_lits)))
        .collect::<Rc<_>>();
    let mut guards = guards
        .iter()
        .map(|(guard, p)| (guard.build(ctx, resolve, w.pc_lits), *p))
        .collect::<Vec<_>>();
    // A function's snapshot has a member only where the set may hold anything, as for a
    // single slot: where all of `guards` hold (`quant::slot_presence`). A predicate's
    // always has one.
    let mut present = expr!(ctx, true);
    if w.frame_only {
        for &(guard, p) in guards.iter().rev() {
            present = match p {
                Polarity::Positive => expr!(ctx, if {guard} then {present} else false),
                Polarity::Negative => expr!(ctx, if {guard} then false else {present}),
            };
        }
    }
    if ctx.egraph.len() != before {
        ctx.reduce()
    }
    // The calls in the set say something only behind the conditions in front of it. The ones
    // that are known to hold already are dropped, so that the calls can be used now. The
    // others, such as those of a branch, stay as conditions.
    if let Direction::Consume = w.direction {
        let mut pc = w.pc_lits.to_vec();
        guards.retain(|&guard| {
            let known =
                crate::verify::heap::lit_holds_under(ctx, &pc, guard, Effort::QuantifierFree);
            pc.push(guard);
            !known
        });
    }
    let caps: Rc<[(usize, Id)]> = caps
        .iter()
        .map(|&(k, id)| (k, ctx.egraph.find(id)))
        .collect();
    let kind = LocationKind::from_addr_type(&q.loc_ty).expect("QP loc_ty must be Addr");
    // Only the snapshots of functions' preconditions and of predicates are
    // compared with others; that of a method's contract keeps the map.
    let slot_locs = locs.as_ref();
    let locs = slot_locs.map(|locs| slot_locations(ctx, w, locs, named));
    let out = |ctx: &mut VerifyContext<'_>, value: Value, named: Value, frame, snap| SlotOut {
        member: ctx.option_member(elem.clone(), present, named.id),
        value: value.id,
        recipe: value.recipe,
        named,
        present,
        frame,
        snap,
    };
    // A rebuild takes the slot's value from what stands for it: the map of the
    // holders that framed the set at the check, for every binding. Nothing is
    // checked, so neither the body's heap reads nor its guards are needed.
    if let Direction::Build = w.direction {
        let ValueSource::Stands(slots) = w.source else {
            unreachable!("a rebuild reads stand-ins only")
        };
        let crate::verify::quant::Stand::Map(map) = slots[i].stand else {
            panic!("a quantified footprint slot is stood for by a value map")
        };
        let locs = locs.expect("only a function's precondition is rebuilt");
        let map = Value::plain(map);
        let named = crate::verify::heap::restricted(ctx, &kind, &map, &locs);
        return Ok(out(ctx, map, named, None, SnapSlot::Untracked));
    }
    let cap_recipes = caps_r
        .iter()
        .map(|(_, r)| slot_term_recipe(ctx, w, r, recipes))
        .collect::<Option<Rc<[Val]>>>();
    // What stands for the body's heap reads: values of earlier slots, or, for a read in
    // `old(..)`, a value in the snapshot of the heap before, which a postcondition takes
    // as an argument. So each is read in the heap the body names.
    let stands = reads.1.iter().map(|r| Value {
        id: r.build(ctx, resolve, w.pc_lits),
        recipe: slot_term_recipe(ctx, w, r, recipes),
    });
    let stands = stands.collect();
    let mut caps = crate::verify::heap::Captures {
        temps: caps,
        temp_recipes: cap_recipes,
        reads: reads.0.with_stands(stands),
        guards: guards.into(),
        wildcard: None,
        scale,
        locs: None,
    };
    // Nobody asks it of a set that is taken away.
    let asked = w.frame_only || matches!(w.direction, Direction::Produce);
    if let (true, Some(slot), Some(locs)) = (asked, slot_locs, &locs) {
        let named = named.iter().map(|v| v.id).collect::<Vec<_>>();
        let exact = slot.is_exact(ctx, w.args, values, &named);
        caps.locs = exact.then(|| locs.clone());
    }

    match w.direction {
        Direction::Produce => {
            let (map, recipe) = slot_value(ctx, w, i, elem, |_, _| {
                unreachable!("ReadHeap only consumes")
            });
            let held = match (w.source, &locs) {
                (ValueSource::ProjectSnap(..), Some(locs)) => {
                    crate::verify::heap::unfolded(ctx, &kind, map, locs.id, w.bool_guard)
                }
                _ => map,
            };
            // Well-formedness was proven by the certificate walk; the conditions
            // assumed after the slots carry the facts it relied on.
            let spec = QuantSpec {
                q: q.clone(),
                caps,
                check: QpCheck::Established,
            };
            let named = Value { id: map, recipe };
            let value = Value {
                id: held,
                ..named.clone()
            };
            *heap = heap.produce(ctx, Access::Set(spec), value.clone(), w.pc_lits)?;
            Ok(out(ctx, value, named, None, SnapSlot::Untracked))
        }
        Direction::Consume => {
            let spec = QuantSpec {
                q: q.clone(),
                caps: caps.clone(),
                check: QpCheck::Injectivity,
            };
            let (frame, map, part_of) = if w.frame_only {
                // The heap is unchanged; which holders frame the set is kept,
                // so a call in a quantifier body can stand for its values.
                let (cover, map) = heap.frame_set(ctx, spec.clone(), w.pc_lits)?;
                // Without a condition of its own the call is made wherever the block is
                // reached, and that the holders cover the set says it all.
                let part_of = if w.pc_lits.len() > ctx.current_cube().len() {
                    heap.part_of(ctx, cover, &spec, w.pc_lits)?
                } else {
                    None
                };
                let kind = kind.clone();
                (Some(SlotFrame::Set { kind, cover }), map, part_of)
            } else {
                // Not under `guards`: the walk goes on with this heap on every path. If
                // a branch in front of the set is not taken, nothing was given away, so
                // a heap without the set would be wrong there.
                let (out, map) =
                    heap.consume(ctx, Access::Set(spec), ConsumeMode::Take, w.pc_lits)?;
                *heap = out;
                (None, map, None)
            };
            let Some(locs) = locs else {
                return Ok(out(ctx, map.clone(), map, frame, SnapSlot::Untracked));
            };
            if let Some(all) = &part_of {
                crate::verify::heap::within(ctx, &kind, &locs, all);
            }
            let mut pc = w.pc_lits.to_vec();
            if let Some(scale) = w.scale {
                // Nothing was checked of a set that is taken at `none`. The certificate
                // does not say this condition, so it has to hold there anyway.
                assert!(
                    w.call_r.is_none() || scale.is_wildcard(),
                    "a certificate takes a footprint whole or at `wildcard`"
                );
                let scale = scale.amount();
                pc.push((expr!(ctx, (0 / 1) < r { scale }), Polarity::Positive));
            }
            let pc_r = w.call_r.map(|call| &call.pc[..]);
            let named = crate::verify::heap::folded(ctx, &kind, &map, &locs, &pc, pc_r);
            let snap = SnapSlot::Set {
                q: q.clone(),
                caps,
                locs: locs.id,
                map: map.id,
                present,
            };
            Ok(out(ctx, map, named, frame, snap))
        }
        Direction::Build => unreachable!("a rebuild returned above"),
    }
}

/// The locations of a quantified slot of the walk `w`, at the slots before it as
/// the snapshot has them.
fn slot_locations(
    ctx: &mut VerifyContext<'_>,
    w: &SlotWalk<'_>,
    locs: &Locations,
    named: &[Value],
) -> Value {
    let args = w.args.iter().enumerate().map(|(k, &id)| Value {
        id,
        recipe: w.call_r.map(|call| call.args[k].clone()),
    });
    let args = args.collect::<Vec<_>>();
    locs.term(ctx, &args, named)
}

/// A footprint slot's value, by `w.source`: a fresh value for `Fresh`, and
/// `unwrap(proj_i(s))` for `ProjectSnap(s)` (mirrored into the recipe during a
/// certificate walk). `ReadHeap(h)` depends on the slot's shape, so the caller
/// supplies it as `read_heap`. Works for any `elem`, so a quantified slot (whose
/// value is its `ValueMap`) can share it.
fn slot_value(
    ctx: &mut VerifyContext<'_>,
    w: &SlotWalk<'_>,
    i: usize,
    elem: &Type,
    read_heap: impl FnOnce(&mut VerifyContext<'_>, &Heap) -> (Id, Option<Val>),
) -> (Id, Option<Val>) {
    match w.source {
        ValueSource::ReadHeap(h) => read_heap(ctx, h),
        // `proj_i(s)` recovers the optional member (collapsing to the `cons`
        // argument when `s` is concrete); `unwrap` peels to the field value.
        // A certificate walk mirrors the projection into the recipe.
        ValueSource::ProjectSnap(s, s_recipe) => {
            let proj_id = ctx.alloc.proj(w.resource, 0, i);
            let opt = ctx.add_func_app_id(proj_id, Box::new([]), Box::new([*s]));
            let value = ctx.option_unwrap(elem.clone(), opt);
            let recipe = match (ctx.recipe.is_some(), s_recipe) {
                (true, Some(sr)) => {
                    use crate::verify::rewrite::AxiomPure;
                    let unwrap_id = ctx.alloc.option_value();
                    let rb = ctx.recipe.as_mut().unwrap();
                    let opt = rb.emit(AxiomPure::App {
                        func: proj_id,
                        type_args: Vec::new(),
                        args: vec![sr.clone()],
                    });
                    Some(rb.emit(AxiomPure::App {
                        func: unwrap_id,
                        type_args: vec![elem.clone()],
                        args: vec![opt],
                    }))
                }
                _ => None,
            };
            (value, recipe)
        }
        // Inhale: an unconstrained fresh value per slot.
        ValueSource::Fresh => (ctx.fresh_symbolic_value(elem.clone()), None),
        ValueSource::Stands(_) => unreachable!("a quantified slot reads its stand-in directly"),
    }
}

/// A resource call in recipe space: its arguments and the path condition it is under.
struct CallRecipe {
    args: Vec<Val>,
    pc: Vec<(Val, Polarity)>,
}

/// The [`CallRecipe`] of a call with the arguments `args` under `pc`: in a certificate walk
/// where every argument has a recipe, else `None`.
fn call_recipe(
    ctx: &VerifyContext<'_>,
    state: &EvalState,
    args: &[Val],
    pc: &PathConds,
) -> Option<CallRecipe> {
    ctx.recipe.as_ref()?;
    let args = args
        .iter()
        .map(|v| state.recipe_of(v))
        .collect::<Option<_>>()?;
    let pc = state.recipe_pc(pc).ok()?;
    Some(CallRecipe { args, pc })
}

/// The recipe of `0 < perm` for a footprint slot produced by the walk `w`,
/// `perm_r` over the call's arguments and the earlier slots' values (whose
/// recipes are `recipes`), as `quant::presence` builds it for a snapshot
/// member. `None` outside a certificate walk and when an operand has no
/// recipe.
///
/// A walk that scales the slot by `s` holds `s · p`, which is positive exactly
/// where `p` is: a resource is opened only at a positive amount
/// ([`inst_obligations`]).
fn slot_held_recipe(
    ctx: &mut VerifyContext<'_>,
    w: &SlotWalk<'_>,
    perm_r: &PermRecipe,
    recipes: &[Option<Val>],
) -> Option<Val> {
    if !matches!(w.direction, Direction::Produce) {
        return None;
    }
    let args = &w.call_r?.args;
    let values: Vec<Val> = recipes.iter().cloned().collect::<Option<_>>()?;
    let rb = ctx.recipe.as_mut()?;
    let mut steps = Vec::new();
    let first = rb.next_index();
    // An operand the splice cannot carry leaves the slot without one: the sum
    // then names no value, as before.
    let present =
        crate::verify::quant::presence(&mut steps, first, perm_r, &perm_r.res, args, &values)
            .ok()?;
    // No condition: present wherever the slot is (a `wildcard`, or `1/1`).
    Some(present.map_or(vmir::TRUE, |present| rb.emit_steps(&steps, &present)))
}

/// The recipe of a term of a footprint slot (its address, a captured value of
/// its quantifier body), `term_r` spliced over the call's arguments and the
/// earlier slots' values (whose recipes are `recipes`). `None` outside a
/// certificate walk and when an operand has no recipe.
fn slot_term_recipe(
    ctx: &mut VerifyContext<'_>,
    w: &SlotWalk<'_>,
    term_r: &BodyRecipe,
    recipes: &[Option<Val>],
) -> Option<Val> {
    let args = &w.call_r?.args;
    let values: Vec<Val> = recipes.iter().cloned().collect::<Option<_>>()?;
    let rb = ctx.recipe.as_mut()?;
    let mut steps = Vec::new();
    let first = rb.next_index();
    // An operand the splice cannot carry leaves the address without one: a
    // read from a chunk set then names no value, as before.
    let term =
        crate::verify::quant::splice(&mut steps, first, term_r, |s| s.resolve(args, &values, &[]))
            .ok()?;
    Some(rb.emit_steps(&steps, &term))
}

/// Apply a single slot `loc ↦ value` to `heap` per `w.direction`: take it
/// (`Consume`) or add it (`Produce`), with `perm` scaled by `w.scale` when set.
/// `present` is where the slot is there: [`ChunkPerm::is_held`] of the unscaled `perm`.
fn apply_slot_perm(
    ctx: &mut VerifyContext<'_>,
    w: &SlotWalk<'_>,
    loc: Loc,
    perm: ChunkPerm,
    present: Id,
    held: Option<Box<HeldRecipe>>,
    value: Value,
    heap: &mut Heap,
) -> Result<(), VerifyError> {
    let scaled = match w.scale {
        Some(s) => perm.scaled(ctx, s),
        None => perm,
    };
    // A share of the slot is held where the slot is, since the share is positive
    // (`inst_obligations`). The heap uses `0 < s * p`, the certificate `0 < p`
    // (`slot_held_recipe`): state that they are equal.
    if w.scale.is_some() && matches!(w.direction, Direction::Produce) {
        let share = scaled.is_held(ctx);
        let same = expr!(ctx, { share } == { present });
        ctx.assume_guarded(same, w.pc_lits.iter().rev().copied());
    }
    let access = Access::Single {
        loc,
        perm: scaled,
        held,
    };
    *heap = match w.direction {
        Direction::Consume => {
            let (out, taken) = heap.consume(ctx, access, ConsumeMode::Take, w.pc_lits)?;
            // The slot value was read before (from the walk's source heap) and
            // the consume read the same location of the same state: they agree
            // where something was taken (see [`Heap::consume`]).
            if ctx.egraph.find(taken.id) != ctx.egraph.find(value.id) {
                let eq = expr!(ctx, { taken.id } == { value.id });
                let guards = w.pc_lits.iter().rev().copied();
                let something = (present, Polarity::Positive);
                ctx.assume_guarded(eq, std::iter::once(something).chain(guards));
            }
            out
        }
        Direction::Produce => heap.produce(ctx, access, value, w.pc_lits)?,
        Direction::Build => unreachable!("a built snapshot has no heap effect"),
    };
    Ok(())
}

/// The `cons` of a resource's snapshot from its per-slot `members`
/// (`present ? Some(v) : None`). Predicate snapshots are single-variant,
/// non-generic ADTs headed by the resource id.
fn build_snapshot(ctx: &mut VerifyContext<'_>, resource: MemberId, members: Vec<Id>) -> Id {
    let cons = ctx.alloc.cons(resource, 0);
    ctx.add_func_app_id(cons, Box::new([]), members.into())
}

/// Evaluate a **value-yielding** `Sub`: remove the chunk at `loc` and hand back
/// what was there, as `Option<T>` (`None` iff nothing was removed).
///
/// This is the consume half of a desugared `unfold`. Unlike the plain `Sub` in
/// [`eval_heap_inst`], which subtracts a freshly-minted chunk value, this reads
/// the **held** chunk's value -- that value *is* the predicate's snapshot, and
/// sharing it with the paired `inhale` is what makes the fold/unfold round-trip
/// hold. In a certificate walk the hit chunk's recipe rides along, so the
/// reconstructed slots purify to `unwrap(proj_i(s))` over it.
fn eval_sub_yield(
    ctx: &mut VerifyContext<'_>,
    state: &mut EvalState,
    inst: &Inst,
) -> Result<(), VerifyError> {
    let InstKind::Heap(HeapInst::Sub {
        base, loc, perm, ..
    }) = &inst.kind
    else {
        unreachable!("eval_sub_yield called on a non-yielding-Sub instruction");
    };
    let pc_lits = collect_pc_lits(ctx, state, inst);
    let base_h = get_heap(ctx, state, base, &pc_lits)?;
    let l = state
        .loc(ctx, loc)
        .expect("acc location must be Addr-typed");
    let kind = l.kind.clone();
    let cperm = eval_perm_structural(ctx, state, perm);
    // The consume hands back the value it took, read from the holders whose
    // permission it took, and (certificate walks) its provenance.
    let access = Access::Single {
        loc: l,
        perm: cperm.clone(),
        held: None,
    };
    let (out, taken) = base_h.consume(ctx, access, ConsumeMode::Take, &pc_lits)?;
    if ctx.recipe.is_some() && taken.recipe.is_none() {
        return Err(VerifyError::Unimplemented(
            "purify: consume of an unheld location",
        ));
    }
    let (held, held_recipe) = (taken.id, taken.recipe);
    state.push_heap(out);

    // Presence is `0 < perm`, built from the permission the instruction names.
    // For a literal amount it const-folds to `true` and `option_member` collapses
    // to a bare `Some`, so the paired `inhale`'s unwrap peels with no proof goal.
    let present = cperm.is_held(ctx);
    let elem = kind.value.clone();
    let opt = ctx.option_member(elem.clone(), present, held);
    // The recipe must purify the value that is *pushed*, which is the option --
    // not the held value inside it. Handing the held value's recipe straight
    // through would leave the paired `OptionUnwrap` emitting `unwrap(held)`, a
    // stray peel with no `Some` under it: sound in the e-graph, where the
    // instruction's own `option_member` reduces, but dangling in a certificate
    // replayed at a client, where it silently severs the fold/unfold identity.
    // Wrapping here keeps the pair `unwrap(Some(r))`, which reduces by the same
    // rule on both paths.
    let opt_recipe = match (ctx.recipe.is_some(), &held_recipe) {
        (true, Some(hr)) => {
            let some_id = ctx.alloc.option_some();
            let rb = ctx.recipe.as_mut().unwrap();
            Some(rb.emit(crate::verify::rewrite::AxiomPure::App {
                func: some_id,
                type_args: vec![elem.clone()],
                args: vec![hr.clone()],
            }))
        }
        _ => None,
    };
    state.push_val(opt, Type::Option(Box::new(elem)), opt_recipe);
    Ok(())
}

/// Inhale produces the footprint and assumes its condition. Exhale checks
/// both. Its [`vmir::ExhaleOutputs`] determine whether it consumes the
/// footprint, returns a snapshot, or does both.
fn eval_resource_op(
    ctx: &mut VerifyContext<'_>,
    state: &mut EvalState,
    inst: &Inst,
    certs: &HashMap<MemberId, ResourceDefinition>,
) -> Result<(), VerifyError> {
    let InstKind::Heap(
        hi @ (HeapInst::Inhale {
            base, call, perm, ..
        }
        | HeapInst::Exhale {
            base, call, perm, ..
        }),
    ) = &inst.kind
    else {
        unreachable!("eval_resource_op called on a non-resource-op instruction");
    };

    let is_inhale = matches!(hi, HeapInst::Inhale { .. });
    // A frame-only exhale is the implicit precondition check of a
    // heap-dependent function call: sufficiency is proven on a scratch
    // subtraction chain (so aliased slots require their sum) whose result
    // is discarded, and a bare-wildcard slot takes the presence path
    // rather than materializing a wildcard permission.
    let frame_only = hi.frame_exhale().is_some();
    let pc_lits = collect_pc_lits(ctx, state, inst);
    // The instruction's own path condition, not only the block's: the heap an
    // `unfolding` opens exists only where the `unfolding` is reached.
    let base_h = get_heap(ctx, state, base, &pc_lits)?;
    let args: Vec<Id> = call.args.iter().map(|v| state.get_val(ctx, v)).collect();
    let scale = eval_perm(ctx, state, perm);
    // Inhale: produce fresh chunks, assume the bool guarded by `0 < scale`
    // (it carries no path condition — the branch lives in the perm scale).
    // Exhale: consume the held chunks, assert the bool under `pc`.
    let (source, direction, bool_guard) = if is_inhale {
        // The bind is the value source: `Fresh` havocs each slot, while
        // `Bound(s)` recovers it as `unwrap(proj_i(s))` so this heap and
        // any other reconstruction from `s` name the *same* terms.
        let source = match hi {
            HeapInst::Inhale {
                bind: Bind::Bound(v),
                ..
            } => {
                // Always a plain `Snap`: a desugared `unfold` names the
                // `PureInst::OptionUnwrap` temp, not the `Option` itself, so
                // the seam is explicit in the instruction stream.
                let sv = state.get_val(ctx, v);
                ValueSource::ProjectSnap(sv, state.recipe_of(v))
            }
            HeapInst::Inhale {
                bind: Bind::SelfSlot,
                ..
            } => {
                return Err(VerifyError::Unimplemented(
                    "`with self` on a resource inhale",
                ));
            }
            _ => ValueSource::Fresh,
        };
        let pos = expr!(ctx, (0 / 1) < r { scale });
        let mut guard = vec![(pos, Polarity::Positive)];
        // Fork model: arms run unguarded (the branch no longer rides in
        // the perm scale), so the block cube must guard the inhaled bool
        // — otherwise a conditional `inhale` on one arm leaks its fact
        // past the branch.
        guard.extend_from_slice(&pc_lits);
        (source, Direction::Produce, guard)
    } else {
        (
            ValueSource::ReadHeap(base_h.clone()),
            Direction::Consume,
            pc_lits.to_vec(),
        )
    };
    let FootprintResult {
        heap: out,
        members,
        slot_recipes,
        slot_named,
        slot_snaps,
        ..
    } = walk_footprint(
        ctx,
        certs,
        call.resource,
        &args,
        call_recipe(ctx, state, &call.args, &inst.pc).as_ref(),
        base_h,
        source,
        direction,
        // At a whole permission the slots keep their own amounts. Scaled, each
        // would be `1 * p`, which is equal but not the same term, and a function
        // call needs the same one for the congruence of `old(f(x)) == f(x)`.
        if *perm == vmir::PermVal::write() {
            None
        } else if state.perm_is_wild(perm) {
            Some(Scale::Wildcard(scale))
        } else {
            Some(Scale::Amount(scale))
        },
        &pc_lits,
        &bool_guard,
        frame_only,
    )?;
    if hi.produces_heap() {
        state.push_heap(if is_inhale {
            let def = certs.get(&call.resource);
            let def = def.ok_or(VerifyError::DependencyFailed)?;
            out.settled(ctx, def.footprint.iter().map(|slot| &slot.kind))
        } else {
            out
        });
    }
    if let Some(res_id) = hi.snap_yield() {
        let s = build_snapshot(ctx, res_id, members.clone());
        // A certificate walk mirrors the snapshot member by member (see
        // [`snapshot_recipe`]). Only a frame-only exhale (a function's
        // precondition check) is ever reached during a recipe walk; a
        // consuming one is method-only, where no recipe is in flight and
        // this yields `None`.
        let arg_recipes: Vec<Option<Val>> = call.args.iter().map(|v| state.recipe_of(v)).collect();
        let recipe = snapshot_recipe(
            ctx,
            certs,
            res_id,
            &arg_recipes,
            &slot_recipes,
            &slot_named,
            &pc_lits,
        )?;
        state.push_val(s, Type::Snap(res_id), recipe);
        // A call's snapshot shares an earlier call's where they agree on every
        // footprint (`heap::restrict`). Method walks only: a certificate walk
        // makes one call per position, and a scratch graph's terms die with it.
        if frame_only && ctx.recipe.is_none() && !ctx.egraph.is_scratch() {
            let call = crate::verify::heap::CallSnap {
                resource: res_id,
                args: args.clone(),
                snap: s,
                members,
                slots: slot_snaps,
            };
            crate::verify::heap::relate_call_snapshot(ctx, call, &pc_lits);
        }
    }
    Ok(())
}

/// The certificate recipe of a frame-only exhale's snapshot (`None` outside a
/// certificate walk), mirroring the snapshot [`walk_single_slot`] builds: per
/// slot `present ? Some(v_i) : None` over the read slot value's recipe, where
/// `present` is the slot's permission recipe over the call's `arg_recipes` and
/// the earlier slot values (`wildcard` read as present, as
/// `quant::presence` does for a quantifier body's call). A conditional
/// precondition (`x != null ==> acc(P(x))`) thus purifies to the same member
/// a caller's snapshot holds on both sides of its condition. Only a
/// frame-only exhale (a function's precondition check) is ever reached during
/// a recipe walk; a consuming one is method-only, where no recipe is in flight,
/// and an inhale yields no snapshot.
fn snapshot_recipe(
    ctx: &mut VerifyContext<'_>,
    certs: &HashMap<MemberId, ResourceDefinition>,
    res_id: MemberId,
    arg_recipes: &[Option<Val>],
    slot_recipes: &[Option<Val>],
    slot_named: &[Option<Val>],
    pc_lits: &[(Id, Polarity)],
) -> Result<Option<Val>, VerifyError> {
    use crate::verify::rewrite::{AxiomInst, AxiomPure};
    if ctx.recipe.is_none() {
        return Ok(None);
    }
    let def = certs.get(&res_id).ok_or(VerifyError::DependencyFailed)?;
    let some_id = ctx.alloc.option_some();
    let cons_id = ctx.alloc.cons(res_id, 0);
    // A slot read without provenance on a path the walk proves dead
    // (e.g. under `unfolding` of a predicate whose body is `false` — a
    // Prusti enum variant that cannot occur) may take any value: the
    // definitional axiom's ite never selects this branch. `unwrap(None)`
    // is that unspecified value, as a term the certificate can carry.
    let dead_path = slot_recipes.iter().any(|r| r.is_none()) && {
        let f = expr!(ctx, false);
        ctx.is_inconsistent()
            || ctx.prove_under_pc(
                f,
                pc_lits,
                Effort::Obligation,
                crate::verify::origin::Obligation::DeadPath,
            )
    };
    let none_id = ctx.alloc.option_none();
    let rb = ctx.recipe.as_mut().unwrap();
    let mut values: Vec<Val> = Vec::with_capacity(slot_recipes.len());
    let mut members_r = Vec::with_capacity(slot_recipes.len());
    for ((slot, r), named) in def.footprint.iter().zip(slot_recipes).zip(slot_named) {
        let elem = slot.elem.clone();
        let v = match r.clone() {
            Some(v) => v,
            None if dead_path => rb.emit_unspecified(ctx.alloc, elem.clone()),
            None => {
                return Err(VerifyError::Unimplemented(
                    "purify: snap value outside footprint",
                ));
            }
        };
        let in_member = match named {
            Some(named) => named.clone(),
            None if dead_path => v.clone(),
            None => {
                return Err(VerifyError::Unimplemented(
                    "purify: a call whose arguments have no recipe",
                ));
            }
        };
        let some = rb.emit(AxiomPure::App {
            func: some_id,
            type_args: vec![elem.clone()],
            args: vec![in_member],
        });
        let present = match slot.shape.is_always_present() {
            true => None,
            false => {
                let args = arg_recipes
                    .iter()
                    .cloned()
                    .collect::<Option<Vec<Val>>>()
                    .ok_or(VerifyError::Unimplemented(
                        "purify: conditional precondition slot over an argument without recipe",
                    ))?;
                let mut steps: Vec<AxiomInst> = Vec::new();
                let first = rb.next_index();
                let p = crate::verify::quant::slot_presence(
                    &mut steps,
                    first,
                    &slot.shape,
                    &args,
                    &values,
                )?;
                p.map(|p| rb.emit_steps(&steps, &p))
            }
        };
        let member = match present {
            None => some,
            Some(present) => {
                let none = rb.emit(AxiomPure::App {
                    func: none_id,
                    type_args: vec![elem],
                    args: Vec::new(),
                });
                rb.emit(AxiomPure::Ternary(present, some, none))
            }
        };
        values.push(v);
        members_r.push(member);
    }
    Ok(Some(rb.emit(AxiomPure::App {
        func: cons_id,
        type_args: Vec::new(),
        args: members_r,
    })))
}

/// What [`frame_snapshot`] builds a frame-only exhale's snapshot from.
pub(crate) enum SnapshotFrom {
    /// The heap, checking framing and the precondition under the given pc,
    /// as at a call.
    Check(Heap),
    /// What stands for each footprint slot of a quantifier body's call (see
    /// [`ValueSource::Stands`]); nothing to check.
    Stands(std::rc::Rc<[crate::verify::quant::ResolvedSlot]>),
}

/// A frame-only exhale's snapshot (see [`frame_snapshot`]).
pub(crate) struct FrameSnapshot {
    pub(crate) snap: Id,
    /// How each footprint slot was framed (a check only; see
    /// [`SlotFrame`]).
    pub(crate) frames: Vec<Option<SlotFrame>>,
}

/// The snapshot a frame-only exhale of `resource(args)` yields (a
/// heap-dependent call's). A quantifier body's call is checked per binding,
/// and its snapshot rebuilt per binding from what stands for its slots (see
/// `heap::ReadResolver`).
pub(crate) fn frame_snapshot(
    ctx: &mut VerifyContext<'_>,
    resource: MemberId,
    args: &[Id],
    from: SnapshotFrom,
    pc: &[(Id, Polarity)],
) -> Result<FrameSnapshot, VerifyError> {
    let certs = ctx
        .certs
        .expect("a verification context carries the certificates");
    let (heap, source, direction) = match from {
        SnapshotFrom::Check(h) => (h.clone(), ValueSource::ReadHeap(h), Direction::Consume),
        SnapshotFrom::Stands(slots) => {
            (Heap::empty(), ValueSource::Stands(slots), Direction::Build)
        }
    };
    let FootprintResult {
        members,
        slot_frames,
        ..
    } = walk_footprint(
        ctx, certs, resource, args, None, heap, source, direction, None, pc, pc, true,
    )?;
    let snap = build_snapshot(ctx, resource, members);
    Ok(FrameSnapshot {
        snap,
        frames: slot_frames,
    })
}

/// A footprint slot's value at `addr` from what stands for it.
fn stand_value(
    ctx: &mut VerifyContext<'_>,
    slot: &crate::verify::quant::ResolvedSlot,
    addr: Id,
) -> Id {
    use crate::verify::quant::Stand;
    match slot.stand {
        Stand::Value(v) => v,
        Stand::Map(m) => {
            let lookup = ctx.alloc.value_map(&slot.kind).lookup;
            ctx.add(Symbolic::FuncApp(lookup, Box::new([]), Box::new([m, addr])))
        }
    }
}

/// Whether the program has a collection of `kind` anywhere: a value of a type
/// that mentions one (a parameter, a local, a field read, an operation's
/// result) or an operation on one (`|s|` is an `Int` over one). Every
/// collection the program can build or compare is one of these.
/// The location kinds of every quantified permission in the program, in first
/// appearance order and without duplicates: the kinds whose value map needs
/// its axiom.
fn decls_qp_kinds(
    decls: &typed_index_collections::TiVec<MemberId, vmir::Declaration>,
) -> Vec<LocationKind> {
    let mut out: Vec<LocationKind> = Vec::new();
    let mut scan = |insts: &[vmir::Inst]| {
        for i in insts {
            if let InstKind::Heap(HeapInst::AddForall { q, .. } | HeapInst::SubForall { q, .. }) =
                &i.kind
            {
                let kind = LocationKind::from_addr_type(&q.loc_ty).expect("QP loc_ty must be Addr");
                if !out.contains(&kind) {
                    out.push(kind);
                }
            }
        }
    };
    for d in decls.iter() {
        match d {
            vmir::Declaration::Method(m) => scan(&m.flatten()),
            vmir::Declaration::Resource(r) => scan(&r.body.insts),
            vmir::Declaration::Function(f) => {
                if let Some(b) = &f.body {
                    scan(&b.insts)
                }
            }
            _ => {}
        }
    }
    out
}

/// The address functions (field and predicate locations, applied with an
/// address result type) anywhere in the program: method, resource and function
/// bodies and the bodies of quantified permissions. Only these are injective;
/// a resource's member also names its boolean contract function, which is why
/// the result type decides.
fn decls_addr_funcs(
    decls: &typed_index_collections::TiVec<MemberId, vmir::Declaration>,
) -> crate::dhash::HashSet<crate::verify::lang::FuncId> {
    fn scan(insts: &[vmir::Inst], out: &mut crate::dhash::HashSet<crate::verify::lang::FuncId>) {
        for i in insts {
            match &i.kind {
                InstKind::Pure(Type::Addr { .. }, PureInst::FunctionCall(fc)) => {
                    out.insert(crate::verify::func_registry::func_id_for_member(
                        fc.function,
                    ));
                }
                InstKind::Heap(HeapInst::AddForall { q, .. } | HeapInst::SubForall { q, .. }) => {
                    scan(&q.body.insts, out)
                }
                _ => {}
            }
        }
    }
    let mut out = crate::dhash::HashSet::default();
    for d in decls.iter() {
        match d {
            vmir::Declaration::Method(m) => scan(&m.flatten(), &mut out),
            vmir::Declaration::Resource(r) => scan(&r.body.insts, &mut out),
            vmir::Declaration::Function(f) => {
                if let Some(b) = &f.body {
                    scan(&b.insts, &mut out)
                }
            }
            _ => {}
        }
    }
    out
}

fn decls_use_coll(
    decls: &typed_index_collections::TiVec<MemberId, vmir::Declaration>,
    kind: CollKind,
) -> bool {
    fn mentions(ty: &Type, kind: CollKind) -> bool {
        match ty {
            Type::Coll(k, tys) => *k == kind || tys.iter().any(|t| mentions(t, kind)),
            Type::Domain(_, args) => args.iter().any(|a| mentions(a, kind)),
            Type::Option(t) => mentions(t, kind),
            Type::Addr { value, .. } => mentions(value, kind),
            _ => false,
        }
    }
    // Recurses into quantifier bodies (a pure `forall`'s, a quantified
    // permission's) and their binder types: a collection used only there still
    // needs its axioms.
    fn insts_use(insts: &[vmir::Inst], kind: CollKind) -> bool {
        insts.iter().any(|i| match &i.kind {
            InstKind::Pure(ty, pi) => {
                mentions(ty, kind)
                    || match pi {
                        PureInst::Coll { op, tys, .. } => {
                            op.kind() == kind || tys.iter().any(|t| mentions(t, kind))
                        }
                        PureInst::CollLit {
                            kind: k, elem_ty, ..
                        } => *k == kind || mentions(elem_ty, kind),
                        PureInst::Forall(q) => {
                            q.bound.iter().any(|t| mentions(t, kind))
                                || insts_use(&q.body.insts, kind)
                        }
                        _ => false,
                    }
            }
            InstKind::Heap(HeapInst::AddForall { q, .. } | HeapInst::SubForall { q, .. }) => {
                q.bound.iter().any(|t| mentions(t, kind)) || insts_use(&q.body.insts, kind)
            }
            _ => false,
        })
    }
    let insts_use = |insts: &[vmir::Inst]| insts_use(insts, kind);
    decls.iter().any(|d| match d {
        vmir::Declaration::Method(m) => insts_use(&m.flatten()),
        vmir::Declaration::Function(f) => {
            f.params.iter().any(|t| mentions(t, kind))
                || mentions(&f.ret, kind)
                || f.body.as_ref().is_some_and(|b| insts_use(&b.insts))
        }
        vmir::Declaration::Resource(r) => {
            r.params.iter().any(|t| mentions(t, kind)) || insts_use(&r.body.insts)
        }
        vmir::Declaration::Axiom(a) => insts_use(&a.body.insts),
        _ => false,
    })
}

/// The context a unit is verified in, with every axiom's fact already available
/// to it. An axiom body is evaluated into the e-graph and its
/// boolean merged with `true` up front; quantification over *values* is a
/// `forall` in the body, which becomes its own lazy-instantiation rule below.
/// A **generic** axiom is evaluated the same way: its body is one root `forall`
/// binding its types ([`vmir::Forall::ty_binders`]; a wrapper binding only types
/// when translation inferred its triggers), stated with them open in the node's
/// payload and fixed per instance by the trigger terms it matches
/// (`rewrite::quantifier`) — there is no up-front type instantiation.
/// Axiom bodies are trusted — no obligations (div-by-zero, deref permission) are
/// checked on them.
///
/// Invariant: the eager ground-axiom evaluation below only ever sees **nullary**
/// quantifier occurrences — axioms are closed and `let` is rejected in pure
/// lowering, so an axiom's top-level `forall`s capture nothing. Occurrences with
/// captures enter the e-graph when an outer instance's body is built
/// (`rewrite::recipe`) or while evaluating a hosting method/resource body,
/// never eagerly here.
///
/// The part that is the same for every unit ([`assume_program_axioms`]) is
/// assumed and saturated **once per program**, by the first unit, and every
/// unit starts from a clone of it
/// ([`AxiomBase`](crate::verify::context::AxiomBase)). Sound because each of
/// its facts follows from the axioms alone, which every unit assumes. What
/// becomes known as units are verified ([`grow_base`]) is added to that base by
/// the next unit, once, and not by every unit to its own clone.
fn unit_context<'a>(
    program: &'a vmir::Program,
    config: &'a crate::Config,
    certs: &'a HashMap<MemberId, ResourceDefinition>,
    fn_certs: &'a HashMap<MemberId, PublishedDef>,
    alloc: &'a mut crate::verify::func_registry::FuncRegistry,
    amounts: vmir::Amounts,
) -> Result<VerifyContext<'a>, VerifyError> {
    let (interner, decls, groups) = (&program.interner, &program.decls, &program.groups);
    let base = match alloc.program_base.take() {
        Some(base) => base,
        None => {
            let mut base = VerifyContext::new(interner, decls, groups, config, &mut *alloc);
            ground_timed(|| assume_program_axioms(&mut base, program))?;
            base.saturate();
            ProgramBase::new(base.into_axiom_base())
        }
    };
    Ok(ground_timed(|| {
        let base = grow_base(base, program, config, certs, fn_certs, alloc);
        let state = base.axioms.clone();
        alloc.program_base = Some(base);
        let mut ctx =
            VerifyContext::start_from(state, interner, decls, groups, config, alloc, amounts);
        ctx.fn_certs = Some(fn_certs);
        ctx.certs = Some(certs);
        ctx
    }))
}

/// Run `f` as ground-graph work. Seeding the ground graph is a large share of
/// the verify phase on a file with many units and axioms, and it ran under no
/// timer at all.
fn ground_timed<T>(f: impl FnOnce() -> T) -> T {
    let t = std::time::Instant::now();
    let out = f();
    stats::bump(|s| s.graph_timing.ground += t.elapsed().as_secs_f64());
    out
}

/// The axioms that hold in every unit of the program: the domain axioms, the
/// collection and value-map axioms the program's declarations call for, and
/// which address functions are injective. Nothing here depends on which units were
/// verified before, so [`unit_context`] assumes it once.
///
/// An axiom's ground call states its callee's `f%pre` token, under the conditions
/// in front of the call, whether or not the callee is verified yet (no `fn_certs`
/// here, see the `FunctionCall` arm of `eval_pure_inst`), as a call in a
/// quantified axiom's body always does (`prepare_body`). The token has an effect
/// only in the units that install the callee's rules.
fn assume_program_axioms(
    ctx: &mut VerifyContext<'_>,
    program: &vmir::Program,
) -> Result<(), VerifyError> {
    for decl in program.decls.iter() {
        let vmir::Declaration::Axiom(ax) = decl else {
            continue;
        };
        let mut state = EvalState::new();
        for inst in &ax.body.insts {
            match &inst.kind {
                InstKind::Pure(ty, pi) => {
                    let pc_lits = InstPc::new(ctx, &state, &[], inst);
                    let (id, _) = eval_pure_inst(ctx, &state, ty, pi, &pc_lits)?;
                    state.push_val(id, ty.clone(), None);
                }
                // An axiom body is never verified — a stray obligation
                // (there are none today: callees are precondition-free)
                // would be skipped, and heap insts cannot occur.
                InstKind::Assert(_) => {}
                _ => return Err(VerifyError::Unimplemented("non-pure inst in axiom body")),
            }
        }
        let res = state.get_val(ctx, &ax.body.res);
        let true_ = expr!(ctx, true);
        ctx.union(res, true_);
        ctx.egraph.rebuild();
    }
    // The built-in collection axioms (`verify::builtin_axioms`): each a closed
    // `forall` node, true, whose element type stays open for its trigger
    // matches to fix. Only a program that has collections of a kind gets that
    // kind's axioms, so others pay nothing. A map brings the set axioms too:
    // its axioms are about the sets `domain(m)` and `range(m)`.
    let uses = |kind| decls_use_coll(&program.decls, kind);
    for kind in CollKind::ALL {
        let needed = uses(kind) || (kind == CollKind::Set && uses(CollKind::Map));
        if !needed {
            continue;
        }
        let ids = ctx
            .alloc
            .coll_axioms(kind, ctx.config.triggers.antecedent_triggers);
        for rid in ids {
            let tys: Box<[Type]> = ctx
                .alloc
                .quant_table()
                .read()
                .expect("recipe table lock")
                .get(rid)
                .open_types()
                .into();
            let q = ctx.add(Symbolic::Forall(rid, tys, Box::new([])));
            let true_ = expr!(ctx, true);
            ctx.union(q, true_);
        }
        ctx.egraph.rebuild();
    }
    // The axioms of each value map a quantified permission uses
    // (`verify::builtin_axioms::value_map`): closed and ground, true on
    // every path. A member that never uses their functions never hears of them.
    let qp_kinds = decls_qp_kinds(&program.decls);
    for kind in &qp_kinds {
        for (func, axiom) in ctx.alloc.value_map_axioms(kind) {
            crate::verify::rewrite::install_definition(&mut ctx.egraph, func, axiom);
        }
        let read = ctx.alloc.value_map(kind).lookup;
        ctx.egraph.mark_map_reads([read]);
    }
    if !qp_kinds.is_empty() {
        ctx.egraph.rebuild();
    }
    // Field and predicate addresses are injective
    // (`address-injectivity`): `a != b` decides `f(a) != f(b)`,
    // which value maps (a read after a write), single takes from a chunk set
    // and the aliasing gates of single chunks compare.
    let addr_funcs = decls_addr_funcs(&program.decls);
    ctx.egraph.mark_injective(addr_funcs);
    Ok(())
}

/// Add to `base` what became known since the last unit started: the definitions
/// of what the snapshots of the resources verified name, and the unfold rules of
/// the functions verified. Every later unit assumes all of them, and none is ever taken back,
/// so each is stated once per program. The members of a recursive group get
/// their certificates only when the whole group is verified, so no unit starts
/// from a base that unfolds the function it verifies.
fn grow_base<'a>(
    base: ProgramBase,
    program: &'a vmir::Program,
    config: &'a crate::Config,
    certs: &'a HashMap<MemberId, ResourceDefinition>,
    fn_certs: &'a HashMap<MemberId, PublishedDef>,
    alloc: &'a mut crate::verify::func_registry::FuncRegistry,
) -> ProgramBase {
    let ProgramBase {
        axioms,
        mut functions,
        mut resources,
    } = base;
    let mut new_resources: Vec<_> = (certs.iter())
        .filter(|&(id, _)| resources.insert(*id))
        .collect();
    new_resources.sort_unstable_by_key(|&(id, _)| *id);
    let new_locations: Vec<_> = (new_resources.iter())
        .flat_map(|(_, def)| &def.footprint)
        .filter_map(|slot| match &slot.shape {
            SlotShape::Quant { locs, .. } => locs.as_ref().map(Locations::definition),
            SlotShape::Single { .. } => None,
        })
        .collect();
    // Sorted: `fn_certs` is a `HashMap`, whose iteration order varies per
    // process, and their order decides which of several equivalent unfoldings
    // saturation reaches first — hence the peak-node count. Without this the
    // `verification_cost_matches_baseline` gate reads a different number on
    // every run.
    let mut new_functions: Vec<_> = fn_certs
        .iter()
        .filter(|&(&id, _)| functions.insert(id))
        .map(|(&id, &def)| (id, def))
        .collect();
    new_functions.sort_unstable_by_key(|&(id, _)| id);
    assert_eq!(
        functions.len(),
        fn_certs.len(),
        "the program's base unfolds a function without a certificate"
    );
    if new_locations.is_empty() && new_functions.is_empty() {
        return ProgramBase {
            axioms,
            functions,
            resources,
        };
    }

    let (interner, decls, groups) = (&program.interner, &program.decls, &program.groups);
    let mut ctx = VerifyContext::start_from(
        axioms,
        interner,
        decls,
        groups,
        config,
        alloc,
        vmir::Amounts::Exact,
    );
    ctx.fn_certs = Some(fn_certs);
    ctx.certs = Some(certs);
    // The definitions of the slots' locations (`heap::restrict`), for the units that name them.
    for (locations, definition) in new_locations {
        crate::verify::rewrite::install_definition(&mut ctx.egraph, locations, definition);
    }
    // Every already-verified function certificate unfolds. `analyze` guarantees a
    // function only calls functions verified earlier, so every function a unit
    // could reference already has a cert in `fn_certs`. A definition is a row the
    // unfold rule joins with: the rule rebuilds the recipe's body lazily (add-only)
    // when a `FuncApp(f, ..)` occurrence is seen during saturation (see
    // `rewrite::function`).
    for (id, def) in new_functions {
        let name = ctx.member_name(id);
        let func = crate::verify::func_registry::func_id_for_member(id);
        // The uniform `f%pre` presence trigger gates every body-unfold: the
        // rule fires only where a `FuncApp(f%pre, args)` node was minted (a
        // value-position call, or a propagation step in an unfolded body).
        //
        // A **contract** function (`#requires` / `#ensures`) is no different —
        // what distinguishes it is only *where it occurs*. A `#requires` occurs
        // as a call (the entry `assume`, a call-site obligation), so the
        // `FunctionCall` arm mints its token like any other callee's. A
        // `#ensures` occurs only inside a post, which reaches a caller through
        // [`post_fact`] and never through a call — so its token is released by
        // the export instead ([`PostRecipe::token`]).
        //
        // A cert exists only for a function with a body or a postcondition
        // (`verify_function`, `contract_post_definition`), so none is opaque.
        let FuncPreToken::PreToken(pre_token) = ctx.alloc.fn_pre_token(id, &name) else {
            unreachable!("function `{name}` has a cert, so it is not opaque")
        };
        // A recursive function's post fact also triggers on its limited
        // twin `f'` — that is what delivers the postcondition at a
        // recursive unroll (the twin has no unfold rule by design). Behind
        // the same `f%pre` token, which the unrolled body propagates for its
        // recursive call.
        crate::verify::rewrite::install_unfold(&mut ctx.egraph, func, pre_token, def);
    }
    ProgramBase {
        axioms: ctx.into_axiom_base(),
        functions,
        resources,
    }
}

/// Resolve a trigger pattern term's heads to what the e-graph speaks — the same
/// mapping [`prepare_body`] applies to the corresponding `PureInst`, so a pattern
/// matches exactly the nodes a body would build — and canonicalize its variables
/// into recipe space: at or above `binder_base` a variable is a binder (`Bound`),
/// below it a free enclosing value whose capture slot is `slot`. A field read
/// (`TrigTerm::Read`) becomes what `read` says the body's read of that heap
/// and (prepared) location resolved to.
pub(crate) fn prepare_trig_term(
    alloc: &crate::verify::func_registry::FuncRegistry,
    term: &vmir::TrigTerm,
    binder_base: usize,
    slot: &crate::dhash::HashMap<usize, usize>,
    read: &dyn Fn(
        &vmir::HeapVal,
        crate::verify::rewrite::PreparedTerm,
    ) -> Result<crate::verify::rewrite::PreparedTerm, VerifyError>,
) -> Result<crate::verify::rewrite::PreparedTerm, VerifyError> {
    use crate::verify::rewrite::{PreparedTerm, TermHead};
    Ok(match term {
        vmir::TrigTerm::Var(k) if *k >= binder_base => PreparedTerm::Bound(k - binder_base),
        vmir::TrigTerm::Var(k) => PreparedTerm::Capture(slot[k]),
        vmir::TrigTerm::Lit(lit) => PreparedTerm::Lit(lit.clone()),
        vmir::TrigTerm::Wild => PreparedTerm::Wild,
        vmir::TrigTerm::Read { heap, loc } => read(
            heap,
            prepare_trig_term(alloc, loc, binder_base, slot, read)?,
        )?,
        vmir::TrigTerm::App {
            head,
            type_args,
            args,
        } => {
            let func = |func| TermHead::Func {
                func,
                type_args: type_args.iter().cloned().collect(),
            };
            let head = match head {
                vmir::TrigHead::Func(id) | vmir::TrigHead::Loc(id) => {
                    func(crate::verify::func_registry::func_id_for_member(*id))
                }
                vmir::TrigHead::AdtCons { adt, variant } => func(alloc.cons(*adt, *variant)),
                vmir::TrigHead::AdtProj {
                    adt,
                    variant,
                    field,
                } => func(alloc.proj(*adt, *variant, *field)),
                vmir::TrigHead::AdtIs { adt, variant } => func(alloc.adt_is(*adt, *variant)),
                vmir::TrigHead::Coll(op) => {
                    assert_eq!(
                        type_args.len(),
                        op.kind().arity(),
                        "a `{op:?}` trigger names its collection's type arguments: {type_args:?}"
                    );
                    TermHead::Coll(type_args.iter().cloned().collect(), *op)
                }
                vmir::TrigHead::CollLit(kind) => {
                    let [elem_ty] = &type_args[..] else {
                        panic!(
                            "a `{kind:?}` literal trigger names its element type: {type_args:?}"
                        );
                    };
                    TermHead::CollLit(*kind, elem_ty.clone())
                }
            };
            PreparedTerm::App {
                head,
                args: args
                    .iter()
                    .map(|a| prepare_trig_term(alloc, a, binder_base, slot, read))
                    .collect::<Result<_, _>>()?,
            }
        }
    })
}

/// Lower an axiom/quantifier body's inst stream into registry-resolved pure
/// steps (every callee down to its verifier `FuncId`), ready for the applier —
/// which has no registry access at rule-application time. `names` resolves a
/// member to its source name, needed for the display label of a minted `f%pre`
/// token (the registry holds no interner). Every operand is passed through
/// `rename` (into the recipe's temp space). A `Deref` that `read` resolves
/// compiles as its [`ReadStep`](crate::verify::quant::ReadStep) says; any other
/// `Deref` is refused.
///
/// Returns the steps, and the tokens they need
/// ([`Call`](crate::verify::rewrite::Call)).
pub(crate) fn prepare_body(
    alloc: &mut crate::verify::func_registry::FuncRegistry,
    quants: &crate::verify::quant::RecipeTable,
    names: &dyn Fn(MemberId) -> String,
    insts: &[vmir::Inst],
    rename: &dyn Fn(&Val) -> Val,
    read: &dyn Fn(&vmir::HeapVal, &Val) -> Option<crate::verify::quant::ReadStep>,
    spliced: &[crate::verify::quant::SnapshotSteps],
) -> Result<
    (
        Vec<crate::verify::rewrite::AxiomInst>,
        Vec<crate::verify::rewrite::Call>,
    ),
    VerifyError,
> {
    use crate::verify::rewrite::{AxiomInst, AxiomPure, Call, Gate};
    let mut out = Vec::with_capacity(insts.len());
    let mut calls = Vec::new();
    // `token(args)` at `inst`, guarded by the path condition of `inst`: a call
    // under `i > 0 ==> ..` must not state the callee's facts at a σ where
    // `i > 0` fails.
    let call = |inst: &Inst, gate, token, type_args, args: Vec<Val>| Call {
        gate,
        token,
        type_args,
        args,
        guards: (inst.pc.conds.iter())
            .map(|(v, p)| (rename(v), *p))
            .collect(),
    };
    let push = |out: &mut Vec<AxiomInst>, i: AxiomInst| {
        out.push(crate::verify::cert::map_operands(&i, rename))
    };
    let mut spliced = spliced.iter();
    for inst in insts {
        if let InstKind::Pure(_, PureInst::Deref(heap, addr)) = &inst.kind
            && let Some(step) = read(heap, addr)
        {
            if let crate::verify::quant::ReadStep::Lookup(kind, map) = step {
                out.push(AxiomInst::Val(AxiomPure::App {
                    func: alloc.value_map(&kind).lookup,
                    type_args: vec![],
                    args: vec![map, rename(addr)],
                }));
            }
            continue;
        }
        // A nested `forall` is a step like any other: it materializes the inner
        // e-node with the enclosing instance's values as capture children. Its
        // capture list is derived (`Forall::free_temps`) and cached on the table by
        // the innermost-first intern that ran just before this one.
        if let InstKind::Pure(_, PureInst::Forall(q)) = &inst.kind {
            let (recipe, free) = quants.entry_of(q)?;
            let caps: Vec<Val> = free.iter().map(|&k| Val::Temp(k)).collect();
            if let Some(inner) = quants.calls(*recipe) {
                let types = quants.get(*recipe).open_types();
                calls.push(call(
                    inst,
                    Gate::Checked,
                    inner.checked,
                    types.clone(),
                    caps.iter().map(rename).collect(),
                ));
                if let Some(made) = inner.made {
                    calls.push(call(
                        inst,
                        Gate::Made,
                        made,
                        types,
                        caps.iter().map(rename).collect(),
                    ));
                }
            }
            push(
                &mut out,
                AxiomInst::Forall {
                    recipe: *recipe,
                    type_args: quants.get(*recipe).open_types(),
                    caps,
                },
            );
            continue;
        }
        // As on the eval walk (`eval_pure_inst`'s `FunctionCall` arm): the
        // application, and the callee's `f%pre(args)` token that lets
        // `rewrite::function` unfold its body *here*, and for a function of a
        // recursion cycle its `f%made(args)`. Without the first token an
        // instance materializes `f(σ)` opaquely and the callee never unfolds
        // under the quantifier.
        if let InstKind::Pure(_, PureInst::FunctionCall(fc)) = &inst.kind {
            push(
                &mut out,
                AxiomInst::Val(AxiomPure::App {
                    func: crate::verify::func_registry::func_id_for_member(fc.function),
                    type_args: fc.type_args.clone(),
                    args: fc.args.iter().cloned().collect(),
                }),
            );
            if let FuncPreToken::PreToken(pre_token) =
                alloc.fn_pre_token(fc.function, &names(fc.function))
            {
                let types = &fc.type_args;
                let args: Vec<Val> = fc.args.iter().map(rename).collect();
                let made = alloc.made_token(fc.function);
                calls.push(call(
                    inst,
                    Gate::Checked,
                    pre_token,
                    types.clone(),
                    args.clone(),
                ));
                if let Some(made) = made {
                    calls.push(call(inst, Gate::MadeAndTrue, made, types.clone(), args));
                }
            }
            continue;
        }
        // A heap-dependent call's snapshot: captured, which `Canonical` names
        // in place of the step's temp, or rebuilt by the steps it spliced,
        // already in the recipe's space.
        if let InstKind::Heap(hi) = &inst.kind
            && hi.frame_exhale().is_some()
        {
            let snapshot = spliced.next().expect("a splice per call");
            out.extend(snapshot.steps.iter().cloned());
            for (covers, args) in &snapshot.covers {
                calls.push(call(inst, Gate::Shown, *covers, vec![], args.clone()));
            }
            continue;
        }
        let prepared = match &inst.kind {
            InstKind::Pure(_, pi) => AxiomInst::Val(match pi {
                PureInst::Binary(op, l, r) => AxiomPure::Binary(*op, l.clone(), r.clone()),
                PureInst::Ternary(c, t, e) => AxiomPure::Ternary(c.clone(), t.clone(), e.clone()),
                PureInst::RealCast(v) => AxiomPure::RealCast(v.clone()),
                PureInst::FunctionCall(_) => unreachable!("handled above"),
                PureInst::AdtCons {
                    adt,
                    type_args,
                    variant,
                    args,
                } => AxiomPure::App {
                    func: alloc.cons(*adt, *variant),
                    type_args: type_args.clone(),
                    args: args.clone(),
                },
                PureInst::AdtProj {
                    adt,
                    type_args,
                    variant,
                    field,
                    base,
                } => AxiomPure::App {
                    func: alloc.proj(*adt, *variant, *field),
                    type_args: type_args.clone(),
                    args: vec![base.clone()],
                },
                PureInst::AdtIs {
                    adt,
                    type_args,
                    variant,
                    base,
                } => AxiomPure::App {
                    func: alloc.adt_is(*adt, *variant),
                    type_args: type_args.clone(),
                    args: vec![base.clone()],
                },
                PureInst::Fresh
                | PureInst::Deref(..)
                | PureInst::Perm(..)
                | PureInst::OptionUnwrap(_)
                | PureInst::Forall(_) => {
                    return Err(VerifyError::Unimplemented("impure inst in axiom body"));
                }
                PureInst::Coll { tys, op, args } => AxiomPure::Coll {
                    tys: tys.clone(),
                    op: *op,
                    args: args.clone(),
                },
                PureInst::CollLit {
                    kind,
                    elem_ty,
                    elem,
                } => AxiomPure::CollLit {
                    kind: *kind,
                    elem_ty: elem_ty.clone(),
                    elem: elem.clone(),
                },
            }),
            // Never verified; nothing to record.
            InstKind::Assert(_) => continue,
            // A permission step defines no value (only a quantified permission's
            // body has them; its inverse axiom reads them itself).
            InstKind::Perm(_) => continue,
            _ => return Err(VerifyError::Unimplemented("non-pure inst in axiom body")),
        };
        push(&mut out, prepared);
    }
    Ok((out, calls))
}

/// The chunk set a quantified permission denotes at this program point: its
/// body plus the values its captured temps have in the live state and its heap
/// reads resolved against the live heaps (`heap::resolve_reads`). It starts
/// with [`QpCheck::Body`]. Only production can opt into assuming injectivity.
fn quant_spec_of(
    ctx: &mut VerifyContext<'_>,
    state: &EvalState,
    q: &vmir::QuantChunks,
    pc: &PathConds,
) -> Result<QuantSpec, VerifyError> {
    let free = q.free_temps();
    let temps = free.iter().map(|&k| (k, state.vals[k]));
    let temp_recipes = ctx.recipe.as_ref().and_then(|_| {
        free.iter()
            .map(|&k| state.recipe_of(&Val::Temp(k)))
            .collect::<Option<Rc<[Val]>>>()
    });
    let pc_lits = pc_lits_raw(ctx, state, pc);
    let mut heap_of = |ctx: &mut VerifyContext<'_>, h: &_| get_heap(ctx, state, h, &pc_lits);
    let caps = crate::verify::heap::resolve_reads(
        ctx,
        q,
        temps.collect(),
        temp_recipes,
        &mut heap_of,
        &pc_lits,
    )?;
    Ok(QuantSpec {
        q: Rc::new(q.clone()),
        caps,
        // Stated here, so nothing about it is established yet.
        check: QpCheck::Body,
    })
}

/// Per-instruction evaluator: the shared signature of [`eval_method_inst`] and
/// [`eval_resource_body_inst`], so [`walk_body`] can be parameterized by which
/// one the body kind uses.
type EvalFn = fn(
    &mut VerifyContext<'_>,
    &mut EvalState,
    &Inst,
    &HashMap<MemberId, ResourceDefinition>,
) -> Result<(), VerifyError>;

/// The single body-walk shared by all three drivers: for each instruction,
/// discharge its side-condition [`inst_obligations`] under the path condition,
/// then evaluate it, snapshotting for the visualizer throughout. One place, so an
/// obligation added to `inst_obligations` cannot be skipped by one driver.
///
/// `eval` selects the per-inst semantics (method/function vs resource body).
fn walk_body(
    ctx: &mut VerifyContext<'_>,
    program: &vmir::Program,
    state: &mut EvalState,
    snap: &mut Snapshotter,
    insts: &[Inst],
    certs: &HashMap<MemberId, ResourceDefinition>,
    eval: EvalFn,
) -> Result<(), VerifyError> {
    for (inst_idx, inst) in insts.iter().enumerate() {
        assert_statement_pc_is_block_cube(ctx, inst);
        let vals_before = state.vals.len();
        let heaps_before = state.heaps.len();
        // Rendering the instruction (and cloning heaps for the viz snapshot) is
        // pure diagnostics — deferred to the failure paths and the (env-gated)
        // snapshotter so the hot path pays nothing for it.
        let inst_text = |program: &vmir::Program| {
            format_inst(
                inst,
                &program.decls,
                &program.interner,
                &program.groups,
                vals_before,
                heaps_before,
            )
        };
        crate::verify::qp_trace::at_inst(inst_idx, insts.len(), || inst_text(program));
        crate::verify::origin::at_inst(inst.origin, inst_idx, || inst_text(program));
        let pc_lits = collect_pc_lits(ctx, state, inst);
        for (goal, err) in inst_obligations(ctx, state, &inst.kind, &pc_lits) {
            if !ctx.prove_under_pc(
                goal,
                &pc_lits,
                Effort::Obligation,
                side_condition_kind(&inst.kind),
            ) {
                if crate::verify::viz::dump_perm_enabled() {
                    eprintln!(
                        "[perm-dump] failed obligation goal:\n{}",
                        crate::verify::viz::dump_term(ctx, goal, 64),
                    );
                }
                crate::verify::qp_trace::flush_instances(ctx);
                let inst_text = inst_text(program);
                if snap.enabled() {
                    let heaps = display_heaps(state, &inst.kind, heaps_before);
                    snap.snapshot(ctx, &heaps, &format!("FAIL: {}", inst_text), Some(goal));
                }
                return Err(err.with_inst(inst_text, inst_idx, insts.len()));
            }
        }
        // A quantifier's own side conditions, discharged once per syntactic
        // occurrence against fresh binders in a scratch clone (see
        // [`check_forall_wd`]). It happens here, not in the evaluator, because it
        // needs the path condition — and here it cannot be forgotten by one of the
        // three drivers. Axiom bodies never reach this walk: they stay trusted.
        // It also resolves the quantifier's heap reads, which its step captures.
        if let InstKind::Pure(_, PureInst::Forall(q)) = &inst.kind {
            match check_forall_wd(ctx, q, state, &pc_lits) {
                Ok(reads) => {
                    crate::verify::qp_trace::forall_resolved(ctx, q, &reads);
                    state.forall_reads = reads;
                }
                Err(err) => {
                    crate::verify::qp_trace::flush_instances(ctx);
                    let inst_text = inst_text(program);
                    if snap.enabled() {
                        let heaps = display_heaps(state, &inst.kind, heaps_before);
                        snap.snapshot(ctx, &heaps, &format!("FAIL: {}", inst_text), None);
                    }
                    return Err(err.with_inst(inst_text, inst_idx, insts.len()));
                }
            }
        }
        let evaluated = eval(ctx, state, inst, certs);
        crate::verify::qp_trace::flush_instances(ctx);
        // A framing decided for this instruction never serves a later one.
        state.framed_read.take();
        if let Err(err) = evaluated {
            let inst_text = inst_text(program);
            if snap.enabled() {
                let heaps = display_heaps(state, &inst.kind, heaps_before);
                snap.snapshot(ctx, &heaps, &format!("FAIL: {}", inst_text), None);
            }
            return Err(err.with_inst(inst_text, inst_idx, insts.len()));
        }
        stats::bump(|s| s.insts_processed += 1);
        if snap.enabled() {
            let highlight =
                (state.vals.len() > vals_before).then(|| state.vals[state.vals.len() - 1]);
            let heaps = display_heaps(state, &inst.kind, heaps_before);
            snap.snapshot(ctx, &heaps, &inst_text(program), highlight);
        }
    }
    Ok(())
}

pub(crate) fn verify_method(
    program: &vmir::Program,
    config: &crate::Config,
    method_name: &str,
    method: &Method,
    certs: &HashMap<MemberId, ResourceDefinition>,
    fn_certs: &HashMap<MemberId, PublishedDef>,
    alloc: &mut crate::verify::func_registry::FuncRegistry,
) -> Result<(), VerifyError> {
    let _origin =
        crate::verify::origin::begin_unit(crate::verify::origin::UnitKind::Method, method_name);
    let mut ctx = unit_context(
        program,
        config,
        certs,
        fn_certs,
        alloc,
        vmir::Amounts::Exact,
    )?;
    let mut state = EvalState::new();
    crate::verify::qp_trace::begin_unit("method", method_name);
    let mut snap = Snapshotter::from_env(method_name);
    snap.snapshot(&ctx, &[], "init", None);

    // Block walker (Stage 3): evaluate blocks in stored order — which is
    // topological *and* the original emission order, so positional `EvalState`
    // temps (`vals[n]` == `Temp(n)`) stay valid — running each block's `join`
    // phase then its `body` phase through the same per-inst engine (`walk_body`)
    // the flat verifier used. The heap threads linearly via each inst's explicit
    // `base: HeapVal`; the per-predecessor structural merge is a later stage.
    for (bid, block) in method.blocks.iter_enumerated() {
        // Stored order is topological: a block's predecessors have smaller ids.
        // (A future lowering bug that broke this would corrupt positional eval.)
        debug_assert!(
            match &block.preds {
                vmir::Preds::Entry => true,
                vmir::Preds::From(p) => p.0 < bid.0,
                vmir::Preds::Join { then_, els, .. } => then_.0 < bid.0 && els.0 < bid.0,
            },
            "blocks must be stored in topological order (preds precede)"
        );
        // ── Stage-4 heap hook ──────────────────────────────────────────────
        // Stage 4 will derive this block's `h_in` from `block.preds` here (a
        // `HeapInst::Merge` for a `Join`). Stage 3 threads the heap linearly via
        // the insts' explicit `base: HeapVal` refs, so there is nothing to do.
        // ───────────────────────────────────────────────────────────────────
        // No scratch *use* during the join phase: the cube's reach boolean is
        // materialized *by* the join, so it isn't resolvable until join runs.
        // The previous block's scratch is kept (still mirrored, unread) only
        // when this block is its sole successor in line, the one block that can
        // inherit it: `begin_block` decides, by whether this cube implies it.
        // A join's cube never does (it is weaker than either arm's), so a join
        // drops it here rather than mirroring its merge into a dead graph.
        match &block.preds {
            vmir::Preds::From(p) if p.0 + 1 == bid.0 => ctx.end_block_keeping_scratch(),
            _ => ctx.end_block(),
        }
        state.join_arms_dead = match &block.preds {
            vmir::Preds::Join { then_, els, .. } => Some((
                state.dead_blocks.contains(&then_.0),
                state.dead_blocks.contains(&els.0),
            )),
            _ => None,
        };
        state.block_cube = Some(block.cube.clone());
        crate::verify::origin::at_block(|| format!("bb{} join", bid.0));
        walk_body(
            &mut ctx,
            program,
            &mut state,
            &mut snap,
            &block.join,
            certs,
            eval_method_inst,
        )?;
        // Record this block's cube for the per-block scratch. All body insts
        // share it (vmir::Block::cube), so the scratch assumes it once, or
        // inherits the predecessor's and assumes only the literals it adds.
        let cube = pc_lits_raw(&mut ctx, &state, &block.cube);
        ctx.begin_block(cube);
        crate::verify::origin::at_block(|| format!("bb{} body", bid.0));
        walk_body(
            &mut ctx,
            program,
            &mut state,
            &mut snap,
            &block.body,
            certs,
            eval_method_inst,
        )?;
        // Dead-arm tagging: if the block's cube is now refuted in the ground
        // graph (an unreachable arm — e.g. after `inhale false` unioned a reach
        // flag with `false`), tag the block so a downstream join merge drops its
        // heap instead of forming a `0`-leaf that would need a case split. Cheap:
        // just consults folded literals, no clone. Reachability propagates too: a
        // block whose only predecessor is dead, or whose join has both arms dead,
        // is dead.
        let unreached = match &block.preds {
            vmir::Preds::From(p) => state.dead_blocks.contains(&p.0),
            vmir::Preds::Join { .. } => state.join_arms_dead == Some((true, true)),
            vmir::Preds::Entry => false,
        };
        // Raw: this runs *inside* the block, so `collect_pc_lits` would
        // prepend the very cube being lowered.
        let lits = pc_lits_raw(&mut ctx, &state, &block.cube);
        let refuted = unreached
            || lits.iter().any(|(id, pol)| {
                matches!(
                    ctx.egraph.known(*id).as_ref(),
                    Some(Literal::Bool(b)) if *b != matches!(pol, Polarity::Positive)
                )
            });
        if refuted {
            state.dead_blocks.insert(bid.0);
        }
    }
    ctx.end_block();
    if let Some(t) = crate::verify::heap::MergeTrace::take() {
        eprintln!(
            "[merge-trace] {method_name}: selects_built={} zero_leaves={} max_depth={}",
            t.selects_built, t.zero_leaves, t.max_depth
        );
    }
    Ok(())
}

/// Verify a resource self-contained: run its body in a fresh egraph with fresh
/// symbolic params (a two-state resource's pre-state snapshot is an ordinary
/// trailing param), discharging each instruction's side-condition obligations
/// under its path condition. A resource always has a body, so this always
/// yields a definition. This establishes well-formedness **once**; method call
/// sites reuse it without re-checking (see [`eval_resource_call`]).
pub(crate) fn verify_resource(
    program: &vmir::Program,
    config: &crate::Config,
    self_id: MemberId,
    resource: &Resource,
    certs: &HashMap<MemberId, ResourceDefinition>,
    fn_certs: &HashMap<MemberId, PublishedDef>,
    alloc: &mut crate::verify::func_registry::FuncRegistry,
) -> Result<ResourceDefinition, VerifyError> {
    let body = &resource.body;
    let resource_name = program.name(self_id);

    let _origin =
        crate::verify::origin::begin_unit(crate::verify::origin::UnitKind::Resource, resource_name);
    let mut ctx = unit_context(
        program,
        config,
        certs,
        fn_certs,
        alloc,
        program.amounts(self_id),
    )?;
    // The certificate recipe is built by the walk itself: each `acc` records a
    // footprint slot, `Deref`s resolve through chunk provenance. Installed
    // after the axioms are in, so axiom bodies don't mirror into the recipe.
    ctx.recipe = Some(crate::verify::cert::RecipeBuilder::new(
        resource.params.len(),
        None,
    ));
    let params: Vec<Id> = resource
        .params
        .iter()
        .map(|ty| ctx.fresh_symbolic_value(ty.clone()))
        .collect();
    // A two-state (`Ctx`) resource needs no special seeding: its pre-state
    // arrives as the trailing snapshot parameter (a fresh symbolic like any
    // other param) and its body's entry bound `inhale` reconstructs the pre-state
    // heap, implicitly assuming the precondition resource's conditions.
    let mut state = EvalState::with_args(params, resource.params.clone());

    crate::verify::qp_trace::begin_unit("resource", resource_name);
    let mut snap = Snapshotter::from_env(resource_name);
    snap.snapshot(&ctx, &[], "init", None);

    walk_body(
        &mut ctx,
        program,
        &mut state,
        &mut snap,
        &body.insts,
        certs,
        eval_resource_body_inst,
    )?;

    // Capture the body as a pure recipe (add-only; imports no e-classes). Each
    // call site rebuilds the footprint addresses/permissions and the conditions
    // from the recipe and re-derives any merge it needs itself (Finding C).
    // Slot address/permission recipes and the conditions are sliced out of
    // the shared step stream the walk built.
    let rb = ctx.recipe.take().expect("resource walk builds a recipe");
    rb.into_resource()
}

/// Verify a non-recursive function and capture its body as a **pure term
/// recipe** ([`FunctionDefinition`]) for other units to unfold lazily at call
/// sites (`rewrite::function`). Abstract functions (no body) have nothing
/// to verify.
///
/// The walk runs the ordinary live eval (obligations, a bound `inhale`/`Unfold` heap
/// reconstruction, `Deref` values), logging each heap-reconstruction event into
/// `ctx.heap_events`. Then [`purify_function`] re-walks the body once, turning it
/// into an add-only recipe over the params (and the snapshot param, for
/// heap-dependent functions): every `Deref` becomes the pure term the snapshot
/// projects to (`unwrap(proj_i(snap))`, possibly nested through `unfolding`), and
/// the entry `assume f#requires` is **dropped** so that no precondition-derived
/// merge can ride into a call site (a recipe imports no e-classes).
///
/// Callees — including the function's own `f#requires`/`f#ensures` contract
/// functions — are ordinary `Function` decls verified earlier in dependency
/// order, so their recipes are already in `fn_certs` and their unfold rules
/// installed; saturation discharges the contract obligations lazily.
#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_function(
    program: &vmir::Program,
    config: &crate::Config,
    function_name: &str,
    self_id: MemberId,
    function: &Function,
    certs: &HashMap<MemberId, ResourceDefinition>,
    fn_certs: &HashMap<MemberId, PublishedDef>,
    // `self_id`'s SCC iff it is a genuine recursion cycle. In-SCC callees are
    // retargeted to their limited twin in the recipe, and this function's own
    // limited twin is recorded so its unfold rule frames `f(x) == f'(x)`.
    recursive_scc: Option<&RecursiveScc>,
    alloc: &mut crate::verify::func_registry::FuncRegistry,
) -> Result<Option<PublishedDef>, VerifyError> {
    let Some(body) = function.body.as_ref() else {
        // Abstract/uninterpreted function: no body to verify. Its contract
        // decls are verified as ordinary Functions (spec WF); synthesize the
        // guarded post axiom from the contract links, if any.
        return Ok(contract_post_definition(
            alloc,
            program,
            self_id,
            function,
            recursive_scc.is_some(),
        ));
    };

    let _origin =
        crate::verify::origin::begin_unit(crate::verify::origin::UnitKind::Function, function_name);
    let mut ctx = unit_context(
        program,
        config,
        certs,
        fn_certs,
        alloc,
        program.amounts(self_id),
    )?;
    // The certificate recipe is built by the walk itself (single pass): only the
    // limited-twin substitution set is fixed up front. The exported post is not
    // recognized out of the walk at all -- it is built from the declaration's
    // `ensures` link once the walk is done (`post_fact`). No precondition guard
    // is prepared: a function's facts are gated by its `f%pre` token, released
    // at the call.
    let recipe = crate::verify::cert::RecipeBuilder::new(
        function.params.len(),
        recursive_scc.map(|scc| scc.members.clone()),
    );
    // A postcondition is the `ensures` link of some function. Only matters for
    // recursive calls, so only looked for in a recursion cycle.
    let is_post_contract = recursive_scc.is_some()
        && program.decls.iter().any(|d| {
            matches!(d, vmir::Declaration::Function(g)
                if g.ensures.as_ref().is_some_and(|e| e.member == self_id))
        });
    ctx.recipe = Some(match is_post_contract {
        true => recipe.post_contract(),
        false => recipe,
    });
    // Recursive batch: every SCC member's spec-derived post axiom is available
    // while this body is checked (Silicon emits `post` in phase 1, before the
    // phase-2 body check) — this is what lets the exit assert use a recursive
    // call's postcondition (induction; termination is not checked, same as
    // Silicon without `decreases`). It is gated by the call's `f%made` token, which
    // the `FunctionCall` arm assumes under the call's path condition.
    for &(func, made, post) in recursive_scc.iter().flat_map(|scc| &scc.posts) {
        crate::verify::rewrite::install_post(&mut ctx.egraph, func, made, post);
    }
    // Params seed the initial `Val::Temp(0..n_params)` slots (heap-free: no ctx heap).
    let params: Vec<Id> = function
        .params
        .iter()
        .map(|ty| ctx.fresh_symbolic_value(ty.clone()))
        .collect();
    let param_types: Vec<Type> = function.params.iter().cloned().collect();
    let mut state = EvalState::with_args(params.clone(), param_types);

    crate::verify::qp_trace::begin_unit("function", function_name);
    let mut snap = Snapshotter::from_env(function_name);
    snap.snapshot(&ctx, &[], "init", None);
    // The method-body eval path handles every inst a function body can contain
    // (pure ops, the entry `assume`, `Snap`/a bound `inhale`/`Unfold` for heap-dependent
    // functions).
    walk_body(
        &mut ctx,
        program,
        &mut state,
        &mut snap,
        &body.insts,
        certs,
        eval_method_inst,
    )?;

    // The walk mirrored the body into a pure, add-only recipe (params → args
    // at call sites via `build_instance`); `Deref` values became the pure
    // terms their chunks carry as provenance (`unwrap(proj_i(snap))`), and the
    // entry `assume f#requires` was dropped (Finding B — `Assume` emits no
    // recipe step, so the precondition cannot leak into callers).
    let rb = ctx.recipe.take().expect("function walk builds a recipe");
    let (steps, token_steps) = rb.into_function_parts(ctx.alloc)?;
    // `ensures` is the single export mechanism: the post is built from the
    // declaration link, identically to an abstract function's, and kept as its
    // own recipe over the params. The body's own exit `assert f#ensures(..)`
    // stayed a pure obligation — it proved the link, it does not publish it.
    let post = post_fact(
        ctx.alloc,
        program,
        self_id,
        function,
        recursive_scc.is_some(),
    );
    let res = state
        .recipe_of(&body.res)
        .ok_or(VerifyError::Unimplemented(
            "purify: function result without a recipe",
        ))?;
    // A recursive function records its limited twin so the unfold rule frames
    // `f(x) == f'(x)`. Minted here (not in the recipe) so the id exists even if
    // the body has no reachable recursive call under some path.
    let limited = recursive_scc.map(|_| {
        let name = ctx.member_name(self_id);
        ctx.alloc.limited(self_id, &name)
    });
    let def = FunctionDefinition {
        n_params: function.params.len(),
        steps,
        res: Some(res),
        limited,
        token_steps,
        post,
    };
    Ok(Some(PublishedDef::publish(&ctx.alloc.symbols(), def)))
}

/// A recursion cycle of functions, which are verified as one batch.
pub(crate) struct RecursiveScc {
    members: crate::dhash::HashSet<MemberId>,
    /// What each body may assume about the calls it makes inside the cycle: the
    /// function, its `f%made` token and its postcondition. Published once, and
    /// installed in the graph of every member that is verified.
    posts: Vec<(FuncId, FuncId, PublishedDef)>,
}

impl RecursiveScc {
    pub(crate) fn publish(
        program: &vmir::Program,
        members: &[MemberId],
        alloc: &mut crate::verify::func_registry::FuncRegistry,
    ) -> Self {
        let mut posts = Vec::new();
        for &m in members {
            let vmir::Declaration::Function(f) = &program.decls[m] else {
                unreachable!("analyze guarantees a recursive SCC contains only functions");
            };
            if let Some(post) = contract_post_definition(alloc, program, m, f, false) {
                let made = alloc.made_token(m).expect("a cycle's tokens are minted");
                let func = crate::verify::func_registry::func_id_for_member(m);
                posts.push((func, made, post));
            }
        }
        Self {
            members: members.iter().copied().collect(),
            posts,
        }
    }
}

/// The **single** fact a function publishes to its callers: `f#ensures(params,
/// f(params))`, built from the declaration's `ensures` link — never from
/// anything the body contains. Identical for abstract and bodied functions,
/// heap-free and heap-dependent ones (a heap-dependent function's snapshot is a
/// trailing param, so it is just another `ContractArg::Val`).
///
/// Returned as a **standalone** [`PostRecipe`] over the params rather than as a
/// slice of the body's stream, so that replaying it needs no body instance.
///
/// The fact carries **no guards of its own**: it is gated by the call-site
/// token: `f%pre`, which is minted exactly where the precondition was checked,
/// or `f%made` while the recursion cycle of `f` is verified.
/// It expresses the result as the application
/// `f(params)` — not a rebuilt body — so at a recursive unroll's `f'(smaller)`
/// occurrence it talks about that very node, which is Silicon's `post` axiom.
fn post_fact(
    alloc: &mut crate::verify::func_registry::FuncRegistry,
    program: &vmir::Program,
    self_id: MemberId,
    function: &Function,
    // Set when this is the function's *own* definition and it sits in a
    // recursion cycle: the fact then expresses the result as the limited twin
    // `f'(params)`, matching the `f(x) == f'(x)` frame its unfold rule installs.
    // Without the frame an abstract SCC member would be unreachable from a
    // sibling's recipe, which lowers it to `f'`. Cleared for the in-batch
    // pre-seed (rules keyed on the full ids, no frames installed yet).
    recursive: bool,
) -> Option<crate::verify::cert::PostRecipe> {
    use crate::verify::cert::PostRecipe;
    use crate::verify::func_registry::func_id_for_member;
    use crate::verify::rewrite::{AxiomInst, AxiomPure};

    let en = function.ensures.as_ref()?;
    let n_params = function.params.len();
    let mut steps: Vec<AxiomInst> = Vec::new();
    let emit = |steps: &mut Vec<AxiomInst>, pure: AxiomPure| -> Val {
        let v = Val::Temp(n_params + steps.len());
        steps.push(AxiomInst::Val(pure));
        v
    };
    // Link args are over the params (`Temp(0..n_params)`) — identity in recipe
    // space, so they can be used verbatim.
    let self_app = emit(
        &mut steps,
        AxiomPure::App {
            func: match recursive {
                true => alloc.limited(self_id, program.name(self_id)),
                false => func_id_for_member(self_id),
            },
            type_args: Vec::new(),
            args: (0..n_params).map(Val::Temp).collect(),
        },
    );
    let args: Vec<Val> = en
        .args
        .iter()
        .map(|a| match a {
            vmir::ContractArg::Val(v) => v.clone(),
            vmir::ContractArg::Result => self_app.clone(),
        })
        .collect();
    let res = emit(
        &mut steps,
        AxiomPure::App {
            func: func_id_for_member(en.member),
            type_args: Vec::new(),
            args: args.clone(),
        },
    );
    // The `#ensures` member's own presence token. It is an ordinary function, and
    // this is the only position it ever occurs in — no call site mints it — so the
    // export carries it alongside the truth (`PostRecipe::token`).
    // The member holds the lowered postcondition as its body, so it is never
    // opaque.
    let FuncPreToken::PreToken(pre_token) = alloc.fn_pre_token(en.member, program.name(en.member))
    else {
        unreachable!(
            "`#ensures` member `{}` has a body, so it is not opaque",
            program.name(en.member)
        )
    };
    let token = emit(
        &mut steps,
        AxiomPure::App {
            func: pre_token,
            type_args: Vec::new(),
            args,
        },
    );
    Some(PostRecipe {
        steps,
        res,
        token: Some(token),
    })
}

/// Synthesize an **abstract** function's definition: no body, nothing to
/// verify — just [`post_fact`], the guarded post axiom `pre-token ⟹
/// f#ensures(params, f(params))` built from the contract links. (Silicon's
/// phase 1 emits `post`/`postProp` for abstract functions once the spec is
/// well-defined; our contract decls get that WF check as ordinary `Function`
/// verification, scheduled first by the link edges in `analyze`.) `None` when
/// there is nothing to export: no ensures.
fn contract_post_definition(
    alloc: &mut crate::verify::func_registry::FuncRegistry,
    program: &vmir::Program,
    self_id: MemberId,
    function: &Function,
    recursive: bool,
) -> Option<PublishedDef> {
    let post = post_fact(alloc, program, self_id, function, recursive)?;
    let def = FunctionDefinition {
        n_params: function.params.len(),
        steps: Vec::new(),
        res: None,
        limited: recursive.then(|| alloc.limited(self_id, program.name(self_id))),
        // An abstract function has no body, hence no propagated callee tokens.
        token_steps: Vec::new(),
        post: Some(post),
    };
    Some(PublishedDef::publish(&alloc.symbols(), def))
}

/// The [`Obligation`](crate::verify::origin::Obligation) every goal
/// [`inst_obligations`] returns for `kind` is: a pure instruction's are its
/// well-definedness, a heap instruction's its permission amount.
fn side_condition_kind(kind: &InstKind) -> crate::verify::origin::Obligation {
    use crate::verify::origin::Obligation;
    match kind {
        InstKind::Pure(..) => Obligation::WellDefinedness,
        InstKind::Heap(_) | InstKind::Perm(_) => Obligation::PermAmount,
        InstKind::Assume(_) | InstKind::Assert(_) | InstKind::Refute(_) => {
            unreachable!("inst_obligations returns no goal for {kind:?}")
        }
    }
}

/// Proof obligations implied by an instruction's kind, as `(goal, error)` pairs
/// that must each be proven `true` under the instruction's path condition. A
/// `Deref` requires a positive permission for the location it reads; `fold`,
/// `unfold` and `unfolding` require a positive amount; `acc` requires a
/// non-negative permission; division requires a non-zero divisor.
///
/// This is the **single** source of per-instruction obligations: every body
/// driver (`verify_method`, `verify_resource`, `verify_function`) discharges
/// exactly this list, so an obligation added here is checked everywhere.
fn inst_obligations(
    ctx: &mut VerifyContext<'_>,
    state: &EvalState,
    kind: &InstKind,
    pc_lits: &[(Id, Polarity)],
) -> Vec<(Id, VerifyError)> {
    match kind {
        // `0 < perm(heap, loc)` — the location must be framed by the heap being
        // read. In a function body that heap is the one the entry bound `inhale`
        // reconstructs from the snapshot parameter, so this failing means a read
        // outside the declared precondition. `chunk_under_pc` lets an address
        // that only aliases a held chunk under this instruction's branch (e.g.
        // `y.f` where `x == y` holds here) still frame.
        InstKind::Pure(_, PureInst::Deref(hv, loc)) => {
            let heap = match get_heap(ctx, state, hv, pc_lits) {
                Ok(heap) => heap,
                Err(e) => return vec![(expr!(ctx, false), e)],
            };
            let Some(l) = state.loc(ctx, loc) else {
                return vec![(expr!(ctx, false), VerifyError::InsufficientPermission)];
            };
            // A chunk set's body evaluated once already, at its inhale.
            let framing = heap
                .framing(ctx, &l, pc_lits)
                .unwrap_or_else(|e| panic!("quantified chunk body failed to re-evaluate: {e:?}"));
            // Decided per leaf (a branch-structured held perm is never
            // materialized); on failure a trivially-false goal carries the error.
            if !framing.frames(ctx) {
                return vec![(expr!(ctx, false), VerifyError::InsufficientPermission)];
            }
            // The read takes its value from these same holders.
            state.framed_read.set(Some((*hv, loc.clone(), framing)));
            vec![]
        }
        // A resource op carries the resource's **boolean**, so at zero permission
        // it would assume or assert facts about a footprint it transferred no
        // share of. Viper also rejects `fold`, `unfold` and `unfolding` at a
        // possibly-zero amount. A `Sub` that yields its value is the first half
        // of an `unfold` or `unfolding`; checking it here reports the amount
        // before a missing predicate. A plain `wildcard` is positive (assumed
        // `0 < w` at creation), but in a function an amount `p` is
        // `0 < p ? wildcard : none`, which may be zero.
        InstKind::Heap(
            HeapInst::Inhale { perm, .. }
            | HeapInst::Exhale { perm, .. }
            | HeapInst::Sub {
                perm,
                yields_value: true,
                ..
            },
        ) => {
            if perm.is_wildcard() {
                return vec![];
            }
            let perm = eval_perm(ctx, state, perm);
            let goal = expr!(ctx, (0 / 1) < r { perm });
            vec![(
                goal,
                VerifyError::SideCondition("permission must be positive"),
            )]
        }
        // Slot ops carry no boolean, so moving zero permission says nothing and
        // is legal — and they carry every gated amount (`b ? 1/1 : 0` is exactly
        // `0` on the `!b` path), so a strict rule here would reject every
        // conditional `acc`. A negative amount would turn a consume into a gain. A
        // wildcard-derived one is positive or `none`, so there is nothing to prove.
        InstKind::Heap(HeapInst::Add { perm, .. } | HeapInst::Sub { perm, .. }) => {
            if state.perm_is_wild(perm) {
                return vec![];
            }
            let perm = eval_perm(ctx, state, perm);
            let zero = expr!(ctx, 0 / 1);
            // Permission must not be negative: not (perm < 0).
            let goal = expr!(ctx, not({ perm } < r { zero }));
            vec![(
                goal,
                VerifyError::SideCondition("permission may be negative"),
            )]
        }
        // A pure expression's own side conditions: a divisor, a map key, a
        // sequence index (shared with the quantifier bodies' checked walk).
        InstKind::Pure(ty, pi) => pure_obligations(ctx, state, ty, pi),
        _ => vec![],
    }
}

#[cfg(test)]
mod e2e;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify::lang::Symbolic;
    use crate::verify::test_support::fresh_ctx;
    use crate::vmir::BinOp;

    #[test]
    fn prove_under_empty_pc_proves_known_goal() {
        let interner = lasso::Rodeo::new();
        let mut ctx = fresh_ctx(&interner);

        let g = ctx.add(Symbolic::Fresh(0));
        let true_ = ctx.add(Symbolic::Lit(Literal::Bool(true)));
        ctx.union(g, true_);
        ctx.egraph.rebuild();

        // Goal already in the `true` eclass → proven under the empty PC.
        assert!(ctx.prove_under_pc(
            g,
            &[],
            Effort::Obligation,
            crate::verify::origin::Obligation::Assert
        ));
    }

    #[test]
    fn prove_unknown_goal_fails() {
        let interner = lasso::Rodeo::new();
        let mut ctx = fresh_ctx(&interner);

        // A free boolean never driven to `true` is not provable.
        let g = ctx.add(Symbolic::Fresh(0));
        assert!(!ctx.prove_under_pc(
            g,
            &[],
            Effort::Obligation,
            crate::verify::origin::Obligation::Assert
        ));
    }

    #[test]
    fn prove_under_false_pc_is_vacuous() {
        let interner = lasso::Rodeo::new();
        let mut ctx = fresh_ctx(&interner);

        // Unprovable goal, but the path is unsatisfiable (`false`).
        let g = ctx.add(Symbolic::Fresh(0));
        let true_ = ctx.add(Symbolic::Lit(Literal::Bool(true)));
        let false_lit = ctx.add(Symbolic::Lit(Literal::Bool(false)));

        assert!(ctx.prove_under_pc(
            g,
            &[(false_lit, Polarity::Positive)],
            Effort::Obligation,
            crate::verify::origin::Obligation::Assert
        ));
        // The vacuous proof must NOT fuse the goal into `true` unconditionally.
        ctx.saturate();
        assert_ne!(ctx.egraph.find(g), ctx.egraph.find(true_));
    }

    #[test]
    fn prove_commits_conditional_implication() {
        let interner = lasso::Rodeo::new();
        let mut ctx = fresh_ctx(&interner);

        let c = ctx.add(Symbolic::Fresh(0));
        let x = ctx.add(Symbolic::Fresh(1));
        let true_ = ctx.add(Symbolic::Lit(Literal::Bool(true)));
        // goal = `c ? true : x` — true under hypothesis `c`, unknown otherwise.
        let goal = ctx.add(Symbolic::Ite([c, true_, x]));

        // Provable under PC `<c>`; commits `c ==> goal` into the live graph.
        assert!(ctx.prove_under_pc(
            goal,
            &[(c, Polarity::Positive)],
            Effort::Obligation,
            crate::verify::origin::Obligation::Assert
        ));

        // Not leaked unconditionally: `c` still unknown ⇒ goal not yet true.
        ctx.saturate();
        assert_ne!(ctx.egraph.find(goal), ctx.egraph.find(true_));

        // Once `c` is established, the goal collapses to `true`.
        ctx.union(c, true_);
        ctx.saturate();
        assert_eq!(ctx.egraph.find(goal), ctx.egraph.find(true_));
    }

    #[test]
    fn const_fold_folds_subtraction() {
        let interner = lasso::Rodeo::new();
        let mut ctx = fresh_ctx(&interner);

        let one = ctx.add(Symbolic::Lit(Literal::Real(num::BigInt::from(1).into())));
        let diff = ctx.add(Symbolic::Binary(BinOp::SubR, [one, one]));
        ctx.egraph.rebuild();

        let zero = ctx.add(Symbolic::Lit(Literal::Real(num::BigInt::from(0).into())));
        assert_eq!(ctx.egraph.find(diff), ctx.egraph.find(zero));
    }

    #[test]
    fn const_fold_folds_ternary() {
        let interner = lasso::Rodeo::new();
        let mut ctx = fresh_ctx(&interner);

        let cond = ctx.add(Symbolic::Lit(Literal::Bool(true)));
        let t = ctx.add(Symbolic::Fresh(0));
        let e = ctx.add(Symbolic::Fresh(1));
        let ite = ctx.add(Symbolic::Ite([cond, t, e]));
        ctx.saturate();

        // `true ? t : e` collapses to the symbolic `t`.
        assert_eq!(ctx.egraph.find(ite), ctx.egraph.find(t));
        assert_ne!(ctx.egraph.find(ite), ctx.egraph.find(e));
    }

    #[test]
    fn rewrite_ite_false_picks_else() {
        let interner = lasso::Rodeo::new();
        let mut ctx = fresh_ctx(&interner);

        let cond = ctx.add(Symbolic::Lit(Literal::Bool(false)));
        let t = ctx.add(Symbolic::Fresh(0));
        let e = ctx.add(Symbolic::Fresh(1));
        let ite = ctx.add(Symbolic::Ite([cond, t, e]));
        ctx.saturate();

        assert_eq!(ctx.egraph.find(ite), ctx.egraph.find(e));
        assert_ne!(ctx.egraph.find(ite), ctx.egraph.find(t));
    }

    #[test]
    fn rewrite_add_zero_int() {
        let interner = lasso::Rodeo::new();
        let mut ctx = fresh_ctx(&interner);

        let x = ctx.add(Symbolic::Fresh(0));
        let zero = ctx.add(Symbolic::Lit(Literal::Int(num::BigInt::from(0))));
        let sum = ctx.add(Symbolic::Binary(BinOp::AddI, [x, zero]));
        ctx.saturate();

        assert_eq!(ctx.egraph.find(sum), ctx.egraph.find(x));
    }

    #[test]
    fn rewrite_add_zero_real_commuted() {
        let interner = lasso::Rodeo::new();
        let mut ctx = fresh_ctx(&interner);

        let x = ctx.add(Symbolic::Fresh(0));
        let zero = ctx.add(Symbolic::Lit(Literal::Real(num::BigInt::from(0).into())));
        // `0 + x` (commuted) must also fold to `x`.
        let sum = ctx.add(Symbolic::Binary(BinOp::AddR, [zero, x]));
        ctx.saturate();

        assert_eq!(ctx.egraph.find(sum), ctx.egraph.find(x));
    }

    #[test]
    fn eq_true_unions_args() {
        let interner = lasso::Rodeo::new();
        let mut ctx = fresh_ctx(&interner);

        let a = ctx.add(Symbolic::Fresh(0));
        let b = ctx.add(Symbolic::Fresh(1));
        let eq = ctx.add(Symbolic::Binary(BinOp::Eq, [a, b]));
        let true_ = ctx.add(Symbolic::Lit(Literal::Bool(true)));
        // `assume a == b` is modelled as unioning the equality with `true`.
        ctx.union(eq, true_);
        ctx.saturate();

        assert_eq!(ctx.egraph.find(a), ctx.egraph.find(b));
    }

    #[test]
    fn eq_unknown_does_not_union() {
        let interner = lasso::Rodeo::new();
        let mut ctx = fresh_ctx(&interner);

        let a = ctx.add(Symbolic::Fresh(0));
        let b = ctx.add(Symbolic::Fresh(1));
        // Build the equality but never prove it true.
        let _eq = ctx.add(Symbolic::Binary(BinOp::Eq, [a, b]));
        ctx.saturate();

        assert_ne!(ctx.egraph.find(a), ctx.egraph.find(b));
    }

    #[test]
    fn eq_true_propagates_through_congruence() {
        let mut interner = lasso::Rodeo::new();
        let f = crate::verify::lang::FuncId(lasso::Key::into_usize(interner.get_or_intern("f")));
        let mut ctx = fresh_ctx(&interner);

        let a = ctx.add(Symbolic::Fresh(0));
        let b = ctx.add(Symbolic::Fresh(1));
        let fa = ctx.add(Symbolic::FuncApp(f, Box::from([]), Box::from([a])));
        let fb = ctx.add(Symbolic::FuncApp(f, Box::from([]), Box::from([b])));
        let eq = ctx.add(Symbolic::Binary(BinOp::Eq, [a, b]));
        let true_ = ctx.add(Symbolic::Lit(Literal::Bool(true)));
        ctx.union(eq, true_);
        ctx.saturate();

        // Unioning the args lets congruence close `f(a) == f(b)`.
        assert_eq!(ctx.egraph.find(fa), ctx.egraph.find(fb));
    }

    #[test]
    fn realcast_folds_int_to_real() {
        // real(2) const-folds to the Real literal 2.
        let interner = lasso::Rodeo::new();
        let mut ctx = fresh_ctx(&interner);
        let two = ctx.add(Symbolic::Lit(Literal::Int(num::BigInt::from(2))));
        let cast = ctx.add(Symbolic::RealCast(two));
        let real_two = ctx.add(Symbolic::Lit(Literal::Real(num::BigInt::from(2).into())));
        ctx.saturate();
        assert_eq!(ctx.egraph.find(cast), ctx.egraph.find(real_two));
    }

    #[test]
    fn rewrite_and_true_collapses() {
        // b && true  =  ite(b, true, false)  =>  b
        let interner = lasso::Rodeo::new();
        let mut ctx = fresh_ctx(&interner);
        let b = ctx.add(Symbolic::Fresh(0));
        let t = ctx.add(Symbolic::Lit(Literal::Bool(true)));
        let f = ctx.add(Symbolic::Lit(Literal::Bool(false)));
        let ite = ctx.add(Symbolic::Ite([b, t, f]));
        ctx.saturate();
        assert_eq!(ctx.egraph.find(ite), ctx.egraph.find(b));
    }

    #[test]
    fn rewrite_and_self_collapses() {
        // b && b  =  ite(b, b, false)  =>  b
        let interner = lasso::Rodeo::new();
        let mut ctx = fresh_ctx(&interner);
        let b = ctx.add(Symbolic::Fresh(0));
        let f = ctx.add(Symbolic::Lit(Literal::Bool(false)));
        let ite = ctx.add(Symbolic::Ite([b, b, f]));
        ctx.saturate();
        assert_eq!(ctx.egraph.find(ite), ctx.egraph.find(b));
    }
}
