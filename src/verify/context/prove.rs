//! The prover: obligation discharge, and driving the per-block scratch e-graph
//! (which lives in `context::scratch`, where only ground mirrors can write it).
//!
//! Split out of `context::mod` — same `VerifyContext`, second `impl` block.
//!
//! `add` and `union` deliberately stay in `mod.rs`: each touches the e-graph and
//! the fixpoint cache (engine state) *and* the scratch (prover state), so the
//! outer type keeps that coordination.

use crate::verify::context::graph_utils::{self, ProbeGraph};
use crate::verify::rewrite::allowances;
use crate::{
    verify::{
        context::{
            VerifyContext,
            scratch::{BlockScratch, ScratchId},
        },
        egraph::{EGraph, FALSE, Id, TRUE},
        lang::Symbolic,
        stats,
    },
    vmir::{Literal, Polarity},
};
use z3::SatResult;

pub(crate) use crate::verify::origin::Obligation;

/// How hard a decomposition's working graph has been run since its last
/// assumption — the escalation ladder [`VerifyContext::prove_by_ite_decomposition`]
/// climbs when its chain stalls, cheapest rung first.
///
/// A link itself only ever needs `Rebuilt`; the rungs above it are bought on the
/// evidence of a stall, so a chain that telescopes cleanly runs no rules at all.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Rung {
    /// Congruence and const-fold only (`EGraph::rebuild`).
    Rebuilt,
    /// Plus the terminating structural reductions (`run_reduce`).
    Reduced,
    /// Plus the full rule set (`run_probe`). Nothing above this.
    Saturated,
}

/// How hard [`VerifyContext::prove_under_pc`] tries before reporting a goal
/// unproven.
///
/// A `false` from the prover is always the conservative answer, so weakening a
/// call can only cost precision, never soundness. What it saves is the price of
/// a failure: an unproven goal is not memoized and climbs the whole ladder, Z3
/// included (twice when the program has quantifiers).
///
/// Ordered from least to most: what fails with one effort also fails with every
/// lower one.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum Effort {
    /// The e-graph tiers only, no Z3. For a question that is expected to fail
    /// often and whose `false` leads to a sound fallback (a cheaper path that
    /// was only an optimization, or a slower but more general one).
    Probe,
    /// The e-graph tiers, then Z3 **without the program's quantifiers** only: no
    /// retry with them in, and a goal that reaches a quantifier is not asked.
    /// For a question whose `false` leads to a fallback that is sound but leaves
    /// a less precise state than the proof would (so a plain probe loses
    /// completeness downstream), where the quantified retry is the query that
    /// runs to `unknown` at full rlimit.
    QuantifierFree,
    /// Every tier, Z3 last. For a goal whose failure is a verification error,
    /// or whose fallback is not known to recover what Z3 could prove.
    Obligation,
}

/// What the e-graph tiers made of a goal within one allowance of instance terms.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Attempt {
    Proven,
    /// Not proven, but instances are waiting that were too deep.
    Deeper,
    /// Not proven, and there is nothing left to derive at a greater depth.
    Stuck,
}

impl Attempt {
    fn unproven(deeper: bool) -> Self {
        if deeper {
            Attempt::Deeper
        } else {
            Attempt::Stuck
        }
    }

    /// A `false` of a tier that ran on `graph`.
    fn unproven_on(graph: &EGraph) -> Self {
        Self::unproven(graph.can_deepen())
    }
}

impl<'a> VerifyContext<'a> {
    /// Whether we are inside a method block's **body** walk (the join phase runs
    /// outside one — its cube's reach boolean is materialized *by* the join).
    pub(crate) fn in_block(&self) -> bool {
        self.in_block
    }

    /// The current block's control cube, as live ids. Empty outside a block body.
    pub(crate) fn current_cube(&self) -> &[(Id, Polarity)] {
        &self.current_cube
    }

    /// Prove `pc ⇒ goal` against the live e-graph, escalating through named
    /// tiers (cheapest first) and **memoizing** the result. In execution order,
    /// each named by the stat it bumps:
    ///
    /// 1. `inconsistent` — the graph holds `true == false`, so everything is
    ///    vacuously provable. Two `find`s, hence first: it is both the cheapest
    ///    verdict and the one that makes all further work pointless.
    /// 2. `dead_block` — the current block's control cube is unsatisfiable
    ///    (`pc ⇒ false`), decided once when its scratch was built.
    /// 3. `goal_true` — the goal is *unconditionally* true, so the implication
    ///    holds whatever the pc is. Checked before the implication chain is
    ///    built, because building it allocates nodes and const-folding
    ///    obligations (`0 < 1/1`) are the bulk of the stream.
    /// 4. `memo` — the implication itself is already `true` (a prior identical
    ///    obligation merged it, or it is trivial), or sits in `proven_imps`.
    /// 5. `saturate` — saturate the live graph (only **unconditional** facts
    ///    live there) and re-check. No clone.
    /// 6. `probe` — the only tier that clones: the block scratch, or (functions
    ///    and resources, which have no CFG) a ground clone with the path condition
    ///    assumed and saturated.
    /// 7. `ite_decompose` — non-forking `ite`-goal decomposition on that probe,
    ///    see [`Self::prove_by_ite_decomposition`]. The last resort: there is
    ///    **no case split**, so a goal needing genuine reasoning-by-cases over
    ///    an opaque condition is reported unproven.
    ///
    /// In a block these last two are **one** step rather than two: the pc is not
    /// assumed by a loop of its own, it is handed to the decomposition *as* the
    /// implication and telescoped there — see [`Self::prove_via_scratch`].
    ///
    /// Tiers 5 to 7 are tried within one allowance of instance terms after the other
    /// ([`allowances`]), all of them before the next, because a deeper graph can be
    /// exponentially larger and most goals need a shallow one ([`Self::prove_at`]).
    /// Between two attempts Z3 is asked too, on the graph as it is and without the
    /// program's quantifiers ([`Effort::QuantifierFree`]), unless the goal reaches
    /// one. A goal that fails everywhere is left with the deepest graph, for Z3 to
    /// see in full.
    ///
    /// On success the implication is merged with `true` in the live graph so the
    /// next identical obligation hits `memo`. (Tiers 1–5 already have it merged.)
    ///
    /// A PC literal that already folds to the opposite boolean means the path is
    /// unsatisfiable, so the goal holds vacuously and we short-circuit — which also
    /// keeps the union below from making the whole graph contradictory.
    ///
    /// `effort` says whether the last rung, Z3, may run (see [`Effort`]).
    pub(crate) fn prove_under_pc(
        &mut self,
        goal: Id,
        pc_lits: &[(Id, Polarity)],
        effort: Effort,
        obligation: Obligation,
    ) -> bool {
        stats::bump(|s| s.prove_calls += 1);
        // Inconsistent: the held facts are contradictory (e.g. a field location
        // holds > 1/1 permission), so every goal is vacuously provable. Two
        // `find`s — cheaper than building anything, hence first.
        if self.is_inconsistent() {
            stats::bump(|s| s.prove_inconsistent += 1);
            return true;
        }
        // Dead block: the block's control cube is unsatisfiable, so nothing in it
        // is reachable and all its obligations hold vacuously. Decided once, when
        // the scratch was built, instead of rediscovered per obligation.
        if self.block_dead {
            stats::bump(|s| s.prove_dead_block += 1);
            return true;
        }
        let true_ = expr!(self, true);
        // `goal_true`: unconditionally true, checked before the implication chain
        // is built (see the tier list above).
        if self.egraph.find(goal) == self.egraph.find(true_) {
            stats::bump(|s| s.prove_goal_true += 1);
            return true;
        }
        // Asked before the implication is built: a refuted goal leaves no node
        // behind and runs no rules.
        if effort != Effort::Obligation && self.refuted_in_block(goal, pc_lits) {
            stats::bump(|s| s.prove_refuted += 1);
            return false;
        }
        let imp = self.implication(goal, pc_lits.iter().rev().copied());

        // `memo`: already true (memoized / trivial). Under `oob_memo` a proven
        // *conditional* obligation lives in `proven_imps` rather than the `true`
        // class, so consult it too.
        if self.egraph.find(imp) == self.egraph.find(true_)
            || (self.config.prover.oob_memo && self.proven_imps.contains(&self.egraph.find(imp)))
        {
            stats::bump(|s| s.prove_memo += 1);
            return true;
        }

        let mut proven = false;
        for size in allowances(self.egraph.instance_allowance()) {
            match self.prove_at(size, goal, imp, pc_lits) {
                Attempt::Proven => {
                    proven = true;
                    break;
                }
                Attempt::Stuck => break,
                Attempt::Deeper => {
                    if effort != Effort::Obligation && self.refuted_in_block(goal, pc_lits) {
                        break;
                    }
                    // Before paying for a deeper graph: many goals need no more
                    // instances, only reasoning the rules lack (arithmetic, cases).
                    // Without the program's quantifiers, whose retry is the query
                    // that runs to `unknown` at the full rlimit.
                    if effort != Effort::Probe
                        && !self.egraph.reaches_forall(goal)
                        && self.prove_by_z3(goal, pc_lits, Effort::QuantifierFree, obligation)
                    {
                        stats::bump(|s| s.prove_z3_early += 1);
                        proven = true;
                        break;
                    }
                }
            }
        }
        if !proven {
            // The scratch is saturated now, so it may refute what it did not when
            // asked above.
            if effort != Effort::Obligation && self.refuted_in_block(goal, pc_lits) {
                stats::bump(|s| s.prove_refuted += 1);
                return false;
            }
            // Z3 is the last rung: it runs on ground plus the cube, never on the
            // scratch (translation.typ, "Inputs"), and on the deepest ground.
            proven = self.prove_by_z3(goal, pc_lits, effort, obligation);
        }
        if proven && !self.is_inconsistent() && !(self.egraph.find(imp) == self.egraph.find(true_))
        {
            // Export under the **full** path condition. `pc_lits` is only the
            // instruction's delta; the block's cube is ambient — assumed by the
            // scratch, absent from `imp`. Recording `imp` would publish a verdict
            // that only holds under the cube as if it held under the delta alone,
            // and for an empty delta that is the bare goal: a dead arm's
            // `assert false` merged `false` with `true` in ground and poisoned
            // every later block. Guarded by the cube it is exactly the fact the
            // arm licenses (`¬b ⇒ false`), true even where the cube is unsat.
            let cube = std::mem::take(&mut self.current_cube);
            let (full_imp, full_empty) = if !self.in_block || cube.is_empty() {
                (imp, pc_lits.is_empty())
            } else {
                let lits: Vec<_> = cube.iter().chain(pc_lits).rev().copied().collect();
                (self.implication(goal, lits.into_iter()), false)
            };
            self.current_cube = cube;
            self.record_proven(full_imp, true_, full_empty);
        }
        proven
    }

    /// The e-graph tiers of [`Self::prove_under_pc`] that run rules, with
    /// instances building `size` terms ([`Self::saturate_within`]). `imp` is `pc ⇒ goal` as a ground term.
    fn prove_at(&mut self, size: usize, goal: Id, imp: Id, pc_lits: &[(Id, Polarity)]) -> Attempt {
        // `saturate`: saturate the live graph and re-check (no clone). Saturation
        // can also expose a contradiction, so re-check inconsistency too.
        self.saturate_within(size);
        if self.is_inconsistent() || self.egraph.truth(imp) == Some(true) {
            stats::bump(|s| s.prove_saturate += 1);
            return Attempt::Proven;
        }

        // Inside a method block, discharge `probe`-tier proving against the per-block scratch
        // graph (reused across the block's obligations) instead of cloning ground
        // per obligation: it is warm, cube-assumed and kept in sync with ground, and
        // its `tr` imports any ground operand it is missing.
        //
        // Functions/resources have no CFG — a whole-body scratch would just equal
        // ground — so they keep the per-obligation clone path below.
        if self.in_block {
            return match self.prove_via_scratch(size, goal, pc_lits) {
                Attempt::Stuck => Attempt::unproven(
                    !self.is_saturated() || self.block_scratch().needs_saturate(usize::MAX),
                ),
                attempt => attempt,
            };
        }

        // Tier 3 shortcut: if every PC literal already carries its required polarity
        // in the just-saturated live graph, assuming the PC adds nothing — skip
        // straight to the `ite_decompose` tier. Only functions/resources reach
        // here, and their `saturate` tier always ran the full rule set, so the premise
        // (the live graph is saturated within `size`) holds.
        if pc_lits
            .iter()
            .all(|(id, pol)| self.egraph.truth(*id) == Some(*pol == Polarity::Positive))
        {
            let probe = ProbeGraph::clone_of(&self.egraph);
            return self.prove_by_ite_decomposition(size, probe, goal, Rung::Saturated, false);
        }

        // Tier 3: clone, assume the path condition, saturate the clone, check.
        let mut probe = ProbeGraph::clone_of(&self.egraph);
        stats::bump(|s| s.prove_probe += 1);
        for (id, pol) in pc_lits {
            let want_true = matches!(pol, Polarity::Positive);
            if probe.truth(*id) == Some(!want_true) {
                // PC literal contradicts its required polarity → off-path,
                // so `pc ⇒ goal` is vacuously true.
                return Attempt::Proven;
            }
            probe.union(*id, if want_true { TRUE } else { FALSE });
        }
        graph_utils::run_probe(&mut probe, size, Some(goal));
        if probe.truth(goal) == Some(true) {
            return Attempt::Proven;
        }
        // Then the non-forking ite-goal decomposition.
        self.prove_by_ite_decomposition(size, probe, goal, Rung::Saturated, false)
    }

    /// Whether the block scratch already settles `pc ⇒ goal` negatively: `goal`
    /// folds to `false` there and every literal of `pc` to its required polarity.
    /// The implication then holds only if the block is unreachable, which is a
    /// question about the block and not about this goal.
    ///
    /// The typical asker is a positivity proof over a drained or conditional
    /// chunk: in the arm `tag == 0`, a chunk held where `tag == 1` contributes `0`
    /// under `¬(tag == 1)`, so `0 < 0` is asked under a literal the cube implies.
    /// An N-variant enum asks it N-1 times per fold.
    ///
    /// A `false` for such a goal loses nothing a caller with a fallback needs: if
    /// the block is reachable it is the right answer, and if it is not (and only
    /// Z3 can tell), every later obligation in it is still proven from the
    /// contradiction. An [`Effort::Obligation`] has no fallback, so it must not
    /// stop here.
    ///
    /// No rule is run and no scratch is built: `false` when there is none yet.
    fn refuted_in_block(&mut self, goal: Id, pc_lits: &[(Id, Polarity)]) -> bool {
        if !self.in_block {
            return false;
        }
        let Some(sc) = self.scratch.as_mut() else {
            return false;
        };
        let mut folds_to = |id: Id, want: bool| {
            let id = sc.import(&self.egraph, id);
            sc.known(id) == Some(Literal::Bool(want))
        };
        folds_to(goal, false)
            && pc_lits
                .iter()
                .all(|(id, pol)| folds_to(*id, matches!(pol, Polarity::Positive)))
    }

    /// Enter a method block: record its control cube (shared pc of all its
    /// insts). A scratch kept by [`Self::end_block_keeping_scratch`] is inherited
    /// when this cube implies the cube it assumed ([`BlockScratch::serves`]):
    /// it is refined with the extra literals and moved here, so no later block
    /// can receive it. Otherwise it is dropped (a sibling's cube contradicts it,
    /// a join's is weaker), and the scratch is built lazily, on the block's first
    /// `probe`-tier obligation — most blocks never reach the `probe` tier, and
    /// building at entry measured 1.8x slower on `structs_enums`.
    pub(crate) fn begin_block(&mut self, cube: Vec<(Id, Polarity)>) {
        self.block_dead = false;
        self.scratch = match self.scratch.take() {
            Some(sc) if sc.serves(&cube) => {
                let sc = sc.refine(&self.egraph, &cube);
                // As at a build: an inherited scratch that contradicts the new cube
                // decides the block dead once, for every obligation in it.
                self.block_dead = sc.is_inconsistent();
                stats::bump(|s| s.block_scratch_inherits += 1);
                Some(sc)
            }
            _ => None,
        };
        self.current_cube = cube;
        self.in_block = true;
    }

    /// Leave the block walk (after the last block, or before a non-block walk):
    /// discard the scratch and clear block state.
    pub(crate) fn end_block(&mut self) {
        self.end_block_keeping_scratch();
        self.scratch = None;
    }

    /// Leave a block body but keep its scratch for the next block, whose only
    /// predecessor it is: [`Self::begin_block`] inherits it if the next cube
    /// implies it. The scratch stays mirrored through the next block's join phase,
    /// so it sees that phase's ground facts. Out of a block it is never read
    /// (every reader is gated on `in_block`), and `block_dead`, a fact about the
    /// scratch's cube, is cleared so the join phase cannot consult it.
    pub(crate) fn end_block_keeping_scratch(&mut self) {
        self.current_cube.clear();
        self.in_block = false;
        self.block_dead = false;
    }

    /// Build the block scratch if absent: clone ground, assume the block cube.
    pub(super) fn ensure_scratch(&mut self) {
        if self.scratch.is_some() {
            return;
        }
        let t_clone = std::time::Instant::now();
        let sc = BlockScratch::build(&self.egraph, &self.current_cube);
        // `pc ⇒ false`, in its cheap *assume* form: the cube literals are already
        // merged with their polarities, so a contradiction among them has surfaced
        // as `true == false`. Recording it here decides the block's reachability
        // once; every later obligation short-circuits at the top of
        // `prove_under_pc`. (The implication form would be strictly weaker —
        // const-fold does not collapse the `ite` chain of an unsatisfiable pc.)
        self.block_dead = sc.is_inconsistent();
        if std::env::var_os("HELIUM_TRACE_SCRATCH").is_some() {
            eprintln!(
                "[scratch-build] ground {}n/{}c ids {} cube {} | clone+union+rebuild {:?}",
                self.egraph.len(),
                self.egraph.number_of_classes(),
                sc.watermark(),
                self.current_cube.len(),
                t_clone.elapsed(),
            );
        }
        self.scratch = Some(sc);
        stats::bump(|s| s.graph_timing.0.scratch_clone += t_clone.elapsed().as_secs_f64());
        stats::bump(|s| s.block_scratch_clones += 1);
    }

    /// Saturate the block scratch under the full rule set within `size`, unless it is.
    /// Counted separately from the live/probe saturations.
    pub(super) fn saturate_scratch(&mut self, size: usize) {
        if let Some(sc) = self.scratch.as_mut().filter(|s| s.needs_saturate(size)) {
            sc.saturate(size);
        }
    }

    /// Run only the terminating structural reductions on the block scratch — the
    /// scratch counterpart of [`Self::reduce`], and what **framing** needs: address
    /// matching wants snapshot towers collapsed, not the full rule set. Keeping this
    /// separate from [`Self::saturate_scratch`] is what stops every heap lookup from
    /// paying a full saturation (the in-block equivalent of ground's cheap `reduce`).
    pub(super) fn reduce_scratch(&mut self) {
        if let Some(sc) = self.scratch.as_mut().filter(|s| s.needs_reduce()) {
            sc.reduce();
        }
    }

    /// The `probe` tier against the per-block scratch. The scratch already has the block
    /// cube assumed and saturated, so an obligation whose pc is fully implied by
    /// the cube is discharged with no per-obligation clone (a "free hit").
    /// Obligations carrying extra pc literals (a perm-`Select` branch condition)
    /// clone the *warm* scratch and hand `pc ⇒ goal` — the extra literals only — to
    /// [`Self::prove_by_ite_decomposition`], which assumes them by telescoping the
    /// chain. Assuming them here in a loop and saturating would be the same work
    /// with a full saturation where a reduce per literal does.
    pub(super) fn prove_via_scratch(
        &mut self,
        size: usize,
        goal: Id,
        pc_lits: &[(Id, Polarity)],
    ) -> Attempt {
        // Ground size at the moment the `probe` tier is reached, before the scratch is built or
        // touched — paired below with the scratch size the obligation actually
        // reasons over (`HELIUM_TRACE_SCRATCH`).
        let trace = std::env::var_os("HELIUM_TRACE_SCRATCH").is_some();
        let g0 = if trace {
            super::graph_sizes(&self.egraph)
        } else {
            (0, 0, 0)
        };
        let fresh = self.scratch.is_none();
        self.ensure_scratch();
        // Building the scratch is what decides `pc ⇒ false`; if the cube is
        // unsatisfiable there is nothing to translate or run.
        if self.block_dead {
            return Attempt::Proven;
        }
        // Translate goal + pc into scratch space first: `import` may copy ground
        // operands (a lazy/structural ground surfaces rule-canonical leaders),
        // which dirties the scratch — so import before the saturation below.
        let sc = self.scratch.as_mut().expect("scratch live");
        let tg = sc.import(&self.egraph, goal);
        let tpc: Vec<(ScratchId, Polarity)> = pc_lits
            .iter()
            .map(|(id, p)| (sc.import(&self.egraph, *id), *p))
            .collect();
        // Tier the scratch the way the ground path is tiered: try the cheap
        // reductions first and saturate only if the goal is still open. Saturating
        // unconditionally is what made the scratch expensive — with the block cube
        // assumed outright, the cube's `ite` guards collapse and no longer throttle
        // function-unfold / axiom-trigger / forall cascades, so a full run can grow
        // the graph 20-30× for a goal the reductions already close.
        self.reduce_scratch();
        {
            let sc = self.block_scratch();
            // A cube that only contradicts once reduced still kills the block, and
            // latching it here spares every later obligation the same discovery.
            if sc.is_inconsistent() {
                self.block_dead = true;
                return Attempt::Proven;
            }
            if sc.is_true(tg) {
                stats::bump(|s| s.block_scratch_freehits += 1);
                if trace {
                    self.trace_probe(g0, fresh, "reduce");
                }
                return Attempt::Proven;
            }
        }
        self.saturate_scratch(size);
        if trace {
            self.trace_probe(g0, fresh, "saturate");
        }

        // A contradictory cube (or a mirrored union that conflicts under it)
        // makes every goal vacuously provable — and kills the rest of the block.
        if self.block_scratch().is_inconsistent() {
            self.block_dead = true;
            return Attempt::Proven;
        }
        let sc = self.block_scratch();
        if sc.is_true(tg) {
            stats::bump(|s| s.block_scratch_freehits += 1);
            return Attempt::Proven;
        }
        let all_sat = tpc
            .iter()
            .all(|(tid, pol)| sc.known(*tid) == Some(Literal::Bool(*pol == Polarity::Positive)));
        // Nothing below can prove a goal that is `false` under a pc the cube
        // implies (see [`Self::refuted_in_block`]), so spare the clones.
        let refuting = sc.known(tg) == Some(Literal::Bool(false));
        if all_sat && refuting {
            return Attempt::Stuck;
        }

        // Free hit: the cube already implies the pc — no extra assumption needed,
        // go straight to the goal-structural decomposition on the warm scratch.
        if all_sat {
            stats::bump(|s| s.block_scratch_freehits += 1);
            let probe = sc.detached_clone();
            return self.prove_by_ite_decomposition(
                size,
                probe,
                tg.in_clone(),
                Rung::Saturated,
                false,
            );
        }

        // Off-path: a literal that already folds against its required polarity
        // makes `pc ⇒ goal` vacuously true. O(k) folds, no allocation — kept ahead
        // of the chain below, which would only reach that literal after
        // telescoping the ones outside it.
        if tpc
            .iter()
            .any(|(tid, pol)| sc.known(*tid) == Some(Literal::Bool(*pol == Polarity::Negative)))
        {
            return Attempt::Proven;
        }

        // Extra literals: rather than assume them and saturate, hand the
        // *implication* to the decomposition and let it telescope them — that is
        // the same work, one reduce per literal instead of one saturation for the
        // batch, and it shares the machinery that already had to handle a guarded
        // goal. The chain is built exactly as `VerifyContext::implication` builds
        // the ground one, but in a clone of the scratch (same ids, hence `in_clone`), so
        // the nodes die with the clone;
        // `prove_under_pc` still memoizes the ground `imp`.
        let mut probe = sc.detached_clone();
        let mut imp = tg.in_clone();
        for (tid, pol) in tpc.iter().rev() {
            let id = tid.in_clone();
            imp = match pol {
                Polarity::Positive => probe.add(Symbolic::Ite([id, imp, TRUE])),
                Polarity::Negative => probe.add(Symbolic::Ite([id, TRUE, imp])),
            };
        }
        probe.rebuild();
        // The scratch arrives saturated and the chain assumes nothing until its
        // first pick, so no saturation is owed up front.
        self.prove_by_ite_decomposition(size, probe, imp, Rung::Saturated, refuting)
    }

    /// Persist a proven obligation so future identical ones hit the `memo` tier.
    ///
    /// Default (and always for an **empty-pc** goal, where `imp == goal`): union
    /// `imp` with `true`. That path is *productive* — a proven `Eq`/discriminator
    /// goal must collapse its argument classes via `eq-true-union` /
    /// `contra-congruence`.
    ///
    /// Under `oob_memo`, a **conditional** obligation (`imp` is an
    /// `ite(pc.., goal, true)` chain) is instead recorded out of band: unioning it
    /// drags the whole chain permanently into the `true` class (the measured #1
    /// growth driver) when the verdict alone is what the memo needs. The cost is
    /// losing auto-propagation of `goal` once its pc lands unconditionally.
    fn record_proven(&mut self, imp: Id, true_: Id, pc_empty: bool) {
        if self.config.prover.oob_memo && !pc_empty {
            let canon = self.egraph.find(imp);
            self.proven_imps.insert(canon);
        } else {
            self.union(imp, true_);
            self.egraph.rebuild();
        }
    }

    /// Tier 3.5 — **non-forking `ite`-goal decomposition**. When the goal's
    /// class holds an `ite` with a *`true` constant arm*, that arm's world is
    /// already discharged, so the goal reduces to proving the **other** arm
    /// under the corresponding condition polarity — **one** probe, never a fork:
    ///
    /// - `ite(c, true, e)  ⟸  e` proven under `¬c`
    /// - `ite(c, e, true)  ⟸  e` proven under `c`   (this is `c ⟹ e`, i.e. a
    ///   guarded fact / implication under a branch)
    ///
    /// This *assumes* the one condition and re-saturates the single surviving arm —
    /// half of a case split, with the condition read off the goal rather than
    /// searched — and unlike a split it never forks, so one arm must already be
    /// discharged. It then loops on the surviving arm, so a nested guard chain
    /// `c₁ ⟹ c₂ ⟹ … ⟹ φ` telescopes one assumption per iteration.
    ///
    /// The `false`-constant shapes fall out of the same loop: `ite(c, false, true)`
    /// leaves `false` as the surviving arm under `c`, which is discharged exactly
    /// when assuming `c` **refutes itself** — checked here as the graph turning
    /// inconsistent. That is weaker than asking saturation to derive `¬c` outright,
    /// and it is how a negated goal (`!(x == 0)` under `0 < x`, the spelling Prusti
    /// emits for MIR asserts) reaches its path-condition contradiction.
    ///
    /// Its dual `ite(c, true, false)` is `c` itself and is never a term of its own
    /// (the e-graph's constructors simplify it), so there is no node to read the
    /// assumption off. It ends the chain of a path condition whose last literal is
    /// `¬c` when the question is whether the path is contradictory. The caller says
    /// so with `refuting`, and a goal class without a candidate is then refuted as
    /// it stands: assumed false, with `false` left to prove.
    ///
    /// Terminates without a depth cap: each iteration assumes one
    /// *previously-unknown* condition and the e-graph has finitely many, which the
    /// `assumed` set makes explicit. `prover.ite_decompose = false` disables it.
    ///
    /// **Cost model.** A link only needs the *terminating* reductions: assuming
    /// `cᵢ` const-folds the `ite` and the next link is the surviving arm's own
    /// class, so the loop runs [`graph_utils::run_reduce`] per pick and escalates to a
    /// full [`graph_utils::run_probe`] only when the chain **stalls** — no candidate in
    /// the goal class. That is where rules are genuinely needed: a guarded fact
    /// that reaches the goal class through an axiom or a quantifier instantiation,
    /// or an arm whose `true` only shows after saturation. Saturations are then
    /// bounded by *stalls*, not by picks (one, for a chain that telescopes
    /// cleanly), where the previous shape paid one per pick.
    ///
    /// `entry` says how hard `work` has already been run; every assumption drops
    /// it back to [`Rung::Rebuilt`], since a union invalidates the fixpoint. It is
    /// taken by value because the assumptions stay in it: the one graph is
    /// threaded across the chain, so its ids stay stable and `assumed` (a set of
    /// condition classes) is a sound progress guard.
    fn prove_by_ite_decomposition(
        &mut self,
        size: usize,
        mut work: ProbeGraph,
        goal: Id,
        entry: Rung,
        refuting: bool,
    ) -> Attempt {
        if !self.config.prover.ite_decompose {
            return Attempt::unproven_on(&work);
        }
        let mut goal = goal;
        let mut rung = entry;
        let mut assumed: crate::dhash::HashSet<Id> = crate::dhash::HashSet::default();
        loop {
            // The assumptions accumulated along this chain are contradictory, so
            // the surviving arm is unreachable and the goal holds vacuously. This
            // is what closes the `ite(c, false, true)` shape — `¬c` need not be
            // *derivable*, it is enough that assuming `c` refutes itself, which is
            // strictly weaker than asking saturation to produce `¬c` outright.
            if work.is_inconsistent() {
                stats::bump(|s| s.prove_ite_decompose += 1);
                return Attempt::Proven;
            }
            let g = work.find(goal);
            if work.truth(g) == Some(true) {
                stats::bump(|s| s.prove_ite_decompose += 1);
                return Attempt::Proven;
            }
            // Pick a `true`-constant-arm ite: the surviving arm is the *other*
            // branch, to be proven under the condition that reaches it.
            //
            // A class routinely holds several such nodes, and picking the wrong
            // one dead-ends the chain — the class of `!(0 < d)` under a negated
            // branch guard holds both `ite(c, true, self)`, whose surviving arm is
            // the goal class itself, and the useful `ite(c', goal', true)`. So
            // candidates that cannot make progress are skipped rather than taken
            // and abandoned: a surviving arm equal to the current goal is a no-op,
            // and a condition already fixed on this chain would re-saturate an
            // identical graph. Within what is left, the positive implication
            // `c ⟹ e` (the as-written direction) is preferred over its negated
            // dual.
            let usable =
                |work: &EGraph, assumed: &crate::dhash::HashSet<Id>, cond: Id, branch: Id| {
                    work.find(branch) != g && !assumed.contains(&work.find(cond))
                };
            let mut plan: Option<(Id, bool, Id)> = None;
            for [c, x, y] in work.ites(g) {
                // ite(c, e, true) ⟸ e under c
                if work.truth(y) == Some(true) && usable(&work, &assumed, c, x) {
                    plan = Some((c, true, x));
                    break;
                }
                // ite(c, true, e) ⟸ e under ¬c — the negated dual, taken only if
                // no positive candidate in this class works out.
                if work.truth(x) == Some(true) && usable(&work, &assumed, c, y) && plan.is_none() {
                    plan = Some((c, false, y));
                }
            }
            if plan.is_none()
                && refuting
                && work.truth(g).is_none()
                && usable(&work, &assumed, g, FALSE)
            {
                plan = Some((g, false, FALSE));
            }
            let Some((cond, want, branch)) = plan else {
                // Stalled: no usable candidate in the goal class. Escalate one
                // rung and retry — the missing link may be one the reductions
                // collapse, or one only the full rule set produces (a guarded fact
                // carried in by an axiom or a quantifier instantiation). Rules are
                // spent here, on evidence that the cheap rung was not enough, and
                // never on a link that did not need them.
                match rung {
                    Rung::Rebuilt => {
                        graph_utils::run_reduce(&mut work);
                        rung = Rung::Reduced;
                    }
                    Rung::Reduced => {
                        graph_utils::run_probe(&mut work, size, Some(goal));
                        rung = Rung::Saturated;
                    }
                    Rung::Saturated => return Attempt::unproven_on(&work),
                }
                continue;
            };
            // If the condition already can't take `want`, the constant-`true`
            // arm is the only reachable one — the goal holds outright.
            if work.truth(cond) == Some(!want) {
                stats::bump(|s| s.prove_ite_decompose += 1);
                return Attempt::Proven;
            }
            // Progress guard: assuming a condition already assumed on this chain
            // would re-saturate an identical graph — give up instead of looping.
            if !assumed.insert(work.find(cond)) {
                return Attempt::unproven_on(&work);
            }
            work.union(cond, if want { TRUE } else { FALSE });
            // A rebuild is the whole cost of a link: it folds an `ite` whose
            // condition is known to the arm taken, up through its parents, and the
            // next pick is a scan of the surviving arm's own class. Anything more
            // is bought at the stall above, not here.
            work.rebuild();
            rung = Rung::Rebuilt;
            goal = branch;
        }
    }

    fn prove_by_z3(
        &mut self,
        goal: Id,
        pc_lits: &[(Id, Polarity)],
        effort: Effort,
        obligation: Obligation,
    ) -> bool {
        if !self.config.z3.enabled {
            return false;
        }
        if effort == Effort::Probe {
            stats::bump(|s| s.prove_z3_skipped += 1);
            return false;
        }
        let t_build = std::time::Instant::now();
        let solve_before = stats::with_stats(|s| s.z3_timing.0.solve);
        let logging = crate::verify::z3::log::enabled();
        let rlimit_before = logging.then(|| self.z3_rlimit_count()).flatten();

        // A goal that reaches a quantifier needs the program's quantifiers, so
        // it skips the try without them. One walk over the goal's terms.
        let needs_foralls = self.egraph.reaches_forall(goal);
        if effort == Effort::QuantifierFree && needs_foralls {
            stats::bump(|s| s.prove_z3_skipped += 1);
            return false;
        }
        crate::verify::z3::sync_facts(self);

        // The block's cube is ambient (assumed by the scratch, not in `pc_lits`),
        // so it has to be added here for its guarded facts to apply.
        let pc: Vec<_> = self.current_cube().iter().chain(pc_lits).copied().collect();

        // Only successes are memoized in the graph, so a failed query comes back
        // unchanged: a residue asked once per demand leaf, a value read once per
        // holder. Z3 answers it the same way on the same facts.
        //
        // Without program quantifiers an obligation has nothing to retry with, so
        // it asks no more than a quantifier-free query does.
        let effort = if crate::verify::z3::has_program_foralls(self) {
            effort
        } else {
            Effort::QuantifierFree
        };
        let query_key = self.z3_query_key(goal, &pc);
        let failed = self.z3translator.failed_before(&query_key);
        if failed.is_some_and(|tried| tried >= effort) {
            stats::bump(|s| s.z3_timing.0.failed_memo_hits += 1);
            return false;
        }

        let goal_z3 = crate::verify::z3::build_goal(self, goal);
        let pc_cond = crate::verify::z3::build_pc(self, &pc);

        let query = [pc_cond, vec![!goal_z3]].concat();

        stats::bump(|s| s.z3_timing.0.build += t_build.elapsed().as_secs_f64());

        // First without the program's quantifiers, then, if that fails, once
        // more with them on a throwaway solver: without them a model
        // is no counterexample, and a quantifier that loops costs only this
        // query. The first try is skipped if it failed on these facts already.
        let has_retry = effort == Effort::Obligation;
        let first = (!needs_foralls && failed.is_none()).then(|| self.check_z3(&query));
        let res = match first {
            Some(SatResult::Unsat) => SatResult::Unsat,
            _ if has_retry => {
                stats::bump(|s| s.z3_timing.0.retries += u64::from(!needs_foralls));
                let t_retry = std::time::Instant::now();
                let live = crate::verify::z3::fork_solver(self);
                crate::verify::z3::assert_program_foralls(self);
                // The solver is this query's alone, so the path condition and the
                // negated goal are asserted rather than assumed: Z3 simplifies
                // with an assertion before it instantiates, where an assumption
                // leaves it instantiating a multi-pattern over every pair of
                // terms (`insert_sorted`'s sortedness: 30k instances).
                for fact in &query {
                    crate::verify::z3::assert_fact(&self.z3translator.solver, fact);
                }
                stats::bump(|s| s.z3_timing.0.build += t_retry.elapsed().as_secs_f64());
                let res = self.check_z3(&[]);
                self.z3translator.solver = live;
                res
            }
            Some(res) => res,
            None => self.check_z3(&query),
        };
        // Attribute the query to its origin (`verify::origin`): which unit,
        // construct and obligation sent it, what Z3 answered, at what cost.
        let key = crate::verify::origin::key(obligation);
        let retried = !needs_foralls && first != Some(SatResult::Unsat) && has_retry;
        let total_secs = t_build.elapsed().as_secs_f64();
        stats::bump(|s| {
            s.z3_by_origin
                .0
                .entry(key)
                .or_default()
                .record(res, retried, total_secs)
        });
        if logging {
            // `check_z3` adds each check's time to the stats sink, so the
            // query's solve time is what the sink grew by.
            let solve_secs = stats::with_stats(|s| s.z3_timing.0.solve) - solve_before;
            let rlimit_used = rlimit_delta(rlimit_before, self.z3_rlimit_count());
            crate::verify::z3::log::log_query(
                self,
                goal,
                &pc,
                crate::verify::z3::log::Outcome {
                    obligation,
                    verdict: res,
                    needs_foralls,
                    retried,
                    build_secs: total_secs - solve_secs,
                    solve_secs,
                    rlimit_used,
                },
            );
        }
        if res != SatResult::Unsat {
            self.z3translator.record_failed(query_key, effort);
        }
        res == SatResult::Unsat
    }

    /// Z3's running `rlimit count`. It keeps counting over all solvers of the
    /// thread's Z3 context, so a query's cost is the difference around it
    /// ([`rlimit_delta`]).
    fn z3_rlimit_count(&self) -> Option<z3::StatisticsValue> {
        self.z3translator
            .solver
            .get_statistics()
            .value("rlimit count")
    }

    /// A Z3 query by canonical class: its goal, and its path condition sorted
    /// and deduplicated (the same literals in another order ask the same).
    fn z3_query_key(&self, goal: Id, pc: &[(Id, Polarity)]) -> crate::verify::z3::QueryKey {
        let mut lits: Vec<_> = pc
            .iter()
            .map(|(id, pol)| (self.egraph.find(*id), *pol))
            .collect();
        lits.sort_unstable_by_key(|(id, pol)| (*id, matches!(pol, Polarity::Positive)));
        lits.dedup();
        (self.egraph.find(goal), lits.into_boxed_slice())
    }

    /// One `check_assumptions` of `query` on the context's solver, counted in
    /// `z3_timing`.
    fn check_z3(&mut self, query: &[z3::ast::Bool]) -> SatResult {
        let t_solve = std::time::Instant::now();
        let res = self.z3translator.solver.check_assumptions(query);
        stats::bump(|s| {
            s.z3_timing.0.solve += t_solve.elapsed().as_secs_f64();
            s.z3_timing.0.calls += 1;
            s.z3_timing.0.facts += query.len() as u64;
            match res {
                SatResult::Unsat => s.z3_timing.0.unsat += 1,
                SatResult::Sat => s.z3_timing.0.sat += 1,
                SatResult::Unknown => s.z3_timing.0.unknown += 1,
            }
        });
        res
    }

    /// Which held chunk addresses coincide with `addr` in the **block scratch** —
    /// the graph that already has this block's cube assumed and saturated, reused
    /// across the block's obligations. `None` outside a block (functions and
    /// resources have no CFG, so no scratch); the caller then falls back to its own
    /// clone-and-probe.
    ///
    /// This is the pc-alias question [`pc_alias_partners`](crate::verify::heap::algebra::pc_alias_partners)
    /// asks, answered by `find` instead of by a fresh saturation.
    pub(crate) fn scratch_alias_partners(
        &mut self,
        addr: Id,
        chunk_addrs: &[Id],
    ) -> Option<Vec<Id>> {
        if !self.in_block {
            return None;
        }
        self.ensure_scratch();
        if self.block_dead {
            return None;
        }
        // Translate everything first: `import` can copy nodes and dirty the scratch.
        let sc = self.scratch.as_mut().expect("scratch live");
        let ta = sc.import(&self.egraph, addr);
        let tcs: Vec<ScratchId> = chunk_addrs
            .iter()
            .map(|c| sc.import(&self.egraph, *c))
            .collect();
        self.saturate_scratch(usize::MAX);
        let ground = self.egraph.find(addr);
        let sc = self.block_scratch();
        let mut out = Vec::new();
        for (c, tc) in chunk_addrs.iter().zip(tcs) {
            if sc.same_class(tc, ta) && self.egraph.find(*c) != ground {
                out.push(*c);
            }
        }
        Some(out)
    }

    /// The block scratch, to read an answer off. The answer holds only under the
    /// cube the scratch assumed, and every reader takes that to be the current
    /// block's cube, so a mismatch is a broken invariant and panics.
    fn block_scratch(&self) -> &BlockScratch {
        let sc = self.scratch.as_ref().expect("scratch live");
        assert_eq!(
            sc.assumed(),
            self.current_cube.as_slice(),
            "the block scratch is read under a cube it did not assume"
        );
        sc
    }

    /// Whether `pc_lits` *is* the current block's control cube — the precondition
    /// for reading an answer off the scratch, which has assumed exactly that cube.
    pub(crate) fn cube_matches(&self, pc_lits: &[(Id, Polarity)]) -> bool {
        self.current_cube.len() == pc_lits.len()
            && self
                .current_cube
                .iter()
                .zip(pc_lits)
                .all(|(a, b)| self.egraph.find(a.0) == self.egraph.find(b.0) && a.1 == b.1)
    }

    /// Run every rule over the throwaway graph `probe`.
    pub(crate) fn run_probe(&self, probe: &mut EGraph) {
        graph_utils::run_probe(probe, usize::MAX, None);
    }

    /// Run `f` with `self.egraph` swapped for a scratch clone of the live
    /// graph, restoring the live graph afterwards.
    ///
    /// The block scratch is **detached** for the extent: inside `f` the "ground"
    /// graph is a throwaway whose ids are restored away afterwards, so mirroring
    /// would leave `map` entries keyed by ids that cease to mean anything, and a
    /// stale entry makes `tr` hand back an unrelated class. Detached, `f`'s
    /// obligations take the non-block path (saturate + clone the throwaway).
    pub(crate) fn with_scratch_graph<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let copy = self.egraph.scratch_clone();
        let live = std::mem::replace(&mut self.egraph, copy);
        let scratch = self.scratch.take();
        let in_block = std::mem::replace(&mut self.in_block, false);
        let solver_state = crate::verify::z3::enter_scratch(self);
        let out = f(self);
        crate::verify::z3::leave_scratch(self, solver_state);
        self.in_block = in_block;
        self.scratch = scratch;
        self.egraph = live;
        out
    }
}

/// The `rlimit count` spent between two readings. Z3 reports the running count
/// as a `u32` while it fits, so the difference is taken wrapping: one query is
/// capped far below 2³² by `rlimit`, while the running count is not.
fn rlimit_delta(
    before: Option<z3::StatisticsValue>,
    after: Option<z3::StatisticsValue>,
) -> Option<u64> {
    use z3::StatisticsValue::{Double, UInt};
    match (before?, after?) {
        (UInt(b), UInt(a)) => Some(u64::from(a.wrapping_sub(b))),
        (UInt(b), Double(a)) => Some((a - f64::from(b)).max(0.0) as u64),
        (Double(b), Double(a)) => Some((a - b).max(0.0) as u64),
        (Double(_), UInt(_)) => None,
    }
}
