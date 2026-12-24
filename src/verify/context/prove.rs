//! The prover: obligation discharge, and driving the per-block scratch e-graph
//! (which lives in `context::scratch`, where only ground mirrors can write it).
//!
//! Split out of `context::mod` — same `VerifyContext`, second `impl` block.
//!
//! `add` and `union` deliberately stay in `mod.rs`: each touches the e-graph and
//! the fixpoint cache (engine state) *and* the scratch (prover state), so the
//! outer type keeps that coordination.

use crate::verify::context::graph_utils::{self, ProbeGraph};
use crate::verify::context::parts::Parts;
use crate::verify::linear::{self, Proof};
use crate::verify::smt_rung::{self, Foralls};
use crate::{
    verify::{
        context::{
            VerifyContext,
            scratch::{BlockScratch, ScratchId},
        },
        egraph::{Answer, EGraph, FALSE, Id, TRUE},
        lang::Symbolic,
        stats,
    },
    vmir::Polarity,
};

pub(crate) use crate::verify::origin::Obligation;

/// How hard [`VerifyContext::prove_under_pc`] tries before reporting a goal
/// unproven.
///
/// A `false` from the prover is always the conservative answer, so weakening a
/// call can only cost precision, never soundness. What it saves is the price of
/// a failure: an unproven goal is not memoized and climbs the whole ladder, Z3
/// included (twice when the program has quantifiers).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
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

    /// Prove `goal` under the path condition: the block's cube and `pc_lits`. In
    /// execution order, each step named by the stat it bumps:
    ///
    /// 1. `inconsistent`: the held facts contradict each other, so everything
    ///    follows.
    /// 2. `dead_block`: the block's cube cannot hold, as an earlier goal in the block
    ///    has shown.
    /// 3. `goal_true`: the goal holds on every path, as the live graph stands or
    ///    after the rules have run on it.
    /// 4. `memo`: the live graph knows, before that run, that the path condition
    ///    implies the goal: it was proven before, or is trivial.
    /// 5. `folding`: the path condition and the goal being false contradict each
    ///    other by folding alone ([`EGraph::decide`]). In a block this is asked of the
    ///    block's copy. If there is none yet, or the rules have not run on it since it
    ///    changed, the live graph is asked too, and, after `linear`, they run on the copy
    ///    and it is asked again.
    /// 6. `linear`: a comparison, an equality or a conjunction of them follows by
    ///    chaining the comparisons the live graph has decided and those of the path
    ///    condition, or from a contradiction between them ([`crate::verify::linear`]). It reads
    ///    all of them for each goal, so it comes after what looks only at the goal and
    ///    its path.
    /// 7. `probe`: they contradict each other after the rules have run on a copy made
    ///    for this goal, in which both are assumed, or do so at each place where the
    ///    goal can fail ([`prove_by_refutation`]).
    /// 8. Z3, as far as `effort` allows.
    ///
    /// So one kind of argument decides a goal in the graph, whatever its shape: a
    /// goal `c ==> e` that is false makes `c` true and `e` false, and `!(x == 0)`
    /// merges `x` with `0`. What is assumed is **never split**, so a goal that needs
    /// reasoning by cases over a known disjunction is left to Z3. The goal itself is
    /// taken apart into the places where it can fail, of which there are no more than
    /// its text has.
    ///
    /// The block's copy has the cube assumed, so step 7 copies that one in a block. The
    /// live graph is run all the same: later blocks need not find again what the rules
    /// find there, and the heap reads the classes of addresses from it.
    /// A proven goal is recorded in the live graph, for the questions after it.
    pub(crate) fn prove_under_pc(
        &mut self,
        goal: Id,
        pc_lits: &[(Id, Polarity)],
        effort: Effort,
        obligation: Obligation,
    ) -> bool {
        stats::bump(|s| s.prove_calls += 1);
        if self.is_inconsistent() {
            stats::bump(|s| s.prove_inconsistent += 1);
            return true;
        }
        if self.block_dead {
            stats::bump(|s| s.prove_dead_block += 1);
            return true;
        }
        if self.egraph.find(goal) == TRUE {
            stats::bump(|s| s.prove_goal_true += 1);
            return true;
        }
        if self.implied(goal, pc_lits) {
            stats::bump(|s| s.prove_memo += 1);
            return true;
        }
        self.saturate();
        if self.is_inconsistent() || self.egraph.find(goal) == TRUE {
            stats::bump(|s| s.prove_goal_true += 1);
            return true;
        }
        let proven = match self.prove_in_graph(goal, pc_lits, effort) {
            Some(true) => true,
            Some(false) if effort != Effort::Obligation => {
                stats::bump(|s| s.prove_refuted += 1);
                false
            }
            _ => self.prove_by_smt(goal, pc_lits, effort, obligation),
        };
        if proven {
            // Under the **full** path condition: `pc_lits` is only the
            // instruction's delta, and what holds in a dead arm (`assert false`)
            // must not hold in the blocks after it.
            self.record_proven(goal, self.path(pc_lits));
        }
        proven
    }

    /// Record in the live graph that `path` implies `goal`.
    fn record_proven(&mut self, goal: Id, path: Vec<(Id, Polarity)>) {
        let imp = self.implication(goal, path.into_iter().rev());
        self.union(imp, TRUE);
        self.egraph.rebuild();
    }

    /// The `linear` tier ([`linear::prove`]), under the block's cube and `pc_lits`. A
    /// pure read: recording the verdict is the caller's.
    fn prove_linear(&self, goal: Id, pc_lits: &[(Id, Polarity)]) -> Option<Proof> {
        if !self.config.prover.linear {
            return None;
        }
        let t = std::time::Instant::now();
        let pc = self.current_cube.iter().chain(pc_lits).copied();
        let proof = linear::prove(&self.egraph, goal, pc);
        stats::bump(|s| {
            s.linear_tried += 1;
            s.prove_linear += u64::from(proof.is_some());
            s.graph_timing.linear += t.elapsed().as_secs_f64();
        });
        proof
    }

    /// The block's cube and `pc_lits`.
    fn path(&self, pc_lits: &[(Id, Polarity)]) -> Vec<(Id, Polarity)> {
        self.current_cube.iter().chain(pc_lits).copied().collect()
    }

    /// Whether the live graph knows the implication of `goal` by the path. It is only
    /// looked up: a term that is built makes the rules run again. A literal of the cube
    /// that is false makes the block dead.
    fn implied(&mut self, goal: Id, pc_lits: &[(Id, Polarity)]) -> bool {
        let mut implication = Some(goal);
        for (literal, polarity) in self.path(pc_lits).into_iter().rev() {
            let holds = polarity == Polarity::Positive;
            if self.egraph.truth(literal) == Some(!holds) {
                self.block_dead |= self.current_cube.contains(&(literal, polarity));
                return true;
            }
            implication = implication.and_then(|then| {
                let arms = if holds { [then, TRUE] } else { [TRUE, then] };
                (self.egraph).lookup(&Symbolic::Ite([literal, arms[0], arms[1]]))
            });
        }
        implication == Some(TRUE)
    }

    /// The steps `folding` to `probe` of [`Self::prove_under_pc`]. `Some(true)`: the
    /// goal is proven. `Some(false)`: it is false, and the graph knows the path already,
    /// so a copy cannot help. `None`: it is open.
    fn prove_in_graph(
        &mut self,
        goal: Id,
        pc_lits: &[(Id, Polarity)],
        effort: Effort,
    ) -> Option<bool> {
        let mut answer = self.decide_in_copy(goal, pc_lits);
        let settled = self.copy_is_settled();
        if !settled && answer.is_none() {
            // The rules have run on the live graph, and not yet on the copy.
            let path = self.path(pc_lits);
            answer = self.egraph.decide(&path, goal);
        }
        // Before the rules run on the copy: that costs more.
        let folds = matches!(answer, Some(Answer::Unreachable | Answer::Holds));
        if !folds && let Some(proof) = self.prove_linear(goal, pc_lits) {
            if proof == Proof::Always {
                // Without the path, so that it holds everywhere. What the caller records
                // then adds nothing.
                self.record_proven(goal, Vec::new());
            }
            return Some(true);
        }
        if !settled {
            // A goal that is false on its path holds only if the path cannot be taken,
            // and the rules may still find that out. Only an obligation needs to know:
            // other callers have a fallback, and if the path cannot be taken, the
            // obligations on it are proven by that.
            let open = match answer {
                None => true,
                Some(answer) => answer == Answer::Fails && effort == Effort::Obligation,
            };
            if self.in_block && open {
                self.ensure_scratch();
                self.saturate_scratch();
                answer = self.decide_in_copy(goal, pc_lits);
            }
        }
        match answer {
            Some(Answer::Unreachable | Answer::Holds) => {
                stats::bump(|s| s.prove_folding += 1);
                self.block_dead |=
                    self.in_block && pc_lits.is_empty() && answer == Some(Answer::Unreachable);
                return Some(true);
            }
            // A copy would assume nothing that is not known here.
            Some(Answer::Fails) => return Some(false),
            None => {}
        }
        stats::bump(|s| s.prove_probe += 1);
        let proven = match &mut self.scratch {
            Some(sc) if self.in_block => {
                let mut in_copy = |id| sc.import(&self.egraph, id).in_clone();
                let pc: Vec<_> = (pc_lits.iter())
                    .map(|&(id, polarity)| (in_copy(id), polarity))
                    .collect();
                let goal = in_copy(goal);
                prove_by_refutation(sc.detached_clone(), pc, goal)
            }
            _ => {
                let graph = ProbeGraph::clone_of(&self.egraph);
                prove_by_refutation(graph, self.path(pc_lits), goal)
            }
        };
        proven.then_some(true)
    }

    /// Whether the block has a copy and the rules have nothing left to do in it. Then the
    /// live graph knows nothing more: every term and every fact that it is given is given
    /// to the copy as well, and the rules find there what they find in the live graph.
    fn copy_is_settled(&self) -> bool {
        let copy = self.scratch.as_ref().filter(|_| self.in_block);
        copy.is_some_and(|copy| !copy.needs_saturate())
    }

    /// [`EGraph::decide`] in the block's copy, if there is one. A copy that contradicts
    /// itself says that the block cannot be reached, whatever is asked.
    fn decide_in_copy(&mut self, goal: Id, pc_lits: &[(Id, Polarity)]) -> Option<Answer> {
        let copy = self.scratch.as_mut().filter(|_| self.in_block)?;
        let answer = copy.decide(&self.egraph, pc_lits, goal);
        self.block_dead |= copy.is_inconsistent();
        answer
    }

    /// Enter a method block: record its control cube (shared pc of all its
    /// insts). A scratch kept by [`Self::end_block_keeping_scratch`] is inherited
    /// when this cube implies the cube it assumed ([`BlockScratch::serves`]):
    /// it is refined with the extra literals and moved here, so no later block
    /// can receive it. Otherwise it is dropped (a sibling's cube contradicts it,
    /// a join's is weaker), and the scratch is built lazily, for the block's first
    /// goal that folding leaves open — most blocks have none, and building at entry
    /// measured 1.8x slower on `structs_enums`.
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
        self.block_dead |= sc.is_inconsistent();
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
        stats::bump(|s| s.graph_timing.scratch_clone += t_clone.elapsed().as_secs_f64());
        stats::bump(|s| s.block_scratch_clones += 1);
    }

    /// Saturate the block scratch under the full rule set if it changed since the
    /// last saturation. Counted separately from the live/probe saturations.
    pub(super) fn saturate_scratch(&mut self) {
        if let Some(sc) = self.scratch.as_mut().filter(|s| s.needs_saturate()) {
            sc.saturate();
        }
    }

    /// The SMT rung ([`smt_rung::prove`]), as far as `effort` allows.
    fn prove_by_smt(
        &mut self,
        goal: Id,
        pc_lits: &[(Id, Polarity)],
        effort: Effort,
        obligation: Obligation,
    ) -> bool {
        if !self.config.smt.enabled {
            return false;
        }
        let foralls = match effort {
            Effort::Probe => {
                stats::bump(|s| s.prove_z3_skipped += 1);
                return false;
            }
            Effort::QuantifierFree => Foralls::Never,
            Effort::Obligation => Foralls::IfNeeded,
        };
        // The block's cube is ambient (assumed by the scratch, not in `pc_lits`),
        // so it has to be added here for its guarded facts to apply.
        let pc = self.path(pc_lits);
        smt_rung::prove(self, goal, &pc, foralls, obligation)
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
        self.saturate_scratch();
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
    fn block_scratch(&self) -> &BlockScratch<'a> {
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
        graph_utils::run_probe(probe);
    }

    /// Run `f` with `self.egraph` swapped for a scratch clone of the live
    /// graph, restoring the live graph afterwards.
    ///
    /// The block scratch is **detached** for the extent: inside `f` the "ground"
    /// graph is a throwaway whose ids are restored away afterwards, so mirroring
    /// would leave `map` entries keyed by ids that cease to mean anything, and a
    /// stale entry makes `tr` hand back an unrelated class. Detached, `f`'s
    /// obligations take the non-block path (saturate + clone the throwaway).
    /// If the throwaway refutes the block's cube, that says nothing about the block.
    pub(crate) fn with_scratch_graph<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let copy = self.egraph.scratch_clone();
        let live = std::mem::replace(&mut self.egraph, copy);
        let scratch = self.scratch.take();
        let in_block = std::mem::replace(&mut self.in_block, false);
        let block_dead = self.block_dead;
        let solver_state = smt_rung::enter_scratch(self);
        let out = f(self);
        smt_rung::leave_scratch(self, solver_state);
        self.block_dead = block_dead;
        self.in_block = in_block;
        self.scratch = scratch;
        self.egraph = live;
        out
    }
}

/// Whether `goal` holds where `pc` does, by the rules alone: whether it is a contradiction
/// that it is false. `graph` is a copy that ends here.
///
/// Where a conjunction is false, that does not say which conjunct is. If that is what is
/// missing, the goal is refuted at each place where it can fail ([`Parts`]), each in a copy
/// of the graph in which it is false.
fn prove_by_refutation(
    mut graph: ProbeGraph,
    pc: impl IntoIterator<Item = (Id, Polarity)>,
    goal: Id,
) -> bool {
    let proven = !assume(&mut graph, pc) || {
        // The path decides conditions of the goal. Once the goal is false, its value is known
        // and it has no parts.
        graph.rebuild();
        // A contract gets its text by the rules, where the path says that its function is
        // called.
        if graph.is_contract(goal) && graph.ites(goal).is_empty() {
            graph_utils::run_probe(&mut graph);
        }
        let parts = Parts::of(&graph, goal);
        contradicts(&mut graph, [(goal, Polarity::Negative)])
            || parts.hold(|facts| {
                let facts: Vec<_> = (facts.iter())
                    .map(|&(id, holds)| (id, holds.into()))
                    .collect();
                // Folding costs what follows from the facts, a copy costs the graph.
                graph.decide(&facts, FALSE) == Some(Answer::Unreachable)
                    || contradicts(&mut ProbeGraph::clone_of(&graph), facts)
            })
    };
    stats::bump(|s| s.prove_contradiction += u64::from(proven));
    proven
}

/// Whether `assumed` cannot all hold, by the rules alone. `graph` is a copy: they stay
/// assumed in it.
///
/// The rules read off what a false goal says: `c ==> e` is false where `c` is true and
/// `e` is not, `a || b` where neither holds, and an `ite` that has the value of one arm
/// only takes that arm. Nothing is split here: a false `a && b` says nothing about `a`
/// until `b` is known.
fn contradicts(graph: &mut ProbeGraph, assumed: impl IntoIterator<Item = (Id, Polarity)>) -> bool {
    !assume(graph, assumed) || {
        graph_utils::run_probe(graph);
        graph.is_inconsistent()
    }
}

/// Assumes the literals, up to one that contradicts what is known. Whether there is none.
fn assume(graph: &mut EGraph, literals: impl IntoIterator<Item = (Id, Polarity)>) -> bool {
    literals.into_iter().all(|(id, polarity)| {
        let value = match polarity {
            Polarity::Positive => TRUE,
            Polarity::Negative => FALSE,
        };
        graph.union(id, value);
        !graph.is_inconsistent()
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify::test_support::fresh_ctx;
    use crate::vmir::Type;

    /// What is assumed in a throwaway graph may refute the block's cube there. Then
    /// every goal holds in that graph, and not in the block.
    #[test]
    fn a_throwaway_graph_does_not_make_the_block_dead() {
        let interner = lasso::Rodeo::default();
        let mut ctx = fresh_ctx(&interner);
        let [b, goal] = [(); 2].map(|_| ctx.fresh_symbolic_value(Type::Bool));
        ctx.begin_block(vec![(b, Polarity::Positive)]);
        let ask = |ctx: &mut VerifyContext| {
            ctx.prove_under_pc(goal, &[], Effort::Probe, Obligation::Assert)
        };
        assert!(ctx.with_scratch_graph(|ctx| {
            ctx.union(b, FALSE);
            ctx.egraph.rebuild();
            ask(ctx)
        }));
        assert!(!ask(&mut ctx), "the mark outlived its throwaway graph");
    }
}
