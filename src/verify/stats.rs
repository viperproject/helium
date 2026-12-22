//! Cost metrics for one `verify::verify` run, used by the performance
//! regression tests. The *deterministic* counters (the rules run on one thread, so
//! a fixed rule set + input gives fixed counts) are gated as exact-match snapshots; the timing
//! fields are a non-gating trend (see `plans/verification-perf-regression.md`).

use crate::verify::smt::SatResult;
use std::cell::RefCell;
use std::collections::BTreeMap;

thread_local! {
    /// The current run's cost metrics. Thread-local because one verification runs
    /// on one thread, and parallel tests must not bleed into each other.
    ///
    /// A sink rather than a field, so counting needs no `&mut` threaded through
    /// the call graph. It previously lived on `FuncRegistry` purely because the
    /// allocator happened to be the per-run shared state already being passed
    /// around — which made `&mut FuncRegistry` look load-bearing at 22 call sites
    /// when only the ADT id minting actually needs it.
    static STATS: RefCell<VerifyStats> = RefCell::new(VerifyStats::default());
}

/// Read or update the run's stats. Do not call recursively — the closure runs
/// while the sink is mutably borrowed.
pub(crate) fn with_stats<T>(f: impl FnOnce(&mut VerifyStats) -> T) -> T {
    STATS.with(|s| f(&mut s.borrow_mut()))
}

/// Bump a counter. Sugar for the overwhelmingly common [`with_stats`] use.
pub(crate) fn bump(f: impl FnOnce(&mut VerifyStats)) {
    with_stats(f);
}

/// Clear the sink. Called at the start of a run so residue from a previous run
/// on this thread (or one that panicked mid-way) cannot leak in.
pub(crate) fn reset_stats() {
    STATS.with(|s| *s.borrow_mut() = VerifyStats::default());
}

/// Drain the run's stats. Resets the sink.
pub(crate) fn take_stats() -> VerifyStats {
    STATS.with(|s| std::mem::take(&mut *s.borrow_mut()))
}

/// The entry of `rule`, allocating its name only the first time.
fn entry<'m, V: Default>(map: &'m mut BTreeMap<String, V>, rule: &str) -> &'m mut V {
    if !map.contains_key(rule) {
        map.insert(rule.to_string(), V::default());
    }
    map.get_mut(rule).expect("just inserted")
}

/// Wall-clock saturation time. Non-deterministic — reported for trends, never
/// compared in the gating snapshot.
#[derive(Debug, Clone, Copy, Default, PartialEq)]
pub struct Timing {
    /// Running the rules: finding their matches and applying them, which egglog
    /// does in one pass.
    pub rules: f64,
    /// Congruence closure and folding after it: after every iteration, and once
    /// at the start of a run.
    pub rebuild: f64,
}

impl Timing {
    pub fn total(&self) -> f64 {
        self.rules + self.rebuild
    }
}

/// Verifier work performed over a run. The non-`timing` fields are deterministic
/// and form the gated cost snapshot.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct VerifyStats {
    /// `saturate()` calls (full rule set).
    pub saturations: u64,
    /// `reduce()` calls (terminating reductions only).
    pub reduces: u64,
    /// Scratch full-rule-set (non-ground) saturations on a throwaway clone —
    /// `probe`-tier goal probes and forall-WD checks (`run_probe`). Disjoint from
    /// `saturations` (which counts only live persistent-graph runs).
    pub probe_saturations: u64,
    /// Iterations spent inside `probe_saturations` (subset of
    /// `sat_iterations`).
    pub probe_iterations: u64,
    /// Terminating-reduction-only runs on a throwaway clone (`run_reduce`) — the
    /// middle rung of the `ite_decompose` ladder. Paired with `probe_saturations`:
    /// a chain that telescopes cleanly spends neither.
    pub probe_reduces: u64,
    /// Rule runs abandoned because the goal was settled, or the graph went
    /// contradictory, before the fixpoint. Counts iterations *not* spent.
    pub probe_early_stops: u64,
    /// Per-block scratch e-graph: ground clones taken to build a block scratch (one per block that reaches
    /// the `probe` tier), full-rule-set saturations of that shared scratch, and the
    /// iterations they cost. `block_scratch_freehits` counts obligations
    /// discharged straight off the saturated scratch with no per-obligation
    /// clone (their pc was already implied by the block cube). All non-gated.
    pub block_scratch_clones: u64,
    pub block_scratch_saturations: u64,
    pub block_scratch_iterations: u64,
    pub block_scratch_freehits: u64,
    /// Block scratches handed from a block to its single successor instead of
    /// being dropped (`VerifyContext::begin_block`). A scratch passes down a
    /// chain through blocks that never probe too, so this can exceed the clones
    /// it saves: compare `block_scratch_clones` against a run without hand-over.
    pub block_scratch_inherits: u64,
    /// Iterations, each one phase of the rules run once, across all saturations/reductions/probes.
    pub sat_iterations: u64,
    /// Quantifier matches deferred: beyond the generation bound, or beyond
    /// their trigger set's limit (counted each time the match is found).
    pub inst_deferred: u64,
    /// Quantifier instances skipped because the recipe's guard (a collection
    /// axiom's) was not yet true (counted each time one is tried).
    pub inst_guard_skips: u64,
    /// Complete trigger matches the forall rule found within the generation
    /// bound (counted each time a match finds one, so a match re-found on every
    /// iteration counts every time).
    pub inst_matches: u64,
    /// Of [`VerifyStats::inst_matches`], those whose instance was already built
    /// (a memo hit): pure re-matching work.
    pub inst_memo_hits: u64,
    /// The deepest generation of a quantifier instance built.
    pub inst_generation_peak: u64,
    /// peak e-graph size observed in any iteration.
    pub egraph_nodes_peak: usize,
    pub egraph_classes_peak: usize,
    /// Body instructions fully processed (obligations discharged + evaluated)
    /// across all verification units. A progress marker: a failing member stops
    /// counting at its failing instruction, so a higher count on the same input
    /// means the run got further.
    pub insts_processed: u64,
    /// Matches the rules were applied to, and a per-rule breakdown.
    pub rule_applications: u64,
    pub per_rule: BTreeMap<String, u64>,
    /// `prove_under_pc` calls, and how many reached the expensive `probe`
    /// clone+saturate path (the clearest deterioration signal).
    pub prove_calls: u64,
    /// Obligations closed by each tier of `prove_under_pc`, named as that method
    /// documents them and listed here in execution order. `prove_inconsistent` and
    /// `prove_dead_block` are the vacuous verdicts (contradictory graph /
    /// unreachable block); `prove_goal_true` and `prove_memo` are the two O(1)
    /// e-graph hits; `prove_saturate` is the post-`saturate()` re-check. Together
    /// they say how thin the `prove_probe` population really is — the premise of
    /// the lazy-scratch design (see `design/block-vmir/82-*.md`). Non-gated.
    pub prove_inconsistent: u64,
    pub prove_dead_block: u64,
    pub prove_goal_true: u64,
    pub prove_memo: u64,
    pub prove_saturate: u64,
    pub prove_probe: u64,
    /// Goals discharged by the last tier — non-forking `ite`-goal decomposition
    /// (a constant branch reduces the goal to its other branch, no case split).
    pub prove_ite_decompose: u64,
    /// Goals tried, and settled, by linear arithmetic (`verify::linear`).
    /// Asked at up to three points of the ladder, so `linear_tried` can exceed
    /// `prove_calls`.
    pub linear_tried: u64,
    pub prove_linear: u64,
    /// Permission-positivity leaves settled by their structure alone
    /// (`perm_known_positive`), before any prover call.
    pub prove_perm_positive_structural: u64,
    /// Goals that every e-graph tier failed and that stopped short of Z3, the
    /// rung an `Effort::Obligation` would have run: an `Effort::Probe` goal,
    /// or an `Effort::QuantifierFree` goal that reaches a quantifier.
    pub prove_z3_skipped: u64,
    /// Goals other than an `Effort::Obligation` that the block scratch refutes
    /// under a pc the block's cube implies: not proven, with no rule run for them.
    pub prove_refuted: u64,
    /// Non-deterministic timing (excluded from `Eq` / the gated snapshot).
    pub timing: TimingTrend,
    /// Per-e-graph wall clock (ground vs block scratch vs probes vs clones).
    pub graph_timing: GraphTimingTrend,
    /// SMT rung wall clock: problem building vs solving.
    pub z3_timing: Z3TimingTrend,
    /// SMT-rung queries by origin `(unit, construct, obligation)` — see
    /// `verify::origin`. Holds a wall clock, so excluded from `Eq` like the rest.
    pub z3_by_origin: Z3ByOriginTrend,
    /// Per-rule search/apply wall clock (excluded from `Eq` / the snapshot).
    pub rule_timing: RuleTimingTrend,
}

/// `Timing` wrapper whose `PartialEq`/`Eq` ignore the floats, so `VerifyStats`
/// can derive `Eq` and be compared by its deterministic fields alone.
#[derive(Debug, Clone, Copy, Default)]
pub struct TimingTrend(pub Timing);

impl PartialEq for TimingTrend {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}
impl Eq for TimingTrend {}

/// Wall-clock seconds attributed to each e-graph a run maintains, so a
/// two-egraph run can be read as "how much went to ground vs the block scratch".
/// Non-deterministic — a trend, never gated.
#[derive(Debug, Clone, Copy, Default)]
pub struct GraphTiming {
    /// `saturate()` + `reduce()` on the persistent ground graph, and seeding it
    /// with the axioms (`unit_context`) at the start of every unit.
    pub ground: f64,
    /// `saturate_scratch()` + `reduce_scratch()` on the per-block scratch.
    pub scratch: f64,
    /// `run_probe()` — throwaway clones (`probe`-tier goal probes, WD checks),
    /// including cloning each probe graph and dropping it again (`ProbeGraph`).
    pub probe: f64,
    /// Building a block scratch: the ground clone plus the cube unions/rebuild.
    pub scratch_clone: f64,
    /// `verify::linear`, on whichever graph it was asked. It only reads.
    pub linear: f64,
}

/// [`GraphTiming`] wrapper, `Eq`-transparent like [`TimingTrend`].
#[derive(Debug, Clone, Copy, Default)]
pub struct GraphTimingTrend(pub GraphTiming);

impl PartialEq for GraphTimingTrend {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}
impl Eq for GraphTimingTrend {}

/// Wall-clock seconds spent in the SMT rung (`smt_rung::prove`), split into building
/// the problem and solving it, plus how often the rung ran and what Z3 answered.
/// Non-deterministic — a trend, never gated.
#[derive(Debug, Clone, Copy, Default)]
pub struct Z3Timing {
    /// Creating the problem: translating the e-graph, goal and path condition
    /// to Z3 terms and asserting them on a fresh solver.
    pub build: f64,
    /// `Solver::check`.
    pub solve: f64,
    /// Creating solvers (and the tactics they are built from). Outside `build`.
    pub init: f64,
    /// The `Solver::assert` calls alone. Part of `build`.
    pub assert: f64,
    /// Queries that reached Z3, and its answers to them.
    pub calls: u64,
    pub unsat: u64,
    pub sat: u64,
    pub unknown: u64,
    /// Facts passed to `Solver::assert`, path condition and goal included.
    pub facts: u64,
    /// Throwaway-graph scopes (`with_scratch_graph`) in which Z3 learned
    /// something that had to be discarded afterwards.
    pub scratch_scopes: u64,
    /// Queries Z3 failed without the program's quantifiers and was asked
    /// again with them (`smt_rung::prove`).
    pub retries: u64,
    /// Queries not sent: Z3 already failed the same one, on the same facts
    /// up to new term definitions (`smt_rung::FailedQueries`).
    pub failed_memo_hits: u64,
}

/// [`Z3Timing`] wrapper, `Eq`-transparent like [`TimingTrend`].
#[derive(Debug, Clone, Copy, Default)]
pub struct Z3TimingTrend(pub Z3Timing);

impl PartialEq for Z3TimingTrend {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}
impl Eq for Z3TimingTrend {}

/// The SMT-rung queries of one origin: how many, what Z3 finally answered, how
/// many needed the retry with the program's quantifiers, and the rung's wall
/// clock for them (building and solving, retry included).
#[derive(Debug, Clone, Copy, Default)]
pub struct Z3OriginCounts {
    pub queries: u64,
    pub unsat: u64,
    pub sat: u64,
    pub unknown: u64,
    pub retried: u64,
    pub seconds: f64,
}

impl Z3OriginCounts {
    pub(crate) fn record(&mut self, verdict: SatResult, retried: bool, seconds: f64) {
        self.queries += 1;
        match verdict {
            SatResult::Unsat => self.unsat += 1,
            SatResult::Sat => self.sat += 1,
            SatResult::Unknown => self.unknown += 1,
        }
        self.retried += u64::from(retried);
        self.seconds += seconds;
    }
}

/// An origin's key: `(unit, construct, obligation)` names.
pub type Z3OriginKey = (&'static str, &'static str, &'static str);

/// Per-origin Z3 counts, `Eq`-transparent like [`TimingTrend`].
#[derive(Debug, Clone, Default)]
pub struct Z3ByOriginTrend(pub BTreeMap<Z3OriginKey, Z3OriginCounts>);

impl PartialEq for Z3ByOriginTrend {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}
impl Eq for Z3ByOriginTrend {}

/// Wall-clock seconds each rule took, matching and applying, over the whole run.
/// `Eq`-transparent like [`TimingTrend`] so the
/// gated snapshot stays purely deterministic. `Debug` is a count summary — the
/// full map is rendered by `verify --breakdown`.
#[derive(Clone, Default)]
pub struct RuleTimingTrend(pub BTreeMap<String, f64>);

impl std::fmt::Debug for RuleTimingTrend {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "RuleTimingTrend({} rules)", self.0.len())
    }
}

impl PartialEq for RuleTimingTrend {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}
impl Eq for RuleTimingTrend {}

impl VerifyStats {
    /// A stable, human-readable rendering of the **deterministic** fields only
    /// (timing excluded), one `key=value` per line, sorted. This is the gated
    /// cost snapshot compared against a committed baseline.
    pub fn snapshot_string(&self) -> String {
        let mut s = String::new();
        s.push_str(&format!("saturations={}\n", self.saturations));
        s.push_str(&format!("reduces={}\n", self.reduces));
        s.push_str(&format!("sat_iterations={}\n", self.sat_iterations));
        s.push_str(&format!("egraph_nodes_peak={}\n", self.egraph_nodes_peak));
        s.push_str(&format!(
            "egraph_classes_peak={}\n",
            self.egraph_classes_peak
        ));
        s.push_str(&format!("rule_applications={}\n", self.rule_applications));
        s.push_str(&format!("prove_calls={}\n", self.prove_calls));
        s.push_str(&format!("prove_probe={}\n", self.prove_probe));
        // `per_rule` is a BTreeMap → already sorted, hence deterministic.
        for (rule, n) in &self.per_rule {
            s.push_str(&format!("rule.{rule}={n}\n"));
        }
        s
    }

    /// Fold one finished run of the rules into the stats.
    pub(crate) fn record_run(&mut self, run: &crate::verify::egraph::Saturation) {
        for it in &run.iterations {
            self.sat_iterations += 1;
            self.egraph_nodes_peak = self.egraph_nodes_peak.max(it.nodes);
            self.egraph_classes_peak = self.egraph_classes_peak.max(it.classes);
            self.timing.0.rules += it.search_and_apply.as_secs_f64();
            self.timing.0.rebuild += it.rebuild.as_secs_f64();
        }
        self.timing.0.rebuild += run.first_rebuild.as_secs_f64();
        self.probe_early_stops += u64::from(run.stopped_early);
    }

    /// Count what one run of a rule set did, per rule.
    pub(crate) fn note_rules(&mut self, report: &egglog_reports::IterationReport) {
        for (rule, runs) in report.rule_reports() {
            let matches: u64 = runs.iter().map(|run| run.num_matches as u64).sum();
            let time: f64 = runs
                .iter()
                .map(|run| run.search_and_apply_time.as_secs_f64())
                .sum();
            self.rule_applications += matches;
            *entry(&mut self.per_rule, rule) += matches;
            *entry(&mut self.rule_timing.0, rule) += time;
        }
    }
}

impl VerifyStats {
    /// Every field, deterministic counters and timing alike, as JSON for
    /// `verify --json`. Destructured exhaustively so a new counter cannot be
    /// added without deciding how it is reported.
    pub fn to_json(&self) -> crate::json::Json {
        use crate::json::Json;
        let VerifyStats {
            saturations,
            reduces,
            probe_saturations,
            probe_iterations,
            probe_reduces,
            probe_early_stops,
            block_scratch_clones,
            block_scratch_saturations,
            block_scratch_iterations,
            block_scratch_freehits,
            block_scratch_inherits,
            sat_iterations,
            inst_deferred,
            inst_guard_skips,
            inst_matches,
            inst_memo_hits,
            inst_generation_peak,
            egraph_nodes_peak,
            egraph_classes_peak,
            insts_processed,
            rule_applications,
            per_rule,
            prove_calls,
            prove_inconsistent,
            prove_dead_block,
            prove_goal_true,
            prove_memo,
            prove_saturate,
            prove_probe,
            prove_ite_decompose,
            linear_tried,
            prove_linear,
            prove_perm_positive_structural,
            prove_z3_skipped,
            prove_refuted,
            timing,
            graph_timing,
            z3_timing,
            z3_by_origin,
            rule_timing,
        } = self;
        let n = |v: &u64| Json::from(*v);
        Json::obj([
            ("saturations", n(saturations)),
            ("reduces", n(reduces)),
            ("probe_saturations", n(probe_saturations)),
            ("probe_iterations", n(probe_iterations)),
            ("probe_reduces", n(probe_reduces)),
            ("probe_early_stops", n(probe_early_stops)),
            ("block_scratch_clones", n(block_scratch_clones)),
            ("block_scratch_saturations", n(block_scratch_saturations)),
            ("block_scratch_iterations", n(block_scratch_iterations)),
            ("block_scratch_freehits", n(block_scratch_freehits)),
            ("block_scratch_inherits", n(block_scratch_inherits)),
            ("sat_iterations", n(sat_iterations)),
            ("inst_deferred", n(inst_deferred)),
            ("inst_guard_skips", n(inst_guard_skips)),
            ("inst_matches", n(inst_matches)),
            ("inst_memo_hits", n(inst_memo_hits)),
            ("inst_generation_peak", n(inst_generation_peak)),
            ("egraph_nodes_peak", Json::from(*egraph_nodes_peak)),
            ("egraph_classes_peak", Json::from(*egraph_classes_peak)),
            ("insts_processed", n(insts_processed)),
            ("rule_applications", n(rule_applications)),
            ("prove_calls", n(prove_calls)),
            ("prove_inconsistent", n(prove_inconsistent)),
            ("prove_dead_block", n(prove_dead_block)),
            ("prove_goal_true", n(prove_goal_true)),
            ("prove_memo", n(prove_memo)),
            ("prove_saturate", n(prove_saturate)),
            ("prove_probe", n(prove_probe)),
            ("prove_ite_decompose", n(prove_ite_decompose)),
            ("linear_tried", n(linear_tried)),
            ("prove_linear", n(prove_linear)),
            (
                "prove_perm_positive_structural",
                n(prove_perm_positive_structural),
            ),
            ("prove_z3_skipped", n(prove_z3_skipped)),
            ("prove_refuted", n(prove_refuted)),
            (
                "per_rule",
                Json::obj(per_rule.iter().map(|(k, v)| (k.clone(), n(v)))),
            ),
            (
                "timing",
                Json::obj([
                    ("rules", Json::from(timing.0.rules)),
                    ("rebuild", Json::from(timing.0.rebuild)),
                ]),
            ),
            (
                "graph_timing",
                Json::obj([
                    ("ground", Json::from(graph_timing.0.ground)),
                    ("scratch", Json::from(graph_timing.0.scratch)),
                    ("probe", Json::from(graph_timing.0.probe)),
                    ("scratch_clone", Json::from(graph_timing.0.scratch_clone)),
                    ("linear", Json::from(graph_timing.0.linear)),
                ]),
            ),
            (
                "z3_timing",
                Json::obj([
                    ("build", Json::from(z3_timing.0.build)),
                    ("solve", Json::from(z3_timing.0.solve)),
                    ("init", Json::from(z3_timing.0.init)),
                    ("assert", Json::from(z3_timing.0.assert)),
                    ("calls", n(&z3_timing.0.calls)),
                    ("unsat", n(&z3_timing.0.unsat)),
                    ("sat", n(&z3_timing.0.sat)),
                    ("unknown", n(&z3_timing.0.unknown)),
                    ("facts", n(&z3_timing.0.facts)),
                    ("scratch_scopes", n(&z3_timing.0.scratch_scopes)),
                    ("retries", n(&z3_timing.0.retries)),
                    ("failed_memo_hits", n(&z3_timing.0.failed_memo_hits)),
                ]),
            ),
            (
                "z3_by_origin",
                Json::Arr(
                    z3_by_origin
                        .0
                        .iter()
                        .map(|((unit, construct, obligation), c)| {
                            Json::obj([
                                ("unit", Json::from(*unit)),
                                ("construct", Json::from(*construct)),
                                ("obligation", Json::from(*obligation)),
                                ("queries", n(&c.queries)),
                                ("unsat", n(&c.unsat)),
                                ("sat", n(&c.sat)),
                                ("unknown", n(&c.unknown)),
                                ("retried", n(&c.retried)),
                                ("seconds", Json::from(c.seconds)),
                            ])
                        })
                        .collect(),
                ),
            ),
            (
                "rule_timing",
                Json::obj(
                    rule_timing
                        .0
                        .iter()
                        .map(|(k, t)| (k.clone(), Json::from(*t))),
                ),
            ),
        ])
    }
}
