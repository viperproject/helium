//! One question to the solver: whether a goal follows, under a path condition, from
//! the facts of the context's graph.
//!
//! [`prove`] is all a caller sees. It brings the solver up to date with the
//! graph, asks, and remembers a query that failed so that it is not sent again
//! on the same facts. What a remembered failure stands for depends on which
//! tries were made, and only this module makes them: the memo is not a
//! caller's to read or to write.

use super::classes::build_query;
use super::failed::QueryKey;
use super::injective::assert_inverses;
use super::instantiate::{foralls_and_functions, has_program_foralls};
use super::log;
use super::new_solver;
use super::sync::sync_facts;
use crate::verify::context::VerifyContext;
use crate::verify::egraph::Id;
use crate::verify::origin::Obligation;
use crate::verify::smt::{SatResult, Term};
use crate::verify::stats;
use crate::vmir::Polarity;

/// Whether a query may use the program's quantifiers.
///
/// Ordered from less to more: a query that fails with one also fails with
/// the one before it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum Foralls {
    /// Never, and a goal that reaches a quantifier is not asked at all.
    Never,
    /// After the try without them has failed, or at once for a goal that
    /// reaches a quantifier.
    IfNeeded,
}

/// Whether the solver proves `goal` under `pc` from the facts of the context's graph.
/// `false` is "not proven", never "refuted". `pc` is the whole path
/// condition: nothing ambient is added here.
///
/// First without the program's quantifiers, then, if that fails and `foralls`
/// allows it, once more with them and what the functions in them mean
/// ([`foralls_and_functions`]), in a solver scope of its own: without them a
/// model is no counterexample, and a quantifier that loops costs only this query.
/// A goal that reaches a quantifier needs them, so it is asked only with
/// them, if the program has any.
///
/// Only successes are memoized in the graph, so a failed query comes back
/// unchanged: a residue asked once per demand leaf, a value read once per
/// holder. The solver answers it the same way on the same facts, so a try that failed
/// on them is not made again. A failure without the quantifiers says nothing
/// about the try with them, so the memo keeps what each failed query was
/// allowed.
pub(crate) fn prove(
    ctxt: &mut VerifyContext,
    goal: Id,
    pc: &[(Id, Polarity)],
    foralls: Foralls,
    obligation: Obligation,
) -> bool {
    // Whether the goal reaches a quantifier: one walk over its terms.
    let needs_foralls = ctxt.egraph.reaches_forall(goal);
    if foralls == Foralls::Never && needs_foralls {
        stats::bump(|s| s.prove_z3_skipped += 1);
        return false;
    }

    // The first query makes the solver. Done before `t_build` starts, because
    // making it is timed as `z3_timing.init`, and before `resources_used`,
    // which needs a solver.
    ctxt.smt.solver.ensure_made(|| new_solver(&ctxt.config.smt));
    let t_build = std::time::Instant::now();
    let solve_before = stats::with_stats(|s| s.z3_timing.solve);
    let logging = log::enabled();
    let rlimit_before = logging
        .then(|| ctxt.smt.solver.get().resources_used())
        .flatten();
    sync_facts(ctxt);

    // A program without quantifiers has nothing to retry with, so the query
    // is asked and remembered as `Never`.
    let foralls = if has_program_foralls(ctxt) {
        foralls
    } else {
        Foralls::Never
    };
    let key = query_key(ctxt, goal, pc);
    let failed = ctxt.smt.failed_before(&key);
    if failed.is_some_and(|tried| tried >= foralls) {
        stats::bump(|s| s.z3_timing.failed_memo_hits += 1);
        return false;
    }

    let query = build_query(ctxt, goal, pc);

    stats::bump(|s| s.z3_timing.build += t_build.elapsed().as_secs_f64());

    // The first try is skipped if it failed on these facts already.
    let has_retry = foralls == Foralls::IfNeeded;
    let first = (!needs_foralls && failed.is_none()).then(|| check(ctxt, &query));
    let res = match first {
        Some(SatResult::Unsat) => SatResult::Unsat,
        _ if has_retry => {
            stats::bump(|s| s.z3_timing.retries += u64::from(!needs_foralls));
            let t_retry = std::time::Instant::now();
            let foralls = foralls_and_functions(ctxt);
            ctxt.smt.solver.push();
            for fact in &foralls {
                ctxt.smt.assert(fact);
            }
            assert_inverses(ctxt);
            // The scope is this query's alone, so the path condition and the
            // negated goal are asserted rather than assumed: Z3 simplifies
            // with an assertion before it instantiates, where an assumption
            // leaves it instantiating a multi-pattern over every pair of
            // terms (`insert_sorted`'s sortedness: 30k instances).
            for fact in &query {
                ctxt.smt.assert(fact);
            }
            stats::bump(|s| s.z3_timing.build += t_retry.elapsed().as_secs_f64());
            let res = check(ctxt, &[]);
            ctxt.smt.solver.pop();
            res
        }
        Some(res) => res,
        None => check(ctxt, &query),
    };
    // Attribute the query to its origin (`verify::origin`): which unit,
    // construct and obligation sent it, what the solver answered, at what cost.
    let origin = crate::verify::origin::key(obligation);
    let retried = !needs_foralls && first != Some(SatResult::Unsat) && has_retry;
    let total_secs = t_build.elapsed().as_secs_f64();
    stats::bump(|s| {
        s.z3_by_origin
            .entry(origin)
            .or_default()
            .record(res, retried, total_secs)
    });
    if logging {
        // `check` adds each check's time to the stats sink, so the query's
        // solve time is what the sink grew by.
        let solve_secs = stats::with_stats(|s| s.z3_timing.solve) - solve_before;
        let rlimit_used = rlimit_delta(rlimit_before, ctxt.smt.solver.get().resources_used());
        log::log_query(
            ctxt,
            goal,
            pc,
            log::Outcome {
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
        ctxt.smt.record_failed(key, foralls);
    }
    res == SatResult::Unsat
}

/// A query by canonical class: its goal, and its path condition sorted and
/// deduplicated (the same literals in another order ask the same).
fn query_key(ctxt: &VerifyContext, goal: Id, pc: &[(Id, Polarity)]) -> QueryKey {
    let mut lits: Vec<_> = pc
        .iter()
        .map(|(id, pol)| (ctxt.egraph.find(*id), *pol))
        .collect();
    lits.sort_unstable_by_key(|(id, pol)| (*id, matches!(pol, Polarity::Positive)));
    lits.dedup();
    (ctxt.egraph.find(goal), lits.into_boxed_slice())
}

/// One `check-sat-assuming` of `query` on the context's solver, counted in
/// `z3_timing`.
fn check(ctxt: &mut VerifyContext, query: &[Term]) -> SatResult {
    let t_solve = std::time::Instant::now();
    let res = ctxt.smt.solver.get().check_sat_assuming(query);
    stats::bump(|s| {
        s.z3_timing.solve += t_solve.elapsed().as_secs_f64();
        s.z3_timing.calls += 1;
        s.z3_timing.facts += query.len() as u64;
        match res {
            SatResult::Unsat => s.z3_timing.unsat += 1,
            SatResult::Sat => s.z3_timing.sat += 1,
            SatResult::Unknown => s.z3_timing.unknown += 1,
        }
    });
    res
}

/// The resources spent between two readings of the solver's running count. Z3
/// keeps the count in 32 bits, so the difference is taken wrapping: one query is
/// capped far below 2³² by `rlimit`, while the running count is not.
fn rlimit_delta(before: Option<u64>, after: Option<u64>) -> Option<u64> {
    Some(u64::from((after? as u32).wrapping_sub(before? as u32)))
}
