//! Which solver the rung uses, and with what options.

use crate::verify::smt::{Solver, z3};
use crate::verify::stats;

/// The options Silicon sets in its preamble (`z3config.smt2`) that change how
/// Z3 solves. MBQI is off, so quantifiers are instantiated only through their
/// triggers, and arithmetic uses the old simplex solver (2) rather than Z3's
/// default (6). `auto_config false` keeps Z3 from choosing its own settings per
/// query over these. Silicon's other options only concern its SMT-LIB pipe
/// (`print-success`, `global-decls`, `type_check`) or how models and numbers
/// are printed (`model.*`, `pp.*`).
const SILICON_PARAMS: &[(&str, &str)] = &[
    ("auto_config", "false"),
    ("smt.case_split", "3"),
    ("smt.delay_units", "true"),
    ("smt.mbqi", "false"),
    ("smt.qi.eager_threshold", "100"),
    ("smt.arith.solver", "2"),
    ("smt.qi.max_multi_patterns", "1000"),
];

/// Set [`SILICON_PARAMS`] once per process. They are global parameters, and
/// `auto_config` is read when a context is made, so this has to run before the
/// first z3 call on any thread creates that thread's context.
fn set_silicon_params() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| z3::set_global_params(SILICON_PARAMS));
}

/// The solver one context keeps for all its queries; its creation is counted as
/// `z3_timing.init`.
///
/// Every check is limited to `rlimit` resource units (`z3.rlimit` in
/// [`crate::config`]). The persistent solver can get stuck on one query for
/// minutes; running out of units ends it as `unknown`, which the rung treats as
/// "not proven". Unlike a timeout, the limit gives the same verdict on every
/// machine. Z3 applies `rlimit` to each check, although its `rlimit count`
/// statistic keeps running over all solvers of the thread's Z3 context.
pub(super) fn new_solver(rlimit: u32) -> Box<dyn Solver> {
    let t = std::time::Instant::now();
    set_silicon_params();
    let solver = Box::new(z3::Z3Solver::new(rlimit));
    stats::bump(|s| s.z3_timing.0.init += t.elapsed().as_secs_f64());
    solver
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Z3 only warns on stderr about a parameter it does not know, so check
    /// that every one of Silicon's options took.
    #[test]
    fn silicon_params_are_set() {
        set_silicon_params();
        for (k, v) in SILICON_PARAMS {
            assert_eq!(::z3::get_global_param(k).as_deref(), Some(*v), "{k}");
        }
    }
}
