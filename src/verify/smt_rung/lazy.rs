//! The rung's solver, made only once there is a question for it: a context whose
//! goals the e-graph proves never needs one.

use crate::verify::smt::Solver;

/// The solver of one context. A throwaway graph opens its scope whether or not
/// it goes on to ask anything, so scopes can be opened and closed before the
/// solver exists. They are only counted then: nothing can be declared or
/// asserted in them, so opening the ones still open when the solver is made
/// leaves it in the same state as having had it all along.
pub(super) enum LazySolver {
    /// Not made yet, with this many scopes open.
    Unmade {
        scopes: u32,
    },
    Made(Box<dyn Solver>),
}

impl LazySolver {
    pub(super) fn new() -> Self {
        LazySolver::Unmade { scopes: 0 }
    }

    /// Have a solver from here on, `make`'s if there is none yet. A step of its
    /// own rather than a side effect of [`get`](Self::get), so that the time it
    /// takes does not land in whichever timer runs at the first use.
    pub(super) fn ensure_made(&mut self, make: impl FnOnce() -> Box<dyn Solver>) {
        if let LazySolver::Unmade { scopes } = *self {
            let mut solver = make();
            if scopes > 0 {
                solver.push(scopes);
            }
            *self = LazySolver::Made(solver);
        }
    }

    /// The solver, for everything but scopes.
    pub(super) fn get(&mut self) -> &mut dyn Solver {
        match self {
            LazySolver::Made(solver) => &mut **solver,
            LazySolver::Unmade { .. } => {
                panic!("the solver is used before `ensure_made`, which `prove` calls first")
            }
        }
    }

    /// Open a scope.
    pub(super) fn push(&mut self) {
        match self {
            LazySolver::Made(solver) => solver.push(1),
            LazySolver::Unmade { scopes } => *scopes += 1,
        }
    }

    /// Close the innermost scope.
    pub(super) fn pop(&mut self) {
        match self {
            LazySolver::Made(solver) => solver.pop(1),
            LazySolver::Unmade { scopes } => {
                *scopes = scopes
                    .checked_sub(1)
                    .expect("pop of a scope that is not open");
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::{SmtConfig, SmtSolver};
    use crate::verify::context::VerifyContext;
    use crate::verify::egraph::TRUE;
    use crate::verify::origin::Obligation;
    use crate::verify::smt::{Declaration, Op, SatResult, Sort, Term};
    use crate::verify::smt_rung::{Foralls, new_solver, prove};
    use crate::verify::test_support::fresh_ctx;
    use crate::vmir::Type;

    fn is_made(solver: &LazySolver) -> bool {
        matches!(solver, LazySolver::Made(_))
    }

    /// Scopes opened before the solver was made close one by one afterwards,
    /// each taking its assertions with it.
    #[test]
    fn earlier_scopes_are_replayed() {
        for solver in [SmtSolver::Z3, SmtSolver::Cvc5] {
            if !solver.is_available() {
                continue;
            }
            let config = SmtConfig {
                solver,
                ..SmtConfig::default()
            };
            let mut lazy = LazySolver::new();
            lazy.push();
            lazy.pop();
            lazy.push();
            lazy.push();
            assert!(!is_made(&lazy));

            lazy.ensure_made(|| new_solver(&config));
            lazy.ensure_made(|| panic!("made twice"));
            let [a, b] = ["a", "b"].map(|name| {
                lazy.get().declare(&Declaration::constant(name, Sort::Bool));
                Term::symbol(name)
            });
            let refutes = |lazy: &mut LazySolver, term: &Term| {
                let negated = Term::op(Op::Not, [term.clone()]);
                lazy.get().check_sat_assuming(&[negated]) == SatResult::Unsat
            };
            lazy.get().assert(&a);
            assert!(refutes(&mut lazy, &a));
            lazy.pop();
            assert!(!refutes(&mut lazy, &a), "{solver}: the inner scope is gone");
            lazy.get().assert(&b);
            assert!(refutes(&mut lazy, &b));
            lazy.pop();
            assert!(!refutes(&mut lazy, &b), "{solver}: the outer scope is gone");
        }
    }

    #[test]
    #[should_panic(expected = "pop of a scope that is not open")]
    fn a_scope_that_is_not_open_cannot_be_closed() {
        LazySolver::new().pop();
    }

    /// The first query of a context can come from a throwaway graph. What it
    /// asserts there has to go with the graph, whose ids are handed out again.
    #[test]
    fn a_first_query_in_a_scratch_graph_leaves_nothing_behind() {
        let interner = lasso::Rodeo::default();
        let mut ctx = fresh_ctx(&interner);
        ctx.with_scratch_graph(|_| ());
        assert!(!is_made(&ctx.smt.solver), "no query, no solver");

        let ask = |ctx: &mut VerifyContext, goal| {
            prove(ctx, goal, &[], Foralls::Never, Obligation::Assert)
        };
        let scratch_id = ctx.with_scratch_graph(|ctx| {
            ctx.with_scratch_graph(|ctx| {
                let b = ctx.fresh_symbolic_value(Type::Bool);
                ctx.union(b, TRUE);
                ctx.egraph.rebuild();
                assert!(ask(ctx, b));
                b
            })
        });
        assert!(is_made(&ctx.smt.solver));
        let b = ctx.fresh_symbolic_value(Type::Bool);
        assert_eq!(b, scratch_id, "the id is handed out again");
        assert!(!ask(&mut ctx, b), "a fact outlived its throwaway graph");
    }
}
