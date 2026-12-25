//! Axioms that are asserted only once they can match.
//!
//! Most axioms of an uninterpreted function say nothing until the solver has a term
//! of it, but the solver reads them all the same. So such an axiom waits here until
//! every function of one of its patterns is in a fact that the solver has.
//!
//! Nothing is lost by that, since all terms of the solver come from its facts. A function
//! that is only in a pattern counts, too: Z3 makes a term of a part of a pattern that has
//! no variable.

use crate::dhash::{HashMap, HashSet};
use crate::verify::smt::{Quantifier, Symbol, Term};

/// The axioms that wait, and what decides when they stop.
#[derive(Default)]
pub(super) struct WaitingAxioms {
    now: Scope,
    /// The state at the start of each open solver scope.
    outer: Vec<Scope>,
}

#[derive(Clone, Default)]
struct Scope {
    /// The functions in the facts.
    functions: HashSet<Symbol>,
    /// The axioms that have come so far, `None` for those that wait no longer.
    axioms: Vec<Option<Waiting>>,
    /// By function that is in no fact yet, the axioms with a pattern that has it.
    waiting_for: HashMap<Symbol, Vec<usize>>,
    /// The axioms to look at: new ones, and those that waited for a function of a new fact.
    candidates: Vec<usize>,
}

#[derive(Clone)]
struct Waiting {
    axiom: Term,
    /// For each pattern of its quantifiers, the functions that were in no fact when the axiom
    /// came. Constants are never among them: they count as if they were in a fact.
    patterns: Vec<Vec<Symbol>>,
}

impl WaitingAxioms {
    /// Let `axiom` wait. The caller vouches that
    /// - it says something only through instances where one of its patterns matches, or has no
    ///   quantifier. `f(x) < f(x) + n()` with the pattern `f(x)` is not like that: `0 < n()`
    ///   follows without a match.
    /// - it is true. It may come as `c == axiom`, and with a false `c` it would say something else.
    /// - the functions of its patterns are uninterpreted: the solver makes terms of a constructor
    ///   or a field by itself.
    pub(super) fn add(&mut self, axiom: Term) {
        let Scope {
            functions,
            axioms,
            waiting_for,
            candidates,
        } = &mut self.now;
        let mut patterns = Vec::new();
        axiom.for_each_outer_quantifier(&mut |q: &Quantifier| {
            patterns.extend(q.patterns().iter().map(|pattern| {
                let mut missing = Vec::new();
                for term in pattern {
                    term.for_each_applied(&mut |f| {
                        if !functions.contains(f) {
                            missing.push(f.clone());
                        }
                    });
                }
                missing
            }));
        });
        // One without a quantifier, as `|Seq()| == 0`, says all it has to say at once.
        if patterns.is_empty() {
            patterns.push(vec![]);
        }
        for f in patterns.iter().flatten() {
            waiting_for.entry(f.clone()).or_default().push(axioms.len());
        }
        candidates.push(axioms.len());
        axioms.push(Some(Waiting { axiom, patterns }));
    }

    /// The solver has `fact` from now on.
    pub(super) fn note(&mut self, fact: &Term) {
        let Scope {
            functions,
            waiting_for,
            candidates,
            ..
        } = &mut self.now;
        fact.for_each_applied(&mut |f| {
            if !functions.contains(f) {
                functions.insert(f.clone());
                candidates.extend(waiting_for.remove(f).into_iter().flatten());
            }
        });
    }

    /// An axiom that can match now. It waits no longer.
    pub(super) fn next_ready(&mut self) -> Option<Term> {
        let Scope {
            functions,
            axioms,
            candidates,
            ..
        } = &mut self.now;
        while let Some(i) = candidates.pop() {
            let ready = |w: &Waiting| {
                let mut patterns = w.patterns.iter();
                patterns.any(|p| p.iter().all(|f| functions.contains(f)))
            };
            if axioms[i].as_ref().is_some_and(ready) {
                return axioms[i].take().map(|waiting| waiting.axiom);
            }
        }
        None
    }

    /// The solver opened a scope.
    pub(super) fn push(&mut self) {
        self.outer.push(self.now.clone());
    }

    /// The solver closed its innermost scope: the facts of that are gone, and the axioms
    /// among them wait again.
    pub(super) fn pop(&mut self) {
        self.now = self.outer.pop().expect("pop of a scope that is not open");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify::smt::{Binder, Op, Sort};

    fn apply(f: &str, arg: Term) -> Term {
        Term::app(f, [arg])
    }

    /// `forall x :: { pattern } body`, both applied to `x`.
    fn axiom(pattern: &[&str], body: &str) -> Term {
        let x = Term::symbol("x");
        let pattern: Vec<Term> = pattern.iter().map(|f| apply(f, x.clone())).collect();
        Quantifier::new(Binder::Forall, [("x", Sort::Int)], apply(body, x))
            .pattern(pattern)
            .into()
    }

    /// What `waiting` gives out by now, each noted as the caller has to.
    fn ready(waiting: &mut WaitingAxioms) -> Vec<Term> {
        std::iter::from_fn(|| {
            let axiom = waiting.next_ready()?;
            waiting.note(&axiom);
            Some(axiom)
        })
        .collect()
    }

    #[test]
    fn an_axiom_waits_for_all_functions_of_a_pattern() {
        let mut waiting = WaitingAxioms::default();
        // The second is ready only with the body of the first.
        let (second, first) = (axiom(&["g", "h"], "g"), axiom(&["f"], "h"));
        waiting.add(second.clone());
        waiting.add(first.clone());
        waiting.note(&apply("g", Term::int(0)));
        assert_eq!(ready(&mut waiting), []);
        waiting.note(&Term::op(Op::Not, [apply("f", Term::int(0))]));
        assert_eq!(ready(&mut waiting), [first, second]);
        assert_eq!(ready(&mut waiting), []);
        // A function in a pattern counts, too.
        let of_pattern = axiom(&["k"], "g");
        waiting.add(of_pattern.clone());
        assert_eq!(ready(&mut waiting), []);
        waiting.note(&axiom(&["f", "k"], "g"));
        assert_eq!(ready(&mut waiting), [of_pattern]);
        // Without a quantifier there is nothing to wait for.
        let ground = apply("e", Term::int(0));
        waiting.add(ground.clone());
        assert_eq!(ready(&mut waiting), [ground]);
    }

    #[test]
    fn an_axiom_of_a_closed_scope_waits_again() {
        let mut waiting = WaitingAxioms::default();
        let axiom = axiom(&["f"], "g");
        waiting.add(axiom.clone());
        waiting.push();
        waiting.note(&apply("f", Term::int(0)));
        assert_eq!(ready(&mut waiting), std::slice::from_ref(&axiom));
        waiting.pop();
        assert_eq!(ready(&mut waiting), []);
        waiting.note(&apply("f", Term::int(0)));
        assert_eq!(ready(&mut waiting), [axiom]);
    }
}
