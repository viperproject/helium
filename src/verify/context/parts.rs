//! The places where a goal can fail.

use std::collections::hash_map::Entry;

use crate::{
    dhash::{HashMap, HashSet},
    verify::egraph::{EGraph, Id},
};

/// That a class is true, or that it is false.
pub(super) type Fact = (Id, bool);

/// A goal, taken apart into the facts that it is made of.
///
/// `a && b` fails where `a` fails, or where `a` holds and `b` fails; `c ==> d` fails where
/// `c` holds and `d` fails; `!(a || b)` where `a` holds, or where only `b` does; `c ? a : b`
/// where `c` holds and `a` fails, or where neither `c` nor `b` holds. So a goal can only fail
/// at one of its *places*: where it uses a part that is not taken apart further. What holds on
/// every way from the goal to a place holds there, and every part on the way fails.
///
/// Only the goal as it is written is taken apart, where a local variable stands for the formula
/// that was assigned to it. What has a name of its own is not: a call, a comparison, or a
/// variable without a value, as a parameter. So no part comes from what an axiom, a
/// postcondition or an assumption says of these, of which there can be `2^n`. If the goal is the
/// contract of a function, its text is the goal.
///
/// The clauses of the goal, as in `a && b && c` or `!(a || b)`, are proved like assertions one
/// after the other. In a clause, a part is taken apart once, however many ways lead to it, and
/// each use of a place is asked for once: from what holds on all ways to it. So the questions
/// are at most the clauses times the uses of places. What holds on some of the ways only is not
/// used, as for `s` in `c ==> (a ==> s) && (b ==> s)`, where `s` is a conjunction and `a` and
/// `b` each imply it.
///
/// Both arms of `c ? a : b` have to be proved, as both sides of `a && b` have to. So a choice
/// adds the places of its arms, and does not double those of the parts that the arms share.
/// What is assumed is not taken apart: `a || b ==> d` does not become `a ==> d` and
/// `b ==> d`, which would be a case split.
pub(super) struct Parts {
    /// Those with several places, each before the parts it is made of.
    parts: Vec<Part>,
    /// Where the part that is to show a fact is in `parts`.
    position: HashMap<Fact, usize>,
}

struct Part {
    fact: Fact,
    /// The ways to take this part apart. It holds if all uses in one of them do.
    forms: Vec<Form>,
}

type Form = Vec<Use>;

struct Use {
    /// What holds here in addition to what holds at the part that is taken apart.
    under: Vec<Fact>,
    part: Fact,
}

impl Parts {
    /// The parts of `goal`, which is not assumed to be false yet: a class of known value has
    /// none.
    pub(super) fn of(graph: &EGraph, goal: Id) -> Self {
        let goal = (graph.find(goal), true);
        let mut forms: HashMap<Fact, Vec<Form>> = HashMap::default();
        // Depth first: a part is `done` after all that it is made of.
        let mut done = Vec::new();
        let mut several = HashSet::default();
        let mut stack = vec![(goal, false)];
        while let Some((part, visited)) = stack.pop() {
            if visited {
                // A part with one place is one: it fails where that does.
                let is_place = |used: &Use| !several.contains(&used.part);
                if !(forms[&part].iter()).all(|form| form.len() == 1 && is_place(&form[0])) {
                    several.insert(part);
                    done.push(part);
                }
                continue;
            }
            let Entry::Vacant(entry) = forms.entry(part) else {
                continue;
            };
            let is_text = graph.is_connective(part.0) || part == goal && graph.is_contract(part.0);
            let of_part = entry.insert(match is_text {
                true => forms_of(graph, part),
                false => Vec::new(),
            });
            if !of_part.is_empty() {
                stack.push((part, true));
                stack.extend(of_part.iter().flatten().map(|used| (used.part, false)));
            }
        }
        done.reverse();
        let position: HashMap<Fact, usize> = done
            .iter()
            .enumerate()
            .map(|(i, &part)| (part, i))
            .collect();

        let part = |fact| Part {
            fact,
            forms: forms.remove(&fact).expect("a part was taken apart"),
        };
        let parts = done.into_iter().map(part).collect();
        Self { parts, position }
    }

    /// Whether the goal holds, by asking `refute` whether what is known at a place contradicts
    /// that the goal fails there, until the answer is no for one that is needed. The caller has
    /// asked for the goal as a whole, so there is nothing left to ask if that is one place.
    pub(super) fn hold(&self, mut refute: impl FnMut(&[Fact]) -> bool) -> bool {
        let Some(goal) = self.parts.first() else {
            return false;
        };
        // If a clause fails, it does where it stands first, and those before it hold.
        let mut seen = HashSet::default();
        let mut clauses = vec![(goal.fact, Vec::new())];
        while let Some((clause, before)) = clauses.pop() {
            if !seen.insert(clause) {
                continue;
            }
            let holds = match self.position.get(&clause) {
                None => refute(&[&before[..], &[(clause.0, !clause.1)]].concat()),
                Some(&at) => match &self.parts[at].forms[..] {
                    // `a && b`, where `b` is to hold if `a` does, or a negation.
                    [form] if form[0].under.is_empty() => {
                        clauses.extend(form.iter().rev().map(|used| {
                            let before = before.iter().chain(&used.under).copied();
                            (used.part, before.collect())
                        }));
                        continue;
                    }
                    _ => self.clause_holds(at, before, &mut refute),
                },
            };
            if !holds {
                return false;
            }
        }
        true
    }

    /// What holds on every way from the part `clause` to each part below it, where that and
    /// each part on the way fail. Not what holds on one of them: if the clause fails, it can be
    /// on another.
    fn known(&self, clause: usize, before: Vec<Fact>) -> Vec<Option<HashSet<Fact>>> {
        let mut known: Vec<Option<HashSet<Fact>>> = vec![None; self.parts.len()];
        known[clause] = Some(before.into_iter().collect());
        for (at, part) in self.parts.iter().enumerate().skip(clause) {
            let Some(mut here) = known[at].take() else {
                continue;
            };
            here.insert((part.fact.0, !part.fact.1));
            for used in part.forms.iter().flatten() {
                let Some(&to) = self.position.get(&used.part) else {
                    continue;
                };
                // The `ite` of a class without a name was built from older terms, so there is
                // no way back to it.
                assert!(to > at, "a part of a goal contains itself");
                let way = here.iter().chain(&used.under).copied();
                known[to] = Some(match known[to].take() {
                    None => way.collect(),
                    Some(other) => way.filter(|fact| other.contains(fact)).collect(),
                });
            }
            known[at] = Some(here);
        }
        known
    }

    /// Whether the part `clause` holds where all of `before` does.
    fn clause_holds(
        &self,
        clause: usize,
        before: Vec<Fact>,
        mut refute: impl FnMut(&[Fact]) -> bool,
    ) -> bool {
        let known = self.known(clause, before);
        let mut holds: Vec<Option<bool>> = vec![None; self.parts.len()];
        // Which use of which form of a part comes next.
        let mut open = vec![(clause, 0, 0)];
        while let Some((at, form, next)) = open.pop() {
            let part = &self.parts[at];
            let Some(uses) = part.forms.get(form) else {
                holds[at] = Some(false);
                continue;
            };
            let Some(used) = uses.get(next) else {
                holds[at] = Some(true);
                continue;
            };
            let used_holds = match self.position.get(&used.part) {
                Some(&to) => match holds[to] {
                    Some(holds) => holds,
                    None => {
                        open.extend([(at, form, next), (to, 0, 0)]);
                        continue;
                    }
                },
                // That the only use in a form fails is that the part does.
                None if at == 0 && uses.len() == 1 => false,
                None => {
                    let fails = (used.part.0, !used.part.1);
                    let known = known[at].iter().flatten();
                    let facts = known.chain(&used.under).chain([&fails]);
                    refute(&facts.copied().collect::<Vec<_>>())
                }
            };
            open.push(match used_holds {
                true => (at, form, next + 1),
                false => (at, form + 1, 0),
            });
        }
        holds[clause] == Some(true)
    }
}

/// The ways to take apart that `id` is `value`: one, or two for `c || other`. None if its
/// value is known.
///
/// None either if the graph knows several connectives that `id` equals. A quantifier can give
/// a class `2^n` of them, and each would be another way to prove the goal.
fn forms_of(graph: &EGraph, (id, value): Fact) -> Vec<Form> {
    if graph.truth(id).is_some() {
        return Vec::new();
    }
    let [[c, then, other]] = graph.ites(id)[..] else {
        return Vec::new();
    };
    let where_c = |holds, arm| Use {
        under: vec![(c, holds)],
        part: (arm, value),
    };
    let is = |holds| Use {
        under: vec![],
        part: (c, holds),
    };
    // Whether an arm is `value`, if that is known.
    let fits = |arm| graph.truth(arm).map(|known| known == value);
    match [then, other].map(fits) {
        [Some(true), Some(false)] => vec![vec![is(true)]],
        [Some(false), Some(true)] => vec![vec![is(false)]],
        [Some(true), _] => {
            // `c || other` holds for either of them.
            let or_c = Use {
                under: vec![(other, !value)],
                part: (c, true),
            };
            vec![vec![where_c(false, other)], vec![or_c]]
        }
        [_, Some(true)] => vec![vec![where_c(true, then)]],
        [_, Some(false)] => vec![vec![is(true), where_c(true, then)]],
        [Some(false), _] => vec![vec![is(false), where_c(false, other)]],
        [None, None] => vec![vec![where_c(true, then), where_c(false, other)]],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify::{
        egraph::{FALSE, TRUE},
        func_registry::FuncRegistry,
        lang::{FuncId, Symbolic},
    };
    use crate::vmir::{BinOp, Literal};

    const VARIABLES: usize = 6;

    /// Formulas over [`VARIABLES`] variables. Each has a bit for every assignment to them.
    struct Formulas {
        graph: EGraph<'static>,
        value: HashMap<Id, u64>,
        variables: [Id; VARIABLES],
        /// Where everything holds that is assumed.
        assumed: u64,
    }

    impl Formulas {
        fn new() -> Self {
            let mut graph = EGraph::new(FuncRegistry::empty().symbols(), &[]);
            let variables = std::array::from_fn(|i| graph.add(Symbolic::Fresh(i as u32)));
            let mut value: HashMap<Id, u64> = [(TRUE, u64::MAX), (FALSE, 0)].into_iter().collect();
            for (i, &id) in variables.iter().enumerate() {
                let bits = (0..64).filter(|assignment| assignment >> i & 1 == 1);
                value.insert(id, bits.fold(0, |bits, assignment| bits | 1 << assignment));
            }
            Self {
                graph,
                value,
                variables,
                assumed: u64::MAX,
            }
        }

        fn ite(&mut self, c: Id, then: Id, other: Id) -> Id {
            let [c_, then_, other_] = [c, then, other].map(|id| self.value[&id]);
            let id = self.graph.add(Symbolic::Ite([c, then, other]));
            self.value.insert(id, c_ & then_ | !c_ & other_);
            id
        }

        fn assume_equal(&mut self, a: Id, b: Id) {
            self.assumed &= !(self.value[&a] ^ self.value[&b]);
            self.graph.union(a, b);
            self.graph.rebuild();
        }

        /// Whether `goal` is proved if a place is refuted whenever its facts exclude each
        /// other.
        fn prove(&self, goal: Id) -> bool {
            Parts::of(&self.graph, goal).hold(|facts| {
                let holds = |(id, holds): &Fact| match holds {
                    true => self.value[id],
                    false => !self.value[id],
                };
                facts
                    .iter()
                    .fold(self.assumed, |all, fact| all & holds(fact))
                    == 0
            })
        }
    }

    #[test]
    fn a_goal_that_fails_is_left_at_the_first_place() {
        let mut f = Formulas::new();
        let goal = (f.variables.into_iter()).fold(TRUE, |all, part| f.ite(part, all, FALSE));
        let mut asked = 0;
        let holds = Parts::of(&f.graph, goal).hold(|_| {
            asked += 1;
            asked < 3
        });
        assert_eq!((holds, asked), (false, 3));
    }

    /// Each level uses the one below it twice, so there are `2^n` ways down to the last. The
    /// first level has two clauses with the others below them.
    #[test]
    fn a_shared_part_is_taken_apart_once() {
        let refutations = |levels: usize| {
            let mut f = Formulas::new();
            let [a, b, p, q, mut below, _] = f.variables;
            for _ in 0..levels {
                let [left, right] = [(a, p), (b, q)].map(|(c, d)| {
                    let guarded = f.ite(c, below, TRUE);
                    f.ite(guarded, d, FALSE)
                });
                below = f.ite(left, right, FALSE);
            }
            let mut asked = 0;
            Parts::of(&f.graph, below).hold(|_| {
                asked += 1;
                true
            });
            asked
        };
        assert_eq!([10, 20, 40].map(refutations), [42, 82, 162]);
    }

    /// Both arms of each choice use the two choices of the level below.
    #[test]
    fn parts_that_the_arms_of_a_choice_share_are_taken_apart_once() {
        let refutations = |levels: usize| {
            let mut f = Formulas::new();
            let [a, b, c, d, mut x, mut y] = f.variables;
            for _ in 0..levels {
                let both = f.ite(x, y, FALSE);
                let [left, right] = [c, d].map(|part| f.ite(both, part, FALSE));
                [x, y] = [a, b].map(|guard| f.ite(guard, left, right));
            }
            let mut asked = 0;
            Parts::of(&f.graph, x).hold(|_| {
                asked += 1;
                true
            });
            asked
        };
        assert_eq!([10, 20, 40].map(refutations), [22, 42, 82]);
    }

    /// What holds on every way to a shared part is assumed there, and nothing else.
    #[test]
    fn a_place_knows_what_holds_on_every_way_to_it() {
        let mut f = Formulas::new();
        let [a, b, c, x, y, _] = f.variables;
        let both = f.ite(x, y, FALSE);
        let [under_a, under_b] = [a, b].map(|guard| f.ite(guard, both, TRUE));
        let conjunction = f.ite(under_a, under_b, FALSE);
        let goal = f.ite(c, conjunction, TRUE);
        let fail = [both, conjunction, goal].map(|part| (part, false));
        let mut places = Vec::new();
        Parts::of(&f.graph, goal).hold(|facts| {
            let mut facts = facts.to_vec();
            facts.sort_by_key(|(id, _)| *id);
            places.push(facts);
            true
        });
        let first = [&[(c, true), (x, false)], &fail[..]].concat();
        let second = [&[(c, true), (x, true), (y, false)], &fail[..]].concat();
        assert_eq!(places, [first, second]);
    }

    /// `x && y` holds at each of its uses for a reason that is not known at the other. What is
    /// known at one of them only is not used, or the goal would be proved if only one holds.
    #[test]
    fn what_holds_on_one_way_to_a_place_is_not_known_there() {
        let mut f = Formulas::new();
        let [a, b, c, x, y, _] = f.variables;
        let shared = f.ite(x, y, FALSE);
        let [under_a, under_b] = [a, b].map(|guard| f.ite(guard, shared, TRUE));
        let both = f.ite(under_a, under_b, FALSE);
        let goal = f.ite(c, both, TRUE);
        let hold = |goal| {
            let mut asked = 0;
            let holds = Parts::of(&f.graph, goal).hold(|facts| {
                asked += 1;
                facts.contains(&(a, true)) || facts.contains(&(b, true))
            });
            (holds, asked)
        };
        assert_eq!(hold(goal), (false, 1));
        // Here they are two clauses, and each is a goal of its own.
        assert_eq!(hold(both), (true, 4));
    }

    /// `2^n` ways lead to `x` and `y` through the clauses of the goal.
    #[test]
    fn a_clause_is_asked_for_where_it_stands_first() {
        let questions = |levels: usize| {
            let mut f = Formulas::new();
            let [a, b, x, y, ..] = f.variables;
            let mut goal = f.ite(x, y, FALSE);
            for _ in 0..levels {
                let [left, right] = [a, b].map(|part| f.ite(goal, part, FALSE));
                goal = f.ite(left, right, FALSE);
            }
            let mut asked = 0;
            Parts::of(&f.graph, goal).hold(|_| {
                asked += 1;
                true
            });
            asked
        };
        assert_eq!([1, 10, 40].map(questions), [4; 3]);
    }

    /// Whatever a call, a comparison or a variable in the goal is known to equal, it stays one
    /// place, and so does a formula that equals another one.
    #[test]
    fn only_the_goal_as_it_is_written_is_taken_apart() {
        type Piece = fn(&mut EGraph, Id) -> Id;
        let pieces: [Piece; 4] = [
            |_, x| x,
            |graph, x| graph.add(Symbolic::FuncApp(FuncId(0), Box::new([]), [x].into())),
            |graph, x| {
                let one = graph.add(Symbolic::Lit(Literal::Int(1.into())));
                graph.add(Symbolic::Binary(BinOp::LtI, [x, one]))
            },
            |graph, x| {
                let y = graph.add(Symbolic::Fresh(1));
                graph.add(Symbolic::Ite([x, y, FALSE]))
            },
        ];
        let parts = |piece: Piece, equal: u32| {
            let mut graph = EGraph::new(FuncRegistry::empty().symbols(), &[]);
            let [a, x] = [0, 2].map(|n| graph.add(Symbolic::Fresh(n)));
            let piece = piece(&mut graph, x);
            for i in 0..equal {
                let [p, q] = [0, 1].map(|n| graph.add(Symbolic::Fresh(3 + 2 * i + n)));
                let term = graph.add(Symbolic::Ite([p, q, FALSE]));
                graph.union(piece, term);
            }
            let goal = graph.add(Symbolic::Ite([a, piece, FALSE]));
            graph.rebuild();
            Parts::of(&graph, goal).parts.len()
        };
        let parts = pieces.map(|piece| [0, 1, 20].map(|equal| parts(piece, equal)));
        assert_eq!(parts, [[1; 3], [1; 3], [1; 3], [2, 1, 1]]);
    }

    #[test]
    fn a_part_is_found_however_the_goal_is_written() {
        let mut f = Formulas::new();
        let [a, b, c, ..] = f.variables;
        let both = f.ite(a, b, FALSE);
        let [not_a, not_b] = [a, b].map(|id| f.ite(id, FALSE, TRUE));
        let either = f.ite(not_a, TRUE, not_b);
        let neither = f.ite(either, FALSE, TRUE);
        let not_both = f.ite(both, FALSE, TRUE);
        let goals = [
            both,
            neither,
            f.ite(not_both, FALSE, TRUE),
            f.ite(either, c, TRUE),
            f.ite(both, TRUE, c),
            f.ite(c, TRUE, both),
            f.ite(c, both, TRUE),
            f.ite(c, neither, TRUE),
            f.ite(c, a, b),
            f.ite(c, both, not_a),
        ];
        let asked = goals.map(|goal| {
            let mut asked = 0;
            Parts::of(&f.graph, goal).hold(|_| {
                asked += 1;
                true
            });
            asked
        });
        // The fourth is `!a || !b ==> c`: its condition is not taken apart.
        assert_eq!(asked, [2, 2, 2, 0, 2, 2, 2, 2, 2, 3]);
    }

    /// No goal is proved that is false for a single assignment.
    #[test]
    fn what_is_proved_holds() {
        let mut seed = 1u64;
        let mut below = |n: usize| {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (seed >> 33) as usize % n
        };
        let mut proved = 0;
        for _ in 0..1_000 {
            let mut f = Formulas::new();
            let mut formulas = f.variables.to_vec();
            for _ in 0..12 {
                let [a, b, c] = [(); 3].map(|()| formulas[below(formulas.len())]);
                formulas.push(match below(9) {
                    0..=2 => f.ite(a, b, FALSE),
                    3 | 4 => f.ite(a, b, TRUE),
                    5 => f.ite(a, TRUE, b),
                    6 => f.ite(a, FALSE, b),
                    7 => f.ite(a, b, c),
                    _ => f.ite(a, FALSE, TRUE),
                });
                if below(6) == 0 {
                    f.assume_equal(a, b);
                }
            }
            let goal = formulas[formulas.len() - 1];
            f.assumed &= f.value[&goal] | 1 << below(64);
            if f.prove(goal) {
                proved += 1;
                assert_eq!(f.assumed & !f.value[&goal], 0);
            }
        }
        assert!(proved > 100, "only {proved} goals tell something");
    }
}
