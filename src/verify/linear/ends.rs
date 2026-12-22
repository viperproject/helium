//! Decides a comparison between numbers that depend on conditions, such as
//! `0 < p - (c ? p / 2 : 0)`, without asking whether `c` holds.
//!
//! A conditional is at least the smaller of its arms and at most the larger. With one
//! unknown `x`, the least that `b - a` can be is built from lines in `x` by adding and
//! by taking the smaller of two, which gives a concave function of `x`. Such a function
//! is nowhere lower than at the ends of an interval, so `a < b` needs a look at only the
//! two ends of what `x` can be. That takes one pass over the terms, however many
//! conditions there are.
//!
//! Incomplete where a conditional or its condition occurs twice: each occurrence takes
//! its worst arm on its own, so `(c ? p : 0) + (c ? 0 : p)` is only known to be at least
//! `0`.

use std::ops::{Add, Sub};

use num::{BigRational, One, Signed, Zero};

use super::{Bounds, Comparison, Equation, Lines};
use crate::dhash::{HashMap, HashSet};
use crate::verify::egraph::{Id, Node};

/// Every number below some comparisons as a function of at most one unknown.
#[derive(Default)]
pub(super) struct Ends {
    /// Each after the ones it is computed from.
    steps: Vec<Step>,
    /// The step that computes each class.
    of: HashMap<Id, usize>,
}

struct Step {
    is: Is,
    /// The unknown it depends on, if any.
    unknown: Option<Id>,
}

/// How to compute a number from those of earlier steps.
#[derive(Clone)]
enum Is {
    Constant(BigRational),
    Unknown,
    /// `k * n + c`.
    Line(BigRational, usize, BigRational),
    Sum(usize, usize),
    Difference(usize, usize),
    /// One of the two.
    Either(usize, usize),
}

/// `k * n + c` for a number `n` larger than any other: how a number behaves at an end.
/// `k` is zero if the end is finite. The derived order compares `k` first.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct AtEnd {
    k: BigRational,
    c: BigRational,
}

impl AtEnd {
    fn number(c: BigRational) -> Self {
        AtEnd {
            k: BigRational::zero(),
            c,
        }
    }

    fn infinite(k: BigRational) -> Self {
        AtEnd {
            k,
            c: BigRational::zero(),
        }
    }

    fn scaled(&self, by: &BigRational) -> Self {
        AtEnd {
            k: &self.k * by,
            c: &self.c * by,
        }
    }
}

impl Add for &AtEnd {
    type Output = AtEnd;
    fn add(self, o: &AtEnd) -> AtEnd {
        AtEnd {
            k: &self.k + &o.k,
            c: &self.c + &o.c,
        }
    }
}

impl Sub for &AtEnd {
    type Output = AtEnd;
    fn sub(self, o: &AtEnd) -> AtEnd {
        AtEnd {
            k: &self.k - &o.k,
            c: &self.c - &o.c,
        }
    }
}

/// The least and the greatest a number can be at one end of its unknown.
type Range = (AtEnd, AtEnd);

impl Ends {
    pub(super) fn new(lines: &Lines<'_>, comparisons: &[Comparison]) -> Self {
        let mut ends = Ends::default();
        let mut opened = HashSet::default();
        // Whether what a class is computed from was opened already.
        let mut open: Vec<(Id, bool)> = comparisons
            .iter()
            .flat_map(|c| [(lines.g.find(c.a), false), (lines.g.find(c.b), false)])
            .collect();
        while let Some((x, ready)) = open.pop() {
            if ready {
                let step = ends.step(lines, x);
                ends.of.insert(x, ends.steps.len());
                ends.steps.push(step);
            } else if opened.insert(x) {
                open.push((x, true));
                open.extend(below(lines, x).into_iter().map(|y| (y, false)));
            }
        }
        ends
    }

    /// How to compute `x`. A class that needs itself, or two unknowns, is an unknown of
    /// its own.
    fn step(&self, lines: &Lines<'_>, x: Id) -> Step {
        let of = |x: Id| self.of.get(&x).copied();
        let line = &lines.of[&x];
        let is = match &line.x {
            None => Some(Is::Constant(line.c.clone())),
            Some((k, y)) if y.class != x => {
                of(y.class).map(|y| Is::Line(k.clone(), y, line.c.clone()))
            }
            Some(_) => None,
        };
        let terms = lines.g.members(x).filter_map(|n| {
            if let Node::Ite([_, t, e]) = n {
                return Some(Is::Either(of(lines.g.find(t))?, of(lines.g.find(e))?));
            }
            Some(match lines.equation(x, n)?.0 {
                Equation::Sum([sum, a, b]) if sum == x => Is::Sum(of(a)?, of(b)?),
                Equation::Sum([a, _, b]) => Is::Difference(of(a)?, of(b)?),
                Equation::Scaled([whole, part], k) if whole == x => {
                    Is::Line(k, of(part)?, BigRational::zero())
                }
                Equation::Scaled([whole, _], k) => {
                    Is::Line(k.recip(), of(whole)?, BigRational::zero())
                }
            })
        });
        is.into_iter()
            .chain(terms)
            .find_map(|is| {
                let unknown = match is {
                    Is::Constant(_) => None,
                    Is::Unknown => Some(x),
                    Is::Line(_, a, _) => self.steps[a].unknown,
                    Is::Sum(a, b) | Is::Difference(a, b) | Is::Either(a, b) => self.shared(a, b)?,
                };
                Some(Step { is, unknown })
            })
            .unwrap_or(Step {
                is: Is::Unknown,
                unknown: Some(x),
            })
    }

    /// The unknown two steps depend on. `None` if they depend on two.
    fn shared(&self, a: usize, b: usize) -> Option<Option<Id>> {
        match (self.steps[a].unknown, self.steps[b].unknown) {
            (Some(x), Some(y)) if x != y => None,
            (x, y) => Some(x.or(y)),
        }
    }

    fn sides(&self, lines: &Lines<'_>, c: &Comparison) -> [usize; 2] {
        [c.a, c.b].map(|x| self.of[&lines.g.find(x)])
    }

    /// Whether `c` depends on at most one unknown.
    pub(super) fn covers(&self, lines: &Lines<'_>, c: &Comparison) -> bool {
        let [a, b] = self.sides(lines, c);
        self.shared(a, b).is_some()
    }

    /// Whether one of `goals` holds for every number within `bounds`.
    pub(super) fn any_holds(
        &self,
        lines: &Lines<'_>,
        goals: &[Comparison],
        bounds: &HashMap<Id, Bounds>,
    ) -> bool {
        let low = self.ranges(|x| {
            let low = bounds.get(&x).and_then(|b| b.low.as_ref());
            low.map_or_else(
                || AtEnd::infinite(-BigRational::one()),
                |(at, _)| AtEnd::number(at.clone()),
            )
        });
        let high = self.ranges(|x| {
            let high = bounds.get(&x).and_then(|b| b.high.as_ref());
            high.map_or_else(
                || AtEnd::infinite(BigRational::one()),
                |(at, _)| AtEnd::number(at.clone()),
            )
        });
        goals.iter().any(|goal| {
            let [a, b] = self.sides(lines, goal);
            let Some(unknown) = self.shared(a, b) else {
                return false;
            };
            let zero = AtEnd::number(BigRational::zero());
            let [low, high] = [&low, &high].map(|at| (&at[b].0 - &at[a].1).cmp(&zero));
            if low.is_lt() || high.is_lt() {
                return false;
            }
            // Concave and nowhere negative: if it is positive at one end, only the other
            // end itself can be zero.
            let of_x = unknown.and_then(|x| bounds.get(&x));
            let reached = |end: Option<&(BigRational, bool)>| end.is_some_and(|(_, out)| !out);
            let low_is_zero = low.is_eq() && of_x.is_some_and(|b| reached(b.low.as_ref()));
            let high_is_zero = high.is_eq() && of_x.is_some_and(|b| reached(b.high.as_ref()));
            !goal.strict || !(low.is_eq() && high.is_eq() || low_is_zero || high_is_zero)
        })
    }

    /// The range of each step where each unknown is `end` of it.
    fn ranges(&self, end: impl Fn(Id) -> AtEnd) -> Vec<Range> {
        let mut out: Vec<Range> = Vec::with_capacity(self.steps.len());
        for step in &self.steps {
            let range = match &step.is {
                Is::Constant(c) => {
                    let c = AtEnd::number(c.clone());
                    (c.clone(), c)
                }
                Is::Unknown => {
                    let x = step.unknown.expect("an unknown depends on itself");
                    (end(x), end(x))
                }
                Is::Line(k, n, c) => {
                    let (least, greatest) = &out[*n];
                    let at = |n: &AtEnd| &n.scaled(k) + &AtEnd::number(c.clone());
                    if k.is_negative() {
                        (at(greatest), at(least))
                    } else {
                        (at(least), at(greatest))
                    }
                }
                Is::Sum(a, b) => (&out[*a].0 + &out[*b].0, &out[*a].1 + &out[*b].1),
                Is::Difference(a, b) => (&out[*a].0 - &out[*b].1, &out[*a].1 - &out[*b].0),
                Is::Either(a, b) => {
                    let (a, b) = (&out[*a], &out[*b]);
                    ((&a.0).min(&b.0).clone(), (&a.1).max(&b.1).clone())
                }
            };
            out.push(range);
        }
        out
    }
}

/// The classes `x` can be computed from.
fn below(lines: &Lines<'_>, x: Id) -> Vec<Id> {
    match &lines.of[&x].x {
        None => Vec::new(),
        Some((_, y)) if y.class != x => vec![y.class],
        Some(_) => {
            let mut out = Vec::new();
            for n in lines.g.members(x) {
                if let Node::Ite([_, t, e]) = n {
                    out.extend([t, e].map(|a| lines.g.find(a)));
                } else if let Some((equation, _)) = lines.equation(x, n) {
                    out.extend(equation.classes().iter().filter(|y| **y != x));
                }
            }
            out
        }
    }
}
