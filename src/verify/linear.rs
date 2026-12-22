//! Decides a comparison from the bounds of **one** unknown.
//!
//! Every number is written as `k * x + c` ([`Line`]), with `k` and `c` known: `p / 6`
//! is `1/6 * p`, and `p - p / 6` is `5/6 * p`. A sum of two unknowns is an unknown of
//! its own. If the two sides of the goal share their unknown, the bounds the known
//! comparisons put on it decide the goal. So they do if the sides are conditionals whose
//! arms share one ([`ends`]). Any other goal is not decided here.
//!
//! The known comparisons ([`Known`]) are those the graph has decided, which always
//! hold, and those of the path condition. Nothing is written to the graph, nothing is
//! assumed and no case is split.
//!
//! Incomplete by design. It does not chain comparisons: `i < j` and `j < n` do not give
//! `i < n`. It uses an equality only once the graph has merged its two sides. The other
//! tiers and Z3 get what is left.

use std::collections::BTreeMap;

use num::{BigRational, One, Signed, Zero};

use crate::dhash::{HashMap, HashSet};
use crate::verify::egraph::{EGraph, FALSE, Id, Node, TRUE};
use crate::vmir::{BinOp, Literal, Polarity};

mod ends;

use ends::Ends;

/// What a proof used, and so where the goal holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Proof {
    /// Only what the graph has decided.
    Always,
    /// Also the path condition.
    UnderPc,
}

/// Whether `goal` follows from the comparisons `g` has decided, or from them and `pc`.
pub(crate) fn prove(
    g: &EGraph,
    goal: Id,
    pc: impl Iterator<Item = (Id, Polarity)>,
) -> Option<Proof> {
    // Any one of these proves the goal, and one bound of its unknown decides each.
    let mut goals: Vec<Comparison> = Vec::new();
    // Many terms can negate one class: every decided condition, if `goal` is `false`.
    let mut negated_classes = HashSet::default();
    for n in g.members(goal) {
        goals.extend(less_than(n, true));
        if let Some(c) = negated(g, n)
            && negated_classes.insert(g.find(c))
        {
            goals.extend(g.members(c).filter_map(|n| less_than(n, false)));
        }
    }
    // Reading the facts is the bulk of the work, so not for a goal about two unknowns.
    let own = Lines::new(g, goals.iter());
    let ends = Ends::new(&own, &goals);
    goals.retain(|c| own.positive(c).is_some() || ends.covers(&own, c));
    if goals.is_empty() {
        return None;
    }
    let mut known = Known {
        g,
        read: HashSet::default(),
    };
    let decided = known.comparisons(vec![(TRUE, true), (FALSE, false)]);
    let assumed = pc.map(|(x, polarity)| (x, polarity == Polarity::Positive));
    let assumed = known.comparisons(assumed.collect());

    let lines = Lines::new(g, goals.iter().chain(&decided).chain(&assumed));
    let ends = Ends::new(&lines, &goals);
    let mut bounds = HashMap::default();
    for (facts, proof) in [(decided, Proof::Always), (assumed, Proof::UnderPc)] {
        for fact in facts.iter().filter_map(|c| lines.positive(c)) {
            fact.bound(&mut bounds);
        }
        let mut on_one_line = goals.iter().filter_map(|c| lines.positive(c));
        if on_one_line.any(|goal| goal.holds(&bounds)) || ends.any_holds(&lines, &goals, &bounds) {
            return Some(proof);
        }
    }
    None
}

/// `a < b`, or `a <= b` if not `strict`.
struct Comparison {
    a: Id,
    b: Id,
    strict: bool,
    /// Whether the two are integers.
    int: bool,
}

/// What it means for `n` to be `is`, if it is a `<`.
fn less_than(n: Node<'_>, is: bool) -> Option<Comparison> {
    let Node::Bin(op @ (BinOp::LtI | BinOp::LtR), [a, b]) = n else {
        return None;
    };
    let (a, b) = if is { (a, b) } else { (b, a) };
    Some(Comparison {
        a,
        b,
        strict: is,
        int: op == BinOp::LtI,
    })
}

/// `c`, if `n` is `!c`.
fn negated(g: &EGraph, n: Node<'_>) -> Option<Id> {
    match n {
        Node::Ite([c, t, e]) if g.truth(t) == Some(false) && g.truth(e) == Some(true) => Some(c),
        _ => None,
    }
}

/// Reads comparisons off booleans whose value is known.
struct Known<'g> {
    g: &'g EGraph,
    /// The classes read, and the value each was read for.
    read: HashSet<(Id, bool)>,
}

impl Known<'_> {
    /// The comparisons that follow from each boolean in `open` having its value and
    /// were not returned before.
    ///
    /// `a && b`, `a || b`, `!a` and `a ==> b` are `ite`s. One that is `v` while an arm
    /// is `!v` took the other arm, so its condition and that arm are known too. The
    /// rules would derive the same, but have not run yet on what was just assumed.
    fn comparisons(&mut self, mut open: Vec<(Id, bool)>) -> Vec<Comparison> {
        let g = self.g;
        let mut out = Vec::new();
        while let Some((x, is)) = open.pop() {
            if !self.read.insert((g.find(x), is)) {
                continue;
            }
            for n in g.members(x) {
                out.extend(less_than(n, is));
                if let Node::Ite([c, t, e]) = n {
                    if g.truth(t) == Some(!is) {
                        open.extend([(c, false), (e, is)]);
                    } else if g.truth(e) == Some(!is) {
                        open.extend([(c, true), (t, is)]);
                    }
                }
            }
        }
        out
    }
}

/// A class that stands for itself.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Unknown {
    class: Id,
    int: bool,
}

/// `k * x + c`, or just `c`. `k` is not zero.
#[derive(Clone, Debug, PartialEq)]
struct Line {
    x: Option<(BigRational, Unknown)>,
    c: BigRational,
}

impl Line {
    fn constant(c: BigRational) -> Self {
        Line { x: None, c }
    }

    fn scaled(&self, by: &BigRational) -> Self {
        let x = self.x.as_ref().filter(|_| !by.is_zero());
        Line {
            x: x.map(|(k, x)| (k * by, *x)),
            c: &self.c * by,
        }
    }

    /// `None` if the two have different unknowns.
    fn plus(&self, o: &Line) -> Option<Self> {
        let x = match (&self.x, &o.x) {
            (Some((k, x)), Some((l, y))) => {
                if x != y {
                    return None;
                }
                Some((k + l, *x)).filter(|(k, _)| !k.is_zero())
            }
            (x, y) => x.as_ref().or(y.as_ref()).cloned(),
        };
        Some(Line {
            x,
            c: &self.c + &o.c,
        })
    }

    fn minus(&self, o: &Line) -> Option<Self> {
        self.plus(&o.scaled(&-BigRational::one()))
    }
}

/// What a term says about its class and its operands.
#[derive(Clone)]
enum Equation {
    /// The first is the sum of the others.
    Sum([Id; 3]),
    /// The first is the second times a literal of the graph. Never times a class that
    /// merely has a constant line: squaring one again and again would double the
    /// digits of the numbers each time.
    Scaled([Id; 2], BigRational),
}

impl Equation {
    fn classes(&self) -> &[Id] {
        match self {
            Equation::Sum(classes) => classes,
            Equation::Scaled(classes, _) => classes,
        }
    }
}

/// The line of each class below some comparisons.
struct Lines<'g> {
    g: &'g EGraph,
    of: HashMap<Id, Line>,
}

impl<'g> Lines<'g> {
    /// Finds the lines by solving equations that have one class left without a line. A
    /// class becomes an unknown of its own only when there is no such equation. So
    /// classes that define each other need no care, and an equation is looked at once
    /// for each of its classes.
    fn new<'c>(g: &'g EGraph, comparisons: impl Iterator<Item = &'c Comparison>) -> Self {
        let mut lines = Lines {
            g,
            of: HashMap::default(),
        };
        let mut equations: Vec<Equation> = Vec::new();
        // The equations each class is in.
        let mut uses: HashMap<Id, Vec<usize>> = HashMap::default();
        // Every class, and whether it is an integer.
        let mut classes: BTreeMap<Id, bool> = BTreeMap::new();
        let mut open: Vec<(Id, bool)> = comparisons
            .flat_map(|c| [(c.a, c.int), (c.b, c.int)])
            .collect();
        while let Some((x, int)) = open.pop() {
            let x = g.find(x);
            if classes.insert(x, int).is_some() || lines.literal(x).is_some() {
                continue;
            }
            for n in g.members(x) {
                if let Node::Ite([_, t, e]) = n {
                    open.extend([(t, int), (e, int)]);
                }
                let Some((equation, int)) = lines.equation(x, n) else {
                    continue;
                };
                for class in equation.classes() {
                    uses.entry(*class).or_default().push(equations.len());
                    if *class != x {
                        open.push((*class, int));
                    }
                }
                equations.push(equation);
            }
        }

        let literals: Vec<_> = classes
            .keys()
            .filter_map(|x| Some((*x, Line::constant(lines.literal(*x)?))))
            .collect();
        // The oldest class first: terms are built from older ones.
        let unknowns = classes.iter().map(|(class, int)| {
            let x = Unknown {
                class: *class,
                int: *int,
            };
            let line = Line {
                x: Some((BigRational::one(), x)),
                c: BigRational::zero(),
            };
            (*class, line)
        });
        for (class, line) in literals.into_iter().chain(unknowns) {
            let mut found = vec![(class, line)];
            while let Some((class, line)) = found.pop() {
                if lines.of.contains_key(&class) {
                    continue;
                }
                lines.of.insert(class, line);
                let uses = uses.get(&class).into_iter().flatten();
                found.extend(uses.filter_map(|i| lines.solve(&equations[*i])));
            }
        }
        lines
    }

    fn literal(&self, x: Id) -> Option<BigRational> {
        match self.g.known(x)? {
            Literal::Int(i) => Some(BigRational::from_integer(i)),
            Literal::Real(r) => Some(r),
            _ => None,
        }
    }

    /// What `n`, a term of class `x`, says, and whether its operands are integers.
    fn equation(&self, x: Id, n: Node<'_>) -> Option<(Equation, bool)> {
        use BinOp::*;
        let (op, [a, b]) = match n {
            Node::Bin(op, args) => (op, args.map(|a| self.g.find(a))),
            Node::Cast(a) => {
                let same = Equation::Scaled([x, self.g.find(a)], BigRational::one());
                return Some((same, true));
            }
            _ => return None,
        };
        let equation = match op {
            AddI | AddR => Equation::Sum([x, a, b]),
            SubI | SubR => Equation::Sum([a, x, b]),
            MulI | MulR => match (self.literal(a), self.literal(b)) {
                (Some(k), _) => Equation::Scaled([x, b], k),
                (_, Some(k)) => Equation::Scaled([x, a], k),
                _ => return None,
            },
            // Nothing is known about a division by zero.
            DivR => Equation::Scaled([a, x], self.literal(b).filter(|k| !k.is_zero())?),
            _ => return None,
        };
        Some((equation, matches!(op, AddI | SubI | MulI)))
    }

    /// The class of `equation` that has no line, and the line the others give it, if
    /// there is one such class and they do.
    fn solve(&self, equation: &Equation) -> Option<(Id, Line)> {
        let mut without = equation
            .classes()
            .iter()
            .filter(|x| !self.of.contains_key(x));
        let (x, None) = (*without.next()?, without.next()) else {
            return None;
        };
        let line = |x: Id| self.of.get(&x);
        let found = match equation {
            Equation::Sum([sum, a, b]) if x == *sum => line(*a)?.plus(line(*b)?)?,
            Equation::Sum([sum, a, b]) => {
                line(*sum)?.minus(line(if x == *a { *b } else { *a })?)?
            }
            Equation::Scaled([whole, part], k) if x == *whole => line(*part)?.scaled(k),
            Equation::Scaled(_, k) if k.is_zero() => return None,
            Equation::Scaled([whole, _], k) => line(*whole)?.scaled(&k.recip()),
        };
        Some((x, found))
    }

    /// `c` as `b - a` being positive. `None` if the two have different unknowns.
    fn positive(&self, c: &Comparison) -> Option<Positive> {
        let line = |x: Id| &self.of[&self.g.find(x)];
        Some(Positive {
            line: line(c.b).minus(line(c.a))?,
            strict: c.strict,
        })
    }
}

/// `line > 0`, or `line >= 0` if not `strict`.
struct Positive {
    line: Line,
    strict: bool,
}

/// The tightest bounds of an unknown: a number, and whether it is excluded.
#[derive(Default)]
struct Bounds {
    low: Option<(BigRational, bool)>,
    high: Option<(BigRational, bool)>,
}

impl Positive {
    /// Take in the bound this fact puts on its unknown.
    fn bound(&self, bounds: &mut HashMap<Id, Bounds>) {
        let Some((k, x)) = &self.line.x else { return };
        let mut at = -&self.line.c / k;
        let mut excluded = self.strict;
        let is_low = k.is_positive();
        if x.int {
            at = match (is_low, excluded) {
                (true, true) => at.floor() + BigRational::one(),
                (true, false) => at.ceil(),
                (false, true) => at.ceil() - BigRational::one(),
                (false, false) => at.floor(),
            };
            excluded = false;
        }
        let of_x = bounds.entry(x.class).or_default();
        let new = (at, excluded);
        if is_low {
            // Of two equal bounds the one that excludes its number is the tighter.
            if of_x.low.as_ref().is_none_or(|old| new > *old) {
                of_x.low = Some(new);
            }
        } else if of_x
            .high
            .as_ref()
            .is_none_or(|old| (&new.0, !new.1) < (&old.0, !old.1))
        {
            of_x.high = Some(new);
        }
    }

    /// Whether it holds for every number within `bounds`.
    fn holds(&self, bounds: &HashMap<Id, Bounds>) -> bool {
        // The least value of the line, and whether it stays above that.
        let (least, above) = match &self.line.x {
            None => (self.line.c.clone(), false),
            Some((k, x)) => {
                let of_x = bounds.get(&x.class);
                let end = of_x.and_then(|b| {
                    if k.is_positive() {
                        b.low.as_ref()
                    } else {
                        b.high.as_ref()
                    }
                });
                let Some((at, excluded)) = end else {
                    return false;
                };
                (k * at + &self.line.c, *excluded)
            }
        };
        least.is_positive() || (least.is_zero() && (above || !self.strict))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify::egraph::tests::{fresh, graph};
    use crate::verify::lang::Symbolic;

    fn bin(g: &mut EGraph, op: BinOp, a: Id, b: Id) -> Id {
        g.add(Symbolic::Binary(op, [a, b]))
    }

    fn assume_less(g: &mut EGraph, a: Id, b: Id) {
        let less = bin(g, BinOp::LtI, a, b);
        g.union(less, TRUE);
    }

    fn always(g: &EGraph, goal: Id) -> bool {
        prove(g, goal, std::iter::empty()) == Some(Proof::Always)
    }

    /// A sum so deep that recursing over it would overflow the stack.
    #[test]
    fn deep_sum() {
        let mut g = graph();
        let one = g.add(Symbolic::Lit(Literal::Int(1.into())));
        let [x] = fresh(&mut g);
        let mut sum = x;
        for _ in 0..50_000 {
            sum = bin(&mut g, BinOp::AddI, sum, one);
        }
        let goal = bin(&mut g, BinOp::LtI, x, sum);
        let wrong = bin(&mut g, BinOp::LtI, sum, x);
        g.rebuild();
        assert!(always(&g, goal));
        assert!(!always(&g, wrong));
    }

    /// Borrow a part of `x` and give it back: `x` is also `(x - x / 6) + x / 6`, so the
    /// three classes define each other. The order they are found in must not matter.
    #[test]
    fn part_given_back() {
        for order in [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ] {
            let mut g = graph();
            let [zero, six] = [0, 6].map(|i: i64| {
                let i = BigRational::from_integer(i.into());
                g.add(Symbolic::Lit(Literal::Real(i)))
            });
            let [x] = fresh(&mut g);
            let part = bin(&mut g, BinOp::DivR, x, six);
            let rest = bin(&mut g, BinOp::SubR, x, part);
            let whole = bin(&mut g, BinOp::AddR, rest, part);
            g.union(x, whole);
            let positive = bin(&mut g, BinOp::LtR, zero, x);
            g.union(positive, TRUE);
            let goals = order.map(|i| {
                let (a, b) = [(part, rest), (rest, x), (zero, part)][i];
                bin(&mut g, BinOp::LtR, a, b)
            });
            let wrong = bin(&mut g, BinOp::LtR, rest, part);
            g.rebuild();
            assert!(goals.iter().all(|goal| always(&g, *goal)));
            assert!(!always(&g, wrong));
        }
    }

    /// Each of 51 conditions takes a fiftieth of `p`, so there are `2^51` cases.
    /// Something is left after 49 parts, perhaps nothing after 50, and 51 can be too much.
    #[test]
    fn many_conditional_parts() {
        let mut g = graph();
        let [zero, parts] = [0, 50].map(|i: i64| {
            let i = BigRational::from_integer(i.into());
            g.add(Symbolic::Lit(Literal::Real(i)))
        });
        let [p] = fresh(&mut g);
        let part = bin(&mut g, BinOp::DivR, p, parts);
        let mut rest = p;
        let mut left = Vec::new();
        for _ in 0..51 {
            let [c] = fresh(&mut g);
            let taken = g.add(Symbolic::Ite([c, part, zero]));
            rest = bin(&mut g, BinOp::SubR, rest, taken);
            left.push(rest);
        }
        let [some, all, over] = [48, 49, 50].map(|i| left[i]);
        let [some_left, none_left] = [some, all].map(|x| bin(&mut g, BinOp::LtR, zero, x));
        let [not_below, below] = [all, over].map(|x| bin(&mut g, BinOp::LtR, x, zero));
        let [not_below, below] = [not_below, below].map(|c| {
            let not = Symbolic::Ite([c, FALSE, TRUE]);
            g.add(not)
        });
        let positive = bin(&mut g, BinOp::LtR, zero, p);
        g.rebuild();
        assert!(!always(&g, some_left));
        g.union(positive, TRUE);
        g.rebuild();
        assert!(always(&g, some_left));
        assert!(always(&g, not_below));
        assert!(!always(&g, none_left));
        assert!(!always(&g, below));
    }

    /// `x == y + 1` relates the two whichever is older.
    #[test]
    fn older_or_newer() {
        for flip in [false, true] {
            let mut g = graph();
            let [zero, one] = [0, 1].map(|i| g.add(Symbolic::Lit(Literal::Int(i.into()))));
            let [mut x, mut y] = fresh(&mut g);
            if flip {
                std::mem::swap(&mut x, &mut y);
            }
            let next = bin(&mut g, BinOp::AddI, y, one);
            g.union(x, next);
            let negative = bin(&mut g, BinOp::LtI, y, zero);
            g.union(negative, FALSE);
            let goal = bin(&mut g, BinOp::LtI, zero, x);
            let wrong = bin(&mut g, BinOp::LtI, one, x);
            g.rebuild();
            assert!(always(&g, goal));
            assert!(!always(&g, wrong));
        }
    }

    /// `x == y + 1`, `y == x - 1` and `x == 2 * x`: classes that contain themselves.
    #[test]
    fn cycles() {
        let mut g = graph();
        let [one, two] = [1, 2].map(|i| g.add(Symbolic::Lit(Literal::Int(i.into()))));
        let [x, y] = fresh(&mut g);
        for (a, op, b, c) in [
            (x, BinOp::AddI, one, y),
            (y, BinOp::SubI, one, x),
            (x, BinOp::MulI, two, x),
        ] {
            let term = bin(&mut g, op, c, b);
            g.union(a, term);
        }
        let goal = bin(&mut g, BinOp::LtI, y, x);
        let wrong = bin(&mut g, BinOp::LtI, x, y);
        g.rebuild();
        assert!(always(&g, goal));
        assert!(!always(&g, wrong));
    }

    /// `a == 2`, which only the solver sees, squared 100 times: multiplied out, a number
    /// of `2^100` bits.
    #[test]
    fn squared_again_and_again() {
        let mut g = graph();
        let [zero, two] = [0, 2].map(|i| g.add(Symbolic::Lit(Literal::Int(i.into()))));
        let [x] = fresh(&mut g);
        let twice = bin(&mut g, BinOp::MulI, two, x);
        let once = bin(&mut g, BinOp::SubI, twice, x);
        let more = bin(&mut g, BinOp::AddI, once, two);
        let mut a = bin(&mut g, BinOp::SubI, more, x);
        let known = bin(&mut g, BinOp::LtI, zero, a);
        for _ in 0..100 {
            a = bin(&mut g, BinOp::MulI, a, a);
        }
        let unknown = bin(&mut g, BinOp::LtI, zero, a);
        g.rebuild();
        assert!(always(&g, known));
        assert!(!always(&g, unknown));
    }

    /// The goal `false` when thousands of conditions are known: its class has the
    /// negation of each, and all those conditions are one class. Reading that class once
    /// per negation would be quadratic.
    #[test]
    fn false_with_many_negations() {
        let mut g = graph();
        let zero = g.add(Symbolic::Lit(Literal::Int(0.into())));
        for _ in 0..5_000 {
            let [x] = fresh(&mut g);
            let negative = bin(&mut g, BinOp::LtI, x, zero);
            g.add(Symbolic::Ite([negative, FALSE, TRUE]));
            g.union(negative, TRUE);
        }
        g.rebuild();
        assert!(!always(&g, FALSE));
    }

    /// `!(a || !b)` gives both `!a` and `b`, though no rule has run.
    #[test]
    fn reads_through_connectives() {
        let mut g = graph();
        let [zero, ten] = [0, 10].map(|i| g.add(Symbolic::Lit(Literal::Int(i.into()))));
        let [x] = fresh(&mut g);
        let negative = bin(&mut g, BinOp::LtI, x, zero);
        let small = bin(&mut g, BinOp::LtI, x, ten);
        let large = g.add(Symbolic::Ite([small, FALSE, TRUE]));
        let outside = g.add(Symbolic::Ite([negative, TRUE, large]));
        let [minus_one, eleven] = [-1, 11].map(|i| g.add(Symbolic::Lit(Literal::Int(i.into()))));
        let goals = [(minus_one, x), (x, eleven)].map(|(a, b)| bin(&mut g, BinOp::LtI, a, b));
        g.rebuild();
        for goal in goals {
            let under = |polarity| prove(&g, goal, [(outside, polarity)].into_iter());
            assert_eq!(under(Polarity::Negative), Some(Proof::UnderPc));
            assert_eq!(under(Polarity::Positive), None);
        }
    }

    /// A proof from the path condition must not be recorded as one without it.
    #[test]
    fn says_what_a_proof_used() {
        let mut g = graph();
        let [x, y] = fresh(&mut g);
        let ten = g.add(Symbolic::Lit(Literal::Int(10.into())));
        let nine = g.add(Symbolic::Lit(Literal::Int(9.into())));
        assume_less(&mut g, x, nine);
        let small = bin(&mut g, BinOp::LtI, y, nine);
        let [of_x, of_y] = [x, y].map(|x| bin(&mut g, BinOp::LtI, x, ten));
        g.rebuild();
        let under = |goal, polarity| prove(&g, goal, [(small, polarity)].into_iter());
        assert_eq!(under(of_x, Polarity::Positive), Some(Proof::Always));
        assert_eq!(under(of_y, Polarity::Positive), Some(Proof::UnderPc));
        assert_eq!(under(of_y, Polarity::Negative), None);
        assert_eq!(prove(&g, of_y, std::iter::empty()), None);
    }
}
