//! Decides a comparison by chaining the known comparisons.
//!
//! Every number is written as `k * x + c` ([`Line`]), with `k` and `c` known: `p / 6`
//! is `1/6 * p`, and `p - p / 6` is `5/6 * p`. A sum of two unknowns is an unknown of
//! its own.
//!
//! A comparison of two lines with the same `k` says how far one unknown is above
//! another ([`Step`]). If it is about one unknown only, as `p / 6 < p` is, it says how far
//! that is above or below zero. A goal of these kinds holds if a chain of known steps
//! climbs at least as far ([`Steps::climb`]): `i < j` and `j < n` give `i < n`, and
//! `0 <= i` and `i < n` give `0 < n`.
//!
//! A multiple of an unknown is also taken as it is ([`Place`]): `x < y` and `y < 2 * z` give
//! `x < 2 * z`. So a chain through `y` still holds when the rules find out that `y` is
//! `2 * z`.
//!
//! A goal `a && b` holds if both parts do ([`Goal`]). A goal `a == b` is
//! `a <= b && b <= a`. A known `x == 5` makes `x` a number ([`Lines::new`]), and a known
//! `x == y` makes the two one unknown ([`Same`]). Any other known equality is two steps.
//! A known `x != y` is no step, but makes a chain that gives `x <= y` give `x < y`
//! ([`Steps::tighten`]).
//!
//! The known comparisons ([`Known`]) are those the graph has decided, which always
//! hold, and those of the path condition. Nothing is written to the graph, nothing is
//! assumed and no case is split.
//!
//! Incomplete by design. A comparison of three unknowns is not used. A multiple and its
//! unknown, or two multiples of it, are places that no step connects: `x < y` and
//! `2 * y < z` do not give `2 * x < z`. Of two equations that say what a number is, only one
//! may be used ([`Lines::new`]). A known `x != y` does not prove `x + 1 != y + 1`, as
//! neither side is known to be below.
//!
//! Everything starts at the goal, which has two more consequences:
//!
//! - Only a goal is ever proved. From `i < j` and `j < n`, nobody learns `i < n` where it
//!   is the condition of a quantifier, of a quantified permission or of a `? :`.
//! - Known comparisons that contradict each other prove a goal only if the search from it
//!   or for a `!=` reaches the contradiction, or if the goal is `false`. A known comparison
//!   that cannot hold on its own, as `x < x`, or two between the same places that exclude each
//!   other, as `x < y` and `y < x`, prove every goal that has a comparison.
//!
//! Rules that derive every comparison in the e-graph would find both, but derive all pairs
//! of a chain, which few goals need.
//!
//! The other tiers and Z3 get what is left.

use std::collections::{BTreeMap, VecDeque};
use std::ops::Add;

use num::{BigRational, One, Signed, Zero};
use petgraph::algo::kosaraju_scc;
use petgraph::prelude::DiGraphMap;

use crate::dhash::{HashMap, HashSet};
use crate::verify::egraph::{EGraph, FALSE, Id, Node, TRUE};
use crate::vmir::{BinOp, Literal, Polarity};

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
    // `false` holds if the known comparisons contradict each other.
    let refute = g.truth(goal) == Some(false);
    let goal = (!refute).then(|| Goal::new(g, goal));
    // Reading the facts is the bulk of the work, so not for a goal without a comparison.
    if goal
        .as_ref()
        .is_some_and(|goal| goal.comparisons().next().is_none())
    {
        return None;
    }
    let mut known = Known {
        g,
        read: HashSet::default(),
        guarded: HashMap::default(),
        unequal: Vec::new(),
    };
    let decided = vec![(TRUE, true), (FALSE, false)];
    let assumed = pc.map(|(x, polarity)| (x, polarity == Polarity::Positive));
    let mut facts = Vec::new();
    for (open, proof) in [
        (decided, Proof::Always),
        (assumed.collect(), Proof::UnderPc),
    ] {
        facts.extend(known.comparisons(open));
        // Lines use the facts too, so those of the path condition get lines of their own.
        let goals = goal.iter().flat_map(Goal::comparisons);
        let lines = Lines::new(g, goals, &facts, &known.unequal);
        let (mut steps, same) = lines.steps(&facts);
        let proven = |steps: &Steps| match &goal {
            None => steps.contradictory(),
            Some(goal) => goal.holds(
                |claim| proof == Proof::UnderPc && known.read.contains(&claim),
                |c| {
                    let ways = lines.steps_of(c);
                    ways.iter().any(|step| steps.give(&same.step(step)))
                },
            ),
        };
        if proven(&steps) {
            return Some(proof);
        }
        // Few goals need a `!=`, so those are used only once the steps are not enough.
        let goals = goal.iter().flat_map(Goal::comparisons);
        let goals = goals.flat_map(|c| lines.steps_of(c));
        let goals = goals.map(|step| same.step(&step));
        let unequal = steps.useful(lines.unequal(&same), goals);
        let unequal = unequal.into_iter().map(|(_, c)| lines.both_steps(&same, c));
        if steps.tighten(unequal.collect()) && proven(&steps) {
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
    /// Whether this says that the two are integers. An equality does not say.
    int: bool,
    /// Whether this is one half of an equality.
    equal: bool,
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
        equal: false,
    })
}

/// `a <= b` and `b <= a`, if `n` is `a == b`. The sides need not be numbers. That is
/// harmless: others are in no `<`, and `x == y` and `y == z` give `x == z` for them too.
fn equal(n: Node<'_>) -> Option<[Comparison; 2]> {
    let Node::Bin(BinOp::Eq, [a, b]) = n else {
        return None;
    };
    Some([(a, b), (b, a)].map(|(a, b)| Comparison {
        a,
        b,
        strict: false,
        int: false,
        equal: true,
    }))
}

/// The two booleans that have these values exactly if `n` is `is`. `a && b` is true if
/// both are, and `a || b` and `a ==> b` are false in one case only. All are `ite`s, and
/// one that is `is` while an arm is not took the other arm. For `!a` one of the two is a
/// constant.
fn both(g: &EGraph, n: Node<'_>, is: bool) -> Option<[(Id, bool); 2]> {
    let Node::Ite([c, t, e]) = n else { return None };
    if g.truth(t) == Some(!is) {
        Some([(c, false), (e, is)])
    } else if g.truth(e) == Some(!is) {
        Some([(c, true), (t, is)])
    } else {
        None
    }
}

/// The ways to prove a goal: a comparison, two for an equality, or both parts of a
/// conjunction.
struct Goal {
    /// That a class has a value. The goal is the first, the others are parts of it.
    claims: Vec<(Id, bool)>,
    ways: Vec<Way>,
}

/// A claim, by its index, holds if all of `parts` and `comparisons` do.
struct Way {
    claim: usize,
    parts: Vec<usize>,
    comparisons: Vec<Comparison>,
}

impl Goal {
    fn new(g: &EGraph, goal: Id) -> Self {
        let mut claims = vec![(g.find(goal), true)];
        let mut index = HashMap::default();
        index.insert(claims[0], 0);
        let mut ways = Vec::new();
        let mut claim = 0;
        // Each class is read at most once for each value, however often it is a part.
        while let Some((x, is)) = claims.get(claim).copied() {
            for n in g.members(x) {
                let mut compare = |comparisons| {
                    ways.push(Way {
                        claim,
                        parts: Vec::new(),
                        comparisons,
                    });
                };
                if let Some(comparison) = less_than(n, is) {
                    compare(vec![comparison]);
                }
                if let Some(weak) = equal(n) {
                    if is {
                        compare(weak.into());
                    } else {
                        // `a != b` if either is below the other.
                        for comparison in weak {
                            compare(vec![Comparison {
                                strict: true,
                                ..comparison
                            }]);
                        }
                    }
                }
                let Some(parts) = both(g, n, is) else {
                    continue;
                };
                if parts.iter().any(|(x, is)| g.truth(*x) == Some(!is)) {
                    continue;
                }
                let open = parts.iter().filter(|(x, _)| g.truth(*x).is_none());
                let parts = open.map(|(x, is)| {
                    let part = (g.find(*x), *is);
                    *index.entry(part).or_insert_with(|| {
                        claims.push(part);
                        claims.len() - 1
                    })
                });
                ways.push(Way {
                    claim,
                    parts: parts.collect(),
                    comparisons: Vec::new(),
                });
            }
            claim += 1;
        }
        Goal { claims, ways }
    }

    fn comparisons(&self) -> impl Iterator<Item = &Comparison> {
        self.ways.iter().flat_map(|way| &way.comparisons)
    }

    /// Whether the goal follows from the claims that are `known` and the comparisons
    /// that are `given`. Works up from the parts, so a claim that is its own part does
    /// not prove itself.
    fn holds(
        &self,
        known: impl Fn((Id, bool)) -> bool,
        given: impl Fn(&Comparison) -> bool,
    ) -> bool {
        let mut holds = vec![false; self.claims.len()];
        let mut open: Vec<usize> = Vec::new();
        for (i, claim) in self.claims.iter().enumerate() {
            if known(*claim) {
                open.push(i);
            }
        }
        // The ways each claim is a part of, and how many parts each way still lacks.
        let mut uses: Vec<Vec<usize>> = vec![Vec::new(); self.claims.len()];
        let mut lacks: Vec<usize> = Vec::new();
        for (i, way) in self.ways.iter().enumerate() {
            lacks.push(way.parts.len());
            for part in &way.parts {
                uses[*part].push(i);
            }
            if way.parts.is_empty() && way.comparisons.iter().all(&given) {
                open.push(way.claim);
            }
        }
        while let Some(claim) = open.pop() {
            if std::mem::replace(&mut holds[claim], true) {
                continue;
            }
            for way in &uses[claim] {
                lacks[*way] -= 1;
                if lacks[*way] == 0 {
                    open.push(self.ways[*way].claim);
                }
            }
        }
        holds[0]
    }
}

/// Reads comparisons off booleans whose value is known.
struct Known<'g> {
    g: &'g EGraph<'g>,
    /// The classes read, and the value each was read for.
    read: HashSet<(Id, bool)>,
    /// What else has a value once a class has the given one. A fact assumed in a branch
    /// is kept as `branch ==> fact`, so it is found here when the branch is read.
    guarded: HashMap<(Id, bool), Vec<(Id, bool)>>,
    /// The sides of each known `a != b`, of any type.
    unequal: Vec<[Id; 2]>,
}

impl Known<'_> {
    /// The comparisons that follow from each boolean in `open` having its value and
    /// were not returned before.
    ///
    /// Takes booleans apart ([`both`]). The rules would derive the same, but have not
    /// run yet on what was just assumed.
    fn comparisons(&mut self, mut open: Vec<(Id, bool)>) -> Vec<Comparison> {
        let g = self.g;
        let mut out = Vec::new();
        while let Some((x, is)) = open.pop() {
            let x = g.find(x);
            if !self.read.insert((x, is)) {
                continue;
            }
            open.extend(self.guarded.remove(&(x, is)).into_iter().flatten());
            for n in g.members(x) {
                out.extend(less_than(n, is));
                // The sides of most known equalities are merged, and say nothing more.
                if is {
                    let new = |c: &Comparison| g.find(c.a) != g.find(c.b);
                    out.extend(equal(n).into_iter().flatten().filter(new));
                } else if let Node::Bin(BinOp::Eq, sides) = n {
                    self.unequal.push(sides);
                }
                if let Some(parts) = both(g, n, is) {
                    open.extend(parts);
                } else if let Node::Ite([c, t, e]) = n {
                    for (taken, arm) in [(true, t), (false, e)] {
                        let when = (g.find(c), taken);
                        if g.truth(arm).is_some() {
                            continue;
                        } else if self.read.contains(&when) {
                            open.push((arm, is));
                        } else {
                            self.guarded.entry(when).or_default().push((arm, is));
                        }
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
    g: &'g EGraph<'g>,
    of: HashMap<Id, Line>,
    /// The classes known to be integers, also those that are no unknowns.
    int: HashSet<Id>,
    /// An index for each factor other than 1, as a [`Place`] is copied a lot.
    factors: HashMap<BigRational, u32>,
    /// The known `a != b` between numbers.
    unequal: Vec<[Id; 2]>,
    /// Whether an integer is said to be a fraction.
    broken: bool,
}

impl<'g> Lines<'g> {
    /// Finds the lines by solving equations that have one class left without a line. A
    /// class becomes an unknown of its own only when there is no such equation. So
    /// classes that define each other need no care, and an equation is looked at once
    /// for each of its classes.
    ///
    /// Of the goals and the known `facts`. A class that a fact says is a number has that
    /// for its line.
    ///
    /// Most of the `unequal` are not about numbers, and there can be very many. Only those
    /// whose sides are in one of the others, or are sums, multiples or literals, are kept.
    fn new<'c>(
        g: &'g EGraph<'g>,
        goals: impl Iterator<Item = &'c Comparison>,
        facts: &'c [Comparison],
        unequal: &[[Id; 2]],
    ) -> Self {
        let mut lines = Lines {
            g,
            of: HashMap::default(),
            int: HashSet::default(),
            factors: HashMap::default(),
            unequal: Vec::new(),
            broken: false,
        };
        let mut equations: Vec<Equation> = Vec::new();
        // The equations each class is in.
        let mut uses: HashMap<Id, Vec<usize>> = HashMap::default();
        // Every class, and whether it is an integer.
        let mut classes: BTreeMap<Id, bool> = BTreeMap::new();
        let mut open: Vec<(Id, bool)> = goals
            .chain(facts)
            .flat_map(|c| [(c.a, c.int), (c.b, c.int)])
            .collect();
        let mut unequal = Some(unequal);
        loop {
            while let Some((x, int)) = open.pop() {
                let x = g.find(x);
                // Said by any one of the places a class is found in.
                let old = classes.get(&x).copied();
                classes.insert(x, int || old == Some(true));
                if old.is_some() || lines.literal(x).is_some() {
                    continue;
                }
                for n in g.members(x) {
                    let Some((equation, int)) = lines.equation(x, n) else {
                        continue;
                    };
                    // A sum, difference or product of integers is one, too. A cast is a share.
                    if int && !matches!(n, Node::Cast(_)) {
                        classes.insert(x, true);
                    }
                    for class in equation.classes() {
                        uses.entry(*class).or_default().push(equations.len());
                        if *class != x {
                            open.push((*class, int));
                        }
                    }
                    equations.push(equation);
                }
            }
            let Some(unequal) = unequal.take() else {
                break;
            };
            let number = |x: Id| {
                classes.contains_key(&g.find(x))
                    || lines.literal(x).is_some()
                    || g.members(x).any(|n| lines.equation(x, n).is_some())
            };
            let numbers = unequal.iter().filter(|sides| {
                let fold = sides.iter().all(|x| lines.literal(*x).is_some());
                !fold && sides.iter().all(|x| number(*x))
            });
            let numbers: Vec<_> = numbers.copied().collect();
            open.extend(numbers.iter().flatten().map(|x| (*x, false)));
            lines.unequal = numbers;
        }

        let literals: Vec<_> = classes
            .keys()
            .filter_map(|x| Some((*x, Line::constant(lines.literal(*x)?))))
            .collect();
        let numbers = facts.iter().filter(|c| c.equal).filter_map(|c| {
            let number = Line::constant(lines.literal(c.a)?);
            Some((g.find(c.b), number))
        });
        let numbers: Vec<_> = numbers.collect();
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
        for (class, line) in literals.into_iter().chain(numbers).chain(unknowns) {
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
        lines.broken = classes.iter().any(|(class, int)| {
            let line = &lines.of[class];
            *int && line.x.is_none() && !line.c.is_integer()
        });
        for (class, int) in classes {
            if int {
                lines.int.insert(class);
            }
            if let Some((k, _)) = &lines.of[&class].x
                && !k.is_one()
            {
                let next = lines.factors.len() as u32 + 1;
                lines.factors.entry(k.clone()).or_insert(next);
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

    fn line(&self, x: Id) -> &Line {
        &self.of[&self.g.find(x)]
    }

    /// What `facts` say about the unknowns: which are the same, and the steps between
    /// the others.
    fn steps(&self, facts: &[Comparison]) -> (Steps, Same) {
        let mut same = Same::default();
        let mut far = Vec::new();
        for fact in facts {
            let [a, b] = [fact.a, fact.b].map(|x| self.line(x));
            match (&a.x, &b.x) {
                _ if fact.equal && a == b => {}
                (Some((k, x)), Some((l, y))) if fact.equal && k == l && a.c == b.c => {
                    same.merge(x.class, y.class);
                }
                _ => far.extend(self.steps_of(fact)),
            }
        }
        let mut steps = Steps {
            impossible: self.broken,
            ..Steps::default()
        };
        for step in &far {
            steps.add(same.step(step));
        }
        (steps, same)
    }

    /// Each known `a != b`, and the same the other way round, with the places of the steps for
    /// `a <= b`. Without the steps: there can be very many, and few are used.
    fn unequal(&self, same: &Same) -> Vec<([Place; 2], Below)> {
        let both = self.unequal.iter().flat_map(|[a, b]| [(*a, *b), (*b, *a)]);
        let all = both.flat_map(|(a, b)| {
            let below = |as_is| Below { a, b, as_is };
            let step = self
                .unknowns(a, b)
                .map(|(_, x)| (x.map(alone), below(false)));
            let as_is = self.places_as_is(a, b).map(|places| (places, below(true)));
            step.into_iter().chain(as_is)
        });
        all.map(|(places, below)| (places.map(|x| same.place(x)), below))
            .collect()
    }

    /// The steps for `a <= b` and for `a < b`.
    fn both_steps(&self, same: &Same, Below { a, b, as_is }: Below) -> [Step; 2] {
        [false, true].map(|strict| {
            let c = Comparison {
                a,
                b,
                strict,
                int: false,
                equal: false,
            };
            let step = match as_is {
                true => self.step_as_is(&c),
                false => self.step(&c),
            };
            same.step(&step.expect("a step with places"))
        })
    }

    /// All steps that say what `c` does. There is at least one: where the factors differ, as in
    /// `2 * w < y`, [`Self::step_as_is`] gives it.
    fn steps_of(&self, c: &Comparison) -> Vec<Step> {
        self.step(c).into_iter().chain(self.step_as_is(c)).collect()
    }

    /// `c` as a step between the places of its two sides, which are the sides without what is
    /// added to them. `None` if both factors are 1 or both places are the same:
    /// [`Self::step`] then says all there is.
    fn step_as_is(&self, c: &Comparison) -> Option<Step> {
        let [low, high] = self.places_as_is(c.a, c.b)?;
        let (a, b) = (self.line(c.a), self.line(c.b));
        let whole = |line: &Line| match &line.x {
            Some((k, x)) => x.int && k.is_integer(),
            None => true,
        };
        let int = |x: Id| self.int.contains(&self.g.find(x));
        let mut by = Height::new(&a.c - &b.c, c.strict, whole(a) && whole(b));
        if by.strict > 0 && int(c.a) && int(c.b) {
            // The sides are a whole number apart, and so at least one.
            by = Height::new(by.far + BigRational::one(), false, false);
        }
        Some(Step { low, high, by })
    }

    fn places_as_is(&self, a: Id, b: Id) -> Option<[Place; 2]> {
        let places = [a, b].map(|x| {
            let (k, x) = self.line(x).x.as_ref()?;
            let factor = if k.is_one() { 0 } else { self.factors[k] };
            Some((x.class, factor))
        });
        let alone = places.iter().flatten().all(|(_, factor)| *factor == 0);
        (places[0] != places[1] && !alone).then_some(places)
    }

    /// `c` as a step between its unknowns, or between one and zero. `None` if they are two
    /// with different factors.
    fn step(&self, c: &Comparison) -> Option<Step> {
        let (k, unknowns) = self.unknowns(c.a, c.b)?;
        let above = &self.line(c.a).c - &self.line(c.b).c;
        let whole = unknowns.iter().flatten().all(|x| x.int);
        let by = Height::new(above / k, c.strict, whole);
        let [low, high] = unknowns.map(alone);
        Some(Step { low, high, by })
    }

    /// `b - a` is `k * (high - low)` and a number, for the returned `(k, [low, high])`. `k` is
    /// positive, and no unknown stands for zero.
    fn unknowns(&self, a: Id, b: Id) -> Option<(BigRational, [Option<Unknown>; 2])> {
        let (a, b) = (self.line(a), self.line(b));
        let (k, low, high) = match (&a.x, &b.x) {
            (Some((l, y)), Some((k, x))) if x == y => (k - l, None, Some(*x)),
            (Some((l, y)), Some((k, x))) if k == l => (k.clone(), Some(*y), Some(*x)),
            (Some(_), Some(_)) => return None,
            (None, Some((k, x))) => (k.clone(), None, Some(*x)),
            (Some((l, y)), None) => (l.clone(), Some(*y), None),
            (None, None) => (BigRational::zero(), None, None),
        };
        Some(if k.is_zero() {
            (BigRational::one(), [None, None])
        } else if k.is_negative() {
            (-k, [high, low])
        } else {
            (k, [low, high])
        })
    }
}

/// That `a <= b`, by [`Lines::step_as_is`] if `as_is`, and by [`Lines::step`] if not.
struct Below {
    a: Id,
    b: Id,
    as_is: bool,
}

/// `Some((x, i))` is the unknown `x` times the factor with index `i` in [`Lines::factors`],
/// where 0 is the factor 1. `None` is zero.
type Place = Option<(Id, u32)>;

/// The place of `x` without a factor.
fn alone(x: Option<Unknown>) -> Place {
    x.map(|x| (x.class, 0))
}

/// `high >= low + by`.
#[derive(Clone)]
struct Step {
    low: Place,
    high: Place,
    by: Height,
}

/// How far a chain climbs: at least `far`, and more than that if one of its steps is
/// strict. The strict steps are counted, not only noted, so that going round a cycle
/// with one always gets higher, which is how [`Steps::climb`] finds a contradiction.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Height {
    far: BigRational,
    strict: usize,
}

impl Height {
    /// At least `far`, and more if `strict`, between places that are a whole number apart
    /// if `whole`.
    fn new(far: BigRational, strict: bool, whole: bool) -> Self {
        let (far, strict) = match (whole, strict) {
            (true, true) => (far.floor() + BigRational::one(), false),
            (true, false) => (far.ceil(), false),
            (false, _) => (far, strict),
        };
        Height {
            far,
            strict: usize::from(strict),
        }
    }

    fn zero() -> Self {
        Height {
            far: BigRational::zero(),
            strict: 0,
        }
    }
}

impl Add for &Height {
    type Output = Height;

    fn add(self, o: &Height) -> Height {
        Height {
            far: &self.far + &o.far,
            strict: self.strict + o.strict,
        }
    }
}

/// Unknowns known to be the same. There are often hundreds of such equalities. As two
/// steps each they would make the search walk back and forth between them.
#[derive(Default)]
struct Same {
    /// The one that stands for each. One that is missing stands for itself.
    of: HashMap<Id, Id>,
    /// All that one stands for, itself included.
    members: HashMap<Id, Vec<Id>>,
}

impl Same {
    fn find(&self, x: Id) -> Id {
        self.of.get(&x).copied().unwrap_or(x)
    }

    fn merge(&mut self, x: Id, y: Id) {
        let [x, y] = [x, y].map(|x| self.find(x));
        if x == y {
            return;
        }
        let [xs, ys] = [x, y].map(|x| self.members.remove(&x).unwrap_or_else(|| vec![x]));
        // Moving the fewer moves each only `log(unknowns)` times.
        let (kept, mut all, moved) = if xs.len() >= ys.len() {
            (x, xs, ys)
        } else {
            (y, ys, xs)
        };
        for x in &moved {
            self.of.insert(*x, kept);
        }
        all.extend(moved);
        self.members.insert(kept, all);
    }

    /// `step` between those that stand for its two.
    fn step(&self, step: &Step) -> Step {
        Step {
            low: self.place(step.low),
            high: self.place(step.high),
            by: step.by.clone(),
        }
    }

    fn place(&self, place: Place) -> Place {
        place.map(|(x, factor)| (self.find(x), factor))
    }
}

/// The known steps, by where they start. Of two between the same places, the higher.
#[derive(Clone, Default)]
struct Steps {
    from: BTreeMap<Place, BTreeMap<Place, Height>>,
    /// Whether one of them puts a place above itself, or two that go back and forth do. Then
    /// everything follows.
    impossible: bool,
}

impl Steps {
    fn add(&mut self, step: Step) {
        let back = self.from.entry(step.high).or_default().get(&step.low);
        self.impossible |= if step.low == step.high {
            step.by > Height::zero()
        } else {
            back.is_some_and(|back| back + &step.by > Height::zero())
        };
        let to = self.from.entry(step.low).or_default();
        let by = to.entry(step.high).or_insert_with(|| step.by.clone());
        if step.by > *by {
            *by = step.by;
        }
    }

    /// Whether `goal` follows.
    fn give(&self, goal: &Step) -> bool {
        self.impossible
            || self
                .climb([goal.low], |place, height| {
                    place == goal.high && *height >= goal.by
                })
                .1
                != End::Top
    }

    /// Drops most of the `unequal`, given as the places of `a` and `b`, that cannot help to prove
    /// one of the `goals` or `false`. [`Self::tighten`] asks all it is given again and again.
    ///
    /// `a < b` is kept if there is a step from or to both, and
    /// 1. a proof can go over it. With a step from the end of each goal back to its start,
    ///    every proof is a circle, so `a` and `b` must lead to each other.
    /// 2. a chain can lead from `a` to `b`: `a` does not come after `b` in an order of all
    ///    places that the steps follow. Places that lead to each other count as one.
    ///
    /// The steps that [`Self::tighten`] adds do not change this, as a chain leads from `a` to
    /// `b` already. The exception is an `a` that leads to a circle that climbs. There all that
    /// starts at `a` follows without `a < b`, too. Leaving it out can only miss that it and a
    /// step from `b` to `a` exclude each other ([`Self::add`]).
    fn useful<T>(
        &self,
        mut unequal: Vec<([Place; 2], T)>,
        goals: impl Iterator<Item = Step>,
    ) -> Vec<([Place; 2], T)> {
        // Mostly this leaves none. Nothing leads to or from a place without steps, but a known
        // equality can have made the two sides one place: then `a < a` is a contradiction.
        let known = |place: &Place| self.from.contains_key(place);
        unequal.retain(|([low, high], _)| low == high || known(low) && known(high));
        if unequal.is_empty() {
            return unequal;
        }
        let steps = self.from.iter();
        let steps = steps.flat_map(|(low, to)| to.keys().map(|high| (*low, *high)));
        let chains: DiGraphMap<Place, ()> = steps.collect();
        let mut with_goals = chains.clone();
        with_goals.extend(goals.map(|goal| (goal.high, goal.low)));
        // One place twice is always kept. It has no group if it has no steps.
        let group = groups(&with_goals);
        unequal.retain(|([low, high], _)| group.get(low) == group.get(high));
        if unequal.is_empty() {
            return unequal;
        }
        // A group has a higher number than those it leads to.
        let group = groups(&chains);
        unequal.retain(|([low, high], _)| group.get(low) >= group.get(high));
        unequal
    }

    /// Adds `a < b` for each of the `unequal`, given as `a <= b` and `a < b`, whose
    /// `a <= b` follows. One can bring out another: `0 <= x`, `x != 0` and `x != 1` give
    /// `2 <= x`. Whether more follows than before.
    ///
    /// They are asked in turn until a round brings nothing new. A search stops where it has
    /// the answer. How far up it got, there and on the way, stays true when steps are added, so
    /// it answers for others with the same start too. Those that also end at the same place are
    /// taken from the lowest up: `0 <= x` and `x != 0`, `x != 1`, .. need one search, in
    /// whatever order they are known. No round searches more often than once for each.
    fn tighten(&mut self, mut unequal: Vec<[Step; 2]>) -> bool {
        // The open ones between two places, the lowest last.
        let mut between: HashMap<[Place; 2], Vec<[Height; 2]>> = HashMap::default();
        for [weak, strict] in &unequal {
            let open = between.entry([weak.low, weak.high]).or_default();
            open.push([weak.by.clone(), strict.by.clone()]);
        }
        for open in between.values_mut() {
            open.sort_unstable_by(|a, b| b.cmp(a));
        }
        let mut added = 0;
        // The last search from each place, and what `added` was then if it found all there is.
        let mut searches: HashMap<Place, (Heights, Option<usize>)> = HashMap::default();
        loop {
            let before = added;
            unequal.retain(|[Step { low, high, by }, _]| {
                let is_open =
                    |open: &[[Height; 2]]| open.last().is_some_and(|[weak, _]| weak <= by);
                if self.impossible || !is_open(&between[&[*low, *high]]) {
                    return false;
                }
                let (heights, all) = searches.entry(*low).or_default();
                let enough = |place, height: &Height| place == *high && height >= by;
                if !heights.get(high).is_some_and(|(at, _)| at >= by) && *all != Some(added) {
                    let (found, end) = self.climb([*low], enough);
                    *all = (end == End::Top).then_some(added);
                    self.impossible |= end == End::Circle;
                    // Only what is asked for, as there can be as many starts as places.
                    let asked = |place| between.contains_key(&[*low, place]);
                    *heights = found.into_iter().filter(|(x, _)| asked(*x)).collect();
                }
                let Some((at, _)) = heights.get_mut(high) else {
                    return true;
                };
                let open = between.get_mut(&[*low, *high]).expect("each is in it");
                let found = at.clone();
                let waiting = open.len();
                while let Some([_, strict]) = open.pop_if(|[weak, _]| weak <= at) {
                    *at = strict.max(at.clone());
                }
                if open.len() < waiting {
                    // Also where the search got as high without it: a step back can exclude it.
                    let [low, high] = [*low, *high];
                    let by = at.clone();
                    self.add(Step { low, high, by });
                    added += usize::from(*at > found);
                }
                is_open(open)
            });
            if self.impossible || added == before {
                return self.impossible || added > 0;
            }
        }
    }

    /// Whether no numbers satisfy all steps.
    fn contradictory(&self) -> bool {
        self.impossible || self.climb(self.from.keys().copied(), |_, _| false).1 == End::Circle
    }

    /// Climbs from `starts` as high as the steps lead, until that reaches a place and height
    /// that are `enough`, or shows that the steps contradict each other.
    ///
    /// This is the Bellman-Ford algorithm with a queue. A place is left again only after
    /// it was reached at a greater height. So a chain that comes back to a place has
    /// climbed since, which puts the place above itself. A chain with as many steps as
    /// there are places has come back to one, so the search ends after at most
    /// `places * steps` steps.
    fn climb(
        &self,
        starts: impl IntoIterator<Item = Place>,
        enough: impl Fn(Place, &Height) -> bool,
    ) -> (Heights, End) {
        let mut best = Heights::default();
        let mut open = VecDeque::new();
        let mut is_open = HashSet::default();
        for start in starts {
            best.insert(start, (Height::zero(), 0));
            if enough(start, &Height::zero()) {
                return (best, End::Enough);
            }
            is_open.insert(start);
            open.push_back(start);
        }
        while let Some(low) = open.pop_front() {
            is_open.remove(&low);
            let (at, length) = best[&low].clone();
            for (high, by) in self.from.get(&low).into_iter().flatten() {
                let height = &at + by;
                if best.get(high).is_some_and(|(old, _)| *old >= height) {
                    continue;
                }
                let length = length + 1;
                if length >= self.from.len() {
                    return (best, End::Circle);
                }
                let end = enough(*high, &height);
                best.insert(*high, (height, length));
                if end {
                    return (best, End::Enough);
                }
                if is_open.insert(*high) {
                    open.push_back(*high);
                }
            }
        }
        (best, End::Top)
    }
}

/// The greatest height of each place that a climb has found, and the length of the chain that
/// gave it.
type Heights = HashMap<Place, (Height, usize)>;

/// Why a climb ended.
#[derive(Clone, Copy, PartialEq, Eq)]
enum End {
    /// The steps lead no higher.
    Top,
    /// It got as high as was asked for.
    Enough,
    /// It came back to a place above itself, so no numbers satisfy all steps.
    Circle,
}

/// A number for each place in `steps`. Two have the same if each leads to the other. If only
/// one does, it has the higher one. (`tarjan_scc` gives the same, but recurses along a chain.)
fn groups(steps: &DiGraphMap<Place, ()>) -> HashMap<Place, usize> {
    let groups = kosaraju_scc(steps).into_iter().enumerate();
    groups
        .flat_map(|(i, places)| places.into_iter().map(move |place| (place, i)))
        .collect()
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

    /// `x0 < x1 < .. < xn`, stated in either order. The ends are `n` apart and no more.
    #[test]
    fn long_chain() {
        const N: usize = 2_000;
        for backwards in [false, true] {
            let mut g = graph();
            let xs: [Id; N + 1] = fresh(&mut g);
            let [n, more] =
                [N, N + 1].map(|i| g.add(Symbolic::Lit(Literal::Int((i as i64).into()))));
            let mut pairs: Vec<_> = xs.windows(2).map(|w| (w[0], w[1])).collect();
            if backwards {
                pairs.reverse();
            }
            for (a, b) in pairs {
                assume_less(&mut g, a, b);
            }
            let [far, too_far] = [n, more].map(|by| {
                let up = bin(&mut g, BinOp::AddI, xs[0], by);
                bin(&mut g, BinOp::LtI, xs[N], up)
            });
            // `!(xs[N] < xs[0] + n)` is `xs[0] + n <= xs[N]`.
            let [far, too_far] = [far, too_far].map(|x| g.add(Symbolic::Ite([x, FALSE, TRUE])));
            g.rebuild();
            assert!(always(&g, far));
            assert!(!always(&g, too_far));
        }
    }

    /// Steps that go in a circle contradict each other only if they climb: `a <= b <= a`
    /// does not, and `a < b <= a` does, also for reals, where `<` climbs by no number.
    #[test]
    fn circles() {
        for op in [BinOp::LtI, BinOp::LtR] {
            for strict in [false, true] {
                let mut g = graph();
                let [a, b, c, d] = fresh(&mut g);
                let below = |g: &mut EGraph, a, b, strict: bool| {
                    let (l, r, truth) = if strict { (a, b, TRUE) } else { (b, a, FALSE) };
                    let less = bin(g, op, l, r);
                    g.union(less, truth);
                };
                below(&mut g, c, a, true);
                below(&mut g, a, b, strict);
                below(&mut g, b, a, false);
                let unrelated = bin(&mut g, op, c, d);
                g.rebuild();
                assert_eq!(always(&g, FALSE), strict);
                // What the circle can be reached from follows as well.
                assert_eq!(always(&g, unrelated), strict);
            }
        }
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

    /// `a == b` from `a <= b <= a`, `a != b` from `a < b`, and both as facts.
    #[test]
    fn equalities() {
        for op in [BinOp::LtI, BinOp::LtR] {
            let mut g = graph();
            let [a, b, c, d, e] = fresh(&mut g);
            for (x, y, less) in [(b, a, false), (a, b, false), (b, c, true)] {
                let known = bin(&mut g, op, x, y);
                g.union(known, if less { TRUE } else { FALSE });
            }
            let eq = |g: &mut EGraph, x, y| bin(g, BinOp::Eq, x, y);
            let same = eq(&mut g, a, b);
            let [a_is_c, d_is_a, d_is_e] = [(a, c), (d, a), (d, e)].map(|(x, y)| eq(&mut g, x, y));
            let not_c = g.add(Symbolic::Ite([a_is_c, FALSE, TRUE]));
            let below_c = bin(&mut g, op, d, c);
            g.rebuild();
            assert!(always(&g, same));
            assert!(always(&g, not_c));
            assert!(!always(&g, a_is_c) && !always(&g, d_is_a) && !always(&g, d_is_e));
            let under = |goal| prove(&g, goal, [(d_is_a, Polarity::Positive)].into_iter());
            assert_eq!(under(below_c), Some(Proof::UnderPc));
            assert_eq!(under(d_is_e), None);
        }
    }

    /// 200 unknowns in a row, each one more than the one before, added in both orders.
    #[test]
    fn row_of_equalities() {
        let mut g = graph();
        let [zero, one, n] = [0, 1, 200].map(|i| g.add(Symbolic::Lit(Literal::Int(i.into()))));
        let mut row = vec![zero];
        let mut pc = Vec::new();
        for i in 0..200 {
            let [x] = fresh(&mut g);
            let next = bin(&mut g, BinOp::AddI, row[i], one);
            pc.push((bin(&mut g, BinOp::Eq, x, next), Polarity::Positive));
            row.push(x);
        }
        let last = row[200];
        let is_n = bin(&mut g, BinOp::Eq, last, n);
        let below_n = bin(&mut g, BinOp::LtI, last, n);
        let other = bin(&mut g, BinOp::Eq, last, one);
        g.rebuild();
        for _ in 0..2 {
            pc.reverse();
            let under = |goal| prove(&g, goal, pc.iter().copied());
            assert_eq!(under(is_n), Some(Proof::UnderPc));
            assert_eq!(under(below_n), None);
            assert_eq!(under(FALSE), None);
            let contradiction = pc.iter().copied().chain([(other, Polarity::Positive)]);
            assert_eq!(prove(&g, FALSE, contradiction), Some(Proof::UnderPc));
        }
    }

    /// `a != b` as a fact: makes a chain strict, twice if need be, but gives no order.
    #[test]
    fn unequal() {
        for (op, two_apart) in [(BinOp::LtI, true), (BinOp::LtR, false)] {
            let mut g = graph();
            let [a, b, c, d] = fresh(&mut g);
            let lit = |g: &mut EGraph, i: i64| {
                g.add(Symbolic::Lit(match op {
                    BinOp::LtI => Literal::Int(i.into()),
                    _ => Literal::Real(BigRational::from_integer(i.into())),
                }))
            };
            let [zero, one] = [0, 1].map(|i| lit(&mut g, i));
            // `a <= b <= c` and `0 <= d`.
            for (x, y) in [(b, a), (c, b), (d, zero)] {
                let less = bin(&mut g, op, x, y);
                g.union(less, FALSE);
            }
            let [a_is_c, a_is_b, d_is_0, d_is_1] = [(a, c), (a, b), (d, zero), (d, one)]
                .map(|(x, y)| (bin(&mut g, BinOp::Eq, x, y), Polarity::Negative));
            let [a_below_c, a_below_b, c_below_a, d_above_0, d_above_1] =
                [(a, c), (a, b), (c, a), (zero, d), (one, d)].map(|(x, y)| bin(&mut g, op, x, y));
            let c_up_to_a = (c_below_a, Polarity::Positive);
            g.rebuild();
            let under = |goal, pc: &[_]| prove(&g, goal, pc.iter().copied()).is_some();
            assert!(under(a_below_c, &[a_is_c]));
            assert!(under(a_below_c, &[a_is_b]));
            assert!(!under(a_below_b, &[a_is_c]));
            assert!(!under(c_below_a, &[a_is_c]));
            assert!(under(d_above_0, &[d_is_0]));
            assert!(!under(d_above_0, &[d_is_1]));
            for pc in [[d_is_0, d_is_1], [d_is_1, d_is_0]] {
                assert_eq!(under(d_above_1, &pc), two_apart);
            }
            assert!(!under(FALSE, &[a_is_c, a_is_b, d_is_0, d_is_1]));
            assert!(under(FALSE, &[a_is_c, c_up_to_a]));
        }
    }

    fn with_places(steps: [Step; 2]) -> ([Place; 2], [Step; 2]) {
        ([steps[0].low, steps[0].high], steps)
    }

    /// The `!=` that [`Steps::useful`] leaves out change no answer: three numbers, between each
    /// two no step, `a <= b` or `a - 1 <= b`, any `!=`, and the goal that the first is below the
    /// second.
    #[test]
    fn useful() {
        let step = |low: usize, high: usize, by: i64, strict| Step {
            low: Some((Id::from(low), 0)),
            high: Some((Id::from(high), 0)),
            by: Height::new(BigRational::from_integer(by.into()), strict, false),
        };
        let pairs = [(0, 1), (1, 2), (2, 0), (1, 0), (2, 1), (0, 2)];
        let goal = step(0, 1, 0, true);
        let (mut proven, mut left_out) = (0, 0);
        // For each pair no step, one down or one that stays, as a number to the base three.
        for known in 0..3_u32.pow(6) {
            let mut steps = Steps::default();
            for (i, (a, b)) in (0..).zip(pairs) {
                let by = known / 3_u32.pow(i) % 3;
                if by > 0 {
                    steps.add(step(a, b, i64::from(by) - 2, false));
                }
            }
            for unequal in 0..8 {
                let all = (0..).zip(&pairs[..3]);
                let all = all.filter(|(i, _)| unequal >> i & 1 == 1);
                let all = all.flat_map(|(_, (a, b))| [(*a, *b), (*b, *a)]);
                let all = all.map(|(a, b)| [step(a, b, 0, false), step(a, b, 0, true)]);
                let all: Vec<_> = all.map(with_places).collect();
                let useful = steps.useful(all.clone(), std::iter::once(goal.clone()));
                left_out += all.len() - useful.len();
                let for_false = steps.useful(all.clone(), std::iter::empty());
                let answer = |unequal: Vec<(_, [Step; 2])>| {
                    let mut steps = steps.clone();
                    steps.tighten(unequal.into_iter().map(|(_, steps)| steps).collect());
                    (steps.give(&goal), steps.contradictory())
                };
                let with_all = answer(all);
                assert_eq!(answer(useful), with_all);
                assert_eq!(answer(for_false).1, with_all.1);
                proven += usize::from(with_all.0);
            }
        }
        assert!(proven > 0 && left_out > 0);
    }

    /// Of `a <= b <= c` with `a != b`, `b != c` and `a != c`, only the first is kept for the goal
    /// `a < b`, and only as `a < b`, not as `b < a`.
    #[test]
    fn only_on_the_way() {
        let step = |low: usize, high: usize, strict| Step {
            low: Some((Id::from(low), 0)),
            high: Some((Id::from(high), 0)),
            by: Height::new(BigRational::zero(), strict, false),
        };
        let mut steps = Steps::default();
        steps.add(step(0, 1, false));
        steps.add(step(1, 2, false));
        let unequal = [(0, 1), (1, 0), (1, 2), (2, 1), (0, 2), (2, 0)];
        let unequal = unequal.map(|(a, b)| with_places([step(a, b, false), step(a, b, true)]));
        let useful = steps.useful(unequal.to_vec(), std::iter::once(step(0, 1, true)));
        let [(places, _)] = &useful[..] else {
            panic!("{} are left", useful.len());
        };
        assert_eq!(*places, [Some((Id(0), 0)), Some((Id(1), 0))]);
    }

    /// [`Steps::tighten`] adds what searching for each `!=` again and again does: two numbers and
    /// zero, between each two some steps, and any of `x != k`, `y != k` and `x != y + k`.
    #[test]
    fn chains_at_once() {
        /// Each `!=` by a search of its own, until none adds anything.
        fn one_by_one(steps: &mut Steps, mut unequal: Vec<[Step; 2]>) {
            loop {
                let before = unequal.len();
                unequal.retain(|[weak, strict]| {
                    let follows = steps.give(weak);
                    if follows {
                        steps.add(strict.clone());
                    }
                    !follows
                });
                if unequal.len() == before {
                    return;
                }
            }
        }
        let place = |i: usize| (i > 0).then(|| (Id::from(i), 0));
        let pairs = [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)];
        let (mut chains, mut contradictions) = (0, 0);
        for whole in [true, false] {
            let height =
                |by: i64, strict| Height::new(BigRational::from_integer(by.into()), strict, whole);
            // For each pair no step, or one by -2 or 1, as a number to the base three.
            for known in (0..3_u32.pow(6)).step_by(5) {
                let mut steps = Steps::default();
                for (i, (a, b)) in (0..).zip(pairs) {
                    let by = i64::from(known / 3_u32.pow(i) % 3);
                    if by > 0 {
                        let [low, high] = [a, b].map(place);
                        let by = height(3 * by - 5, false);
                        steps.add(Step { low, high, by });
                    }
                }
                // Whether `b != a + k`, for three pairs and `k` from 0 to 2. All 2^9 of them, and
                // each `known`, would take minutes.
                for unequal in (known % 31..1 << 9).step_by(31) {
                    let all = (0..9).filter(|i| unequal >> i & 1 == 1);
                    let all = all.flat_map(|i| {
                        let ((a, b), k) = (pairs[i / 3 * 2], (i % 3) as i64);
                        let [a, b] = [a, b].map(place);
                        [(a, b, k), (b, a, -k)].map(|(low, high, by)| {
                            [false, true].map(|strict| {
                                let by = height(by, strict);
                                Step { low, high, by }
                            })
                        })
                    });
                    let all: Vec<_> = all.collect();
                    let [mut slow, mut fast] = [(); 2].map(|()| steps.clone());
                    one_by_one(&mut slow, all.clone());
                    fast.tighten(all);
                    assert_eq!(slow.contradictory(), fast.contradictory());
                    if slow.contradictory() {
                        assert!(fast.impossible || !slow.impossible);
                        contradictions += 1;
                        continue;
                    }
                    for (low, high) in pairs {
                        let far = |steps: &Steps| {
                            let (heights, _) = steps.climb([place(low)], |_, _| false);
                            Some(heights.get(&place(high))?.0.clone())
                        };
                        assert_eq!(far(&slow), far(&fast));
                        let two_more = far(&steps).map(|at| &at + &height(2, false));
                        chains += usize::from(two_more.is_some_and(|two| far(&fast) >= Some(two)));
                    }
                }
            }
        }
        assert!(chains > 0 && contradictions > 0);
    }

    /// `x == 5` as a fact: for terms of `x`, against another number, and not as something
    /// that always holds when only the path condition says it.
    #[test]
    fn equal_to_a_number() {
        let mut g = graph();
        let [x, y] = fresh(&mut g);
        let [five, six, seven] = [5, 6, 7].map(|i| g.add(Symbolic::Lit(Literal::Int(i.into()))));
        let sum = bin(&mut g, BinOp::AddI, x, y);
        let is_five = bin(&mut g, BinOp::Eq, x, five);
        let is_six = bin(&mut g, BinOp::Eq, x, six);
        let small = bin(&mut g, BinOp::LtI, y, six);
        let shifted = bin(&mut g, BinOp::AddI, y, six);
        let below = bin(&mut g, BinOp::LtI, sum, shifted);
        let less = bin(&mut g, BinOp::LtI, x, seven);
        g.rebuild();
        let yes = |x| (x, Polarity::Positive);
        let under = |goal, pc: &[_]| prove(&g, goal, pc.iter().copied());
        for goal in [below, less, is_five] {
            assert_eq!(under(goal, &[yes(is_five)]), Some(Proof::UnderPc));
            assert_eq!(under(goal, &[yes(small)]), None);
        }
        assert_eq!(under(is_six, &[yes(is_five)]), None);
        assert_eq!(under(FALSE, &[yes(is_five)]), None);
        for pc in [[is_five, is_six], [is_six, is_five]] {
            assert_eq!(under(FALSE, &pc.map(yes)), Some(Proof::UnderPc));
        }
    }

    /// `2 * x == 5` contradicts itself for an integer, and not for a real.
    #[test]
    fn half_an_integer() {
        for (times, less, five) in [
            (BinOp::MulI, BinOp::LtI, Literal::Int(5.into())),
            (
                BinOp::MulR,
                BinOp::LtR,
                Literal::Real(BigRational::from_integer(5.into())),
            ),
        ] {
            let is_int = times == BinOp::MulI;
            let two = match &five {
                Literal::Int(_) => Literal::Int(2.into()),
                _ => Literal::Real(BigRational::from_integer(2.into())),
            };
            let mut g = graph();
            let [x, y] = fresh(&mut g);
            let [two, five] = [two, five].map(|l| g.add(Symbolic::Lit(l)));
            let twice = bin(&mut g, times, two, x);
            let same = bin(&mut g, BinOp::Eq, twice, five);
            let unrelated = bin(&mut g, less, x, y);
            g.rebuild();
            for goal in [FALSE, unrelated] {
                let proof = prove(&g, goal, [(same, Polarity::Positive)].into_iter());
                // Any goal follows from a contradiction.
                assert_eq!(proof, is_int.then_some(Proof::UnderPc));
            }
        }
    }

    /// `x < y`, `y < z` and `z < v` give `x < v`, no less once `y` and `z` are found to be
    /// `2 * w` and `3 * u`.
    #[test]
    fn found_to_be_a_multiple() {
        let mut g = graph();
        let [two, three] = [2, 3].map(|i| g.add(Symbolic::Lit(Literal::Int(i.into()))));
        let [x, y, z, v, w, u] = fresh(&mut g);
        for (a, b) in [(x, y), (y, z), (z, v)] {
            assume_less(&mut g, a, b);
        }
        let goals = [(x, v), (x, z), (y, z), (y, v)].map(|(a, b)| bin(&mut g, BinOp::LtI, a, b));
        let wrong = [(v, x), (x, w), (w, u), (u, v)].map(|(a, b)| bin(&mut g, BinOp::LtI, a, b));
        for (class, factor, of) in [(y, two, w), (z, three, u)] {
            g.rebuild();
            assert!(goals.iter().all(|goal| always(&g, *goal)));
            let multiple = bin(&mut g, BinOp::MulI, factor, of);
            g.union(class, multiple);
        }
        g.rebuild();
        assert!(goals.iter().all(|goal| always(&g, *goal)));
        assert!(!wrong.iter().any(|goal| always(&g, *goal)));
    }

    /// `z == x + 1`, `x < y` and `y != z` give `z + 1 <= y`, as a sum of integers is one,
    /// also where nothing but the sum and a `!=` say what `z` is.
    #[test]
    fn found_to_be_a_sum() {
        for older in [false, true] {
            let mut g = graph();
            let one = g.add(Symbolic::Lit(Literal::Int(1.into())));
            let (x, y, z);
            if older {
                [z, x, y] = fresh(&mut g);
            } else {
                [x, y, z] = fresh(&mut g);
            }
            let next = bin(&mut g, BinOp::AddI, x, one);
            g.union(z, next);
            assume_less(&mut g, x, y);
            let same = bin(&mut g, BinOp::Eq, y, z);
            g.union(same, FALSE);
            let goals = [(x, y), (z, y)].map(|(a, b)| bin(&mut g, BinOp::LtI, a, b));
            let after = bin(&mut g, BinOp::AddI, z, one);
            let wrong = bin(&mut g, BinOp::LtI, after, y);
            g.rebuild();
            assert!(goals.iter().all(|goal| always(&g, *goal)));
            assert!(!always(&g, wrong));
        }
    }

    /// `v < w` cannot hold once `v` is found to be `w + 1`. Then every goal does.
    #[test]
    fn contradicts_itself() {
        let mut g = graph();
        let one = g.add(Symbolic::Lit(Literal::Int(1.into())));
        let [v, w, x, y] = fresh(&mut g);
        assume_less(&mut g, v, w);
        let unrelated = bin(&mut g, BinOp::LtI, x, y);
        g.rebuild();
        assert!(!always(&g, unrelated));
        let next = bin(&mut g, BinOp::AddI, w, one);
        g.union(v, next);
        g.rebuild();
        assert!(always(&g, unrelated));
    }

    /// 200 unknowns said to be the same one, and what is known of the ends.
    #[test]
    fn the_same_unknown() {
        let mut g = graph();
        let nine = g.add(Symbolic::Lit(Literal::Int(9.into())));
        let all = fresh::<200>(&mut g);
        let mut pc = Vec::new();
        for i in 1..200 {
            // Each with an earlier one, so that groups of all sizes meet.
            let same = bin(&mut g, BinOp::Eq, all[i], all[i & (i - 1)]);
            pc.push((same, Polarity::Positive));
        }
        let [other] = fresh(&mut g);
        let [low, high] = [(nine, all[199]), (other, all[199])]
            .map(|(x, y)| (bin(&mut g, BinOp::LtI, x, y), Polarity::Positive));
        let above = bin(&mut g, BinOp::LtI, nine, all[127]);
        let unrelated = bin(&mut g, BinOp::LtI, nine, other);
        let below = bin(&mut g, BinOp::LtI, all[64], nine);
        g.rebuild();
        pc.extend([low, high]);
        for _ in 0..2 {
            pc.reverse();
            let under = |goal| prove(&g, goal, pc.iter().copied());
            assert_eq!(under(above), Some(Proof::UnderPc));
            assert_eq!(under(unrelated), None);
            assert_eq!(under(FALSE), None);
            let contradiction = pc.iter().copied().chain([(below, Polarity::Positive)]);
            assert_eq!(prove(&g, FALSE, contradiction), Some(Proof::UnderPc));
        }
    }

    /// `2 * x < 5` gives `x <= 2`, however the class of `x` is found first: an equality
    /// does not say that it is an integer.
    #[test]
    fn equality_of_integers() {
        for eq_first in [false, true] {
            let mut g = graph();
            let [x, y] = fresh(&mut g);
            let [two, three, five] =
                [2, 3, 5].map(|i| g.add(Symbolic::Lit(Literal::Int(i.into()))));
            let twice = bin(&mut g, BinOp::MulI, two, x);
            let small = bin(&mut g, BinOp::LtI, twice, five);
            let same = bin(&mut g, BinOp::Eq, x, y);
            let goal = bin(&mut g, BinOp::LtI, y, three);
            g.rebuild();
            let mut pc = [(small, Polarity::Positive), (same, Polarity::Positive)];
            if eq_first {
                pc.reverse();
            }
            assert_eq!(prove(&g, goal, pc.into_iter()), Some(Proof::UnderPc));
        }
    }

    /// `x < 9 && y < 9`: from both, from one and the path condition, and not from one.
    #[test]
    fn conjunction() {
        let mut g = graph();
        let [x, y, z] = fresh(&mut g);
        let [nine, ten] = [9, 10].map(|i| g.add(Symbolic::Lit(Literal::Int(i.into()))));
        assume_less(&mut g, x, nine);
        assume_less(&mut g, y, nine);
        let [of_x, of_y, of_z] = [x, y, z].map(|x| bin(&mut g, BinOp::LtI, x, ten));
        let and = |g: &mut EGraph, a, b| g.add(Symbolic::Ite([a, b, FALSE]));
        let known = and(&mut g, of_x, of_y);
        let unknown = and(&mut g, known, of_z);
        // `!(!x || !y)`
        let [not_x, not_y] = [of_x, of_y].map(|a| g.add(Symbolic::Ite([a, FALSE, TRUE])));
        let either = g.add(Symbolic::Ite([not_x, TRUE, not_y]));
        let neither = g.add(Symbolic::Ite([either, FALSE, TRUE]));
        // A class that is a part of itself.
        let [circle] = fresh(&mut g);
        let own_part = and(&mut g, circle, of_x);
        g.union(circle, own_part);
        g.rebuild();
        let under_z = |goal| prove(&g, goal, [(of_z, Polarity::Positive)].into_iter());
        assert!(always(&g, known));
        assert!(always(&g, neither));
        assert!(!always(&g, unknown));
        assert_eq!(under_z(unknown), Some(Proof::UnderPc));
        assert_eq!(under_z(circle), None);
    }

    /// 100 conjunctions, each of the two before: `2^100` parts if each were read wherever
    /// it is used.
    #[test]
    fn shared_parts() {
        let mut g = graph();
        let [x] = fresh(&mut g);
        let [nine, ten] = [9, 10].map(|i| g.add(Symbolic::Lit(Literal::Int(i.into()))));
        assume_less(&mut g, x, nine);
        let mut goal = bin(&mut g, BinOp::LtI, x, ten);
        let mut other = bin(&mut g, BinOp::LtI, x, nine);
        for _ in 0..100 {
            let both = g.add(Symbolic::Ite([goal, other, FALSE]));
            other = g.add(Symbolic::Ite([other, goal, FALSE]));
            goal = both;
        }
        g.rebuild();
        assert!(always(&g, goal));
    }

    /// `b ==> c ==> x < 9` is a fact about `x` only where `b` and `c` hold.
    #[test]
    fn reads_behind_guards() {
        let mut g = graph();
        let [x, b, c] = fresh(&mut g);
        let [nine, ten] = [9, 10].map(|i| g.add(Symbolic::Lit(Literal::Int(i.into()))));
        let fact = bin(&mut g, BinOp::LtI, x, nine);
        let inner = g.add(Symbolic::Ite([c, fact, TRUE]));
        let outer = g.add(Symbolic::Ite([b, inner, TRUE]));
        g.union(outer, TRUE);
        let goal = bin(&mut g, BinOp::LtI, x, ten);
        g.rebuild();
        use Polarity::{Negative, Positive};
        for pc in [
            [(b, Positive), (c, Positive)],
            [(c, Positive), (b, Positive)],
        ] {
            assert_eq!(prove(&g, goal, pc.into_iter()), Some(Proof::UnderPc));
        }
        for pc in [
            vec![(b, Positive)],
            vec![(b, Positive), (c, Negative)],
            vec![],
        ] {
            assert_eq!(prove(&g, goal, pc.into_iter()), None);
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
