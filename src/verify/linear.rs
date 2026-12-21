//! Linear arithmetic for **one goal**, by refuting its negation.
//!
//! Nothing here is a rule and nothing is written to the graph. [`proves`] negates
//! the goal and looks for a contradiction with the comparisons the graph has
//! decided: the `<` terms in its `true` and `false` classes.
//!
//! 1. Every class is one atom, and every arithmetic term in it one short equation
//!    (`x = a + b`), so a deep sum is only taken apart as far as needed.
//! 2. It works outward from the goal ([`Neighborhood`]): first with what is known
//!    about the goal's own atoms, then about the atoms those facts mention, and so
//!    on. Most goals need two or three facts, whatever else a method knows.
//! 3. Each time, the equations are eliminated by substitution and the comparisons
//!    left by Fourier-Motzkin, so `i < j` and `j < n` give `i < n`, which bounds on
//!    single atoms do not.
//!
//! Every constraint is a fact of the graph or follows from what an operator means,
//! so a refutation is a proof wherever the graph's facts hold. Incomplete:
//!
//! - a product or quotient of two atoms is an atom;
//! - integers are only rounded, never split into cases;
//! - an equation is read off a term of a class the goal or a comparison reaches.
//!   `x + y == 10` puts `x + y` in the class of `10`, which is just a number;
//! - a goal that takes more than [`FUEL`] is given up, and so may be one with
//!   numbers that do not fit [`Num`].

use std::collections::{BTreeMap, BTreeSet};

use num::rational::Ratio;
use num::{CheckedAdd as _, CheckedMul as _, Integer, One, Signed, ToPrimitive as _, Zero};

use crate::dhash::{HashMap, HashSet};
use crate::verify::egraph::{EGraph, FALSE, Id, Node, TRUE};
use crate::vmir::{BinOp, Literal};

/// How much one goal may cost, over all its cases and rounds: each constraint read or
/// combined costs its number of terms plus one.
///
/// Fourier-Motzkin is doubly exponential, and even the substitutions of a large
/// system cost more than asking Z3. So this tier is for goals that follow from a few
/// facts near them, and any other goes on to the other tiers and to Z3. Of 1,627
/// goals it proved in a sample of the benchmark suites, the dearest took 1,399.
const FUEL: usize = 3_000;
/// How many `&&` and `!` a goal is read through, which bounds the recursion. Goals are
/// negated comparisons or a conjunction of a few. A deeper one goes on to the other
/// tiers, which take it apart themselves.
const DEPTH: u32 = 6;

/// A coefficient. Fixed width, because this runs on every goal. A number that does not
/// [fit](fits) is never used: a constraint read from the graph with one is left out,
/// and a goal is given up if one comes up later. Both can only lose a proof.
type Num = Ratio<i128>;

/// Numerators and denominators stay below this in size. So negating, inverting,
/// rounding or subtracting one cannot overflow; products and sums are checked.
const WIDEST: u128 = 1 << 100;

fn int(n: i128) -> Num {
    Num::from_integer(n)
}

fn fits(k: Num) -> Option<Num> {
    (k.numer().unsigned_abs() < WIDEST && k.denom().unsigned_abs() < WIDEST).then_some(k)
}

fn mul(a: Num, b: Num) -> Option<Num> {
    fits(a.checked_mul(&b)?)
}

fn add(a: Num, b: Num) -> Option<Num> {
    fits(a.checked_add(&b)?)
}

/// `c + sum of k * x`, by ascending atom, no `k` zero. Its operations are `None` if a
/// number does not fit.
#[derive(Clone, Debug, Default)]
struct Form {
    c: Num,
    terms: Vec<(Id, Num)>,
}

impl Form {
    /// The coefficient of `x`.
    fn of(&self, x: Id) -> Option<Num> {
        let i = self.terms.binary_search_by_key(&x, |t| t.0).ok()?;
        Some(self.terms[i].1)
    }

    /// `self += k * x`.
    fn add_atom(&mut self, k: Num, x: Id) -> Option<()> {
        match self.terms.binary_search_by_key(&x, |t| t.0) {
            Err(_) if k.is_zero() => {}
            Err(i) => self.terms.insert(i, (x, k)),
            Ok(i) => {
                let sum = add(self.terms[i].1, k)?;
                if sum.is_zero() {
                    self.terms.remove(i);
                } else {
                    self.terms[i].1 = sum;
                }
            }
        }
        Some(())
    }

    /// `self += k * o`.
    fn add(&mut self, k: Num, o: &Form) -> Option<()> {
        self.c = add(self.c, mul(k, o.c)?)?;
        for &(x, v) in &o.terms {
            self.add_atom(mul(k, v)?, x)?;
        }
        Some(())
    }

    fn scale(&mut self, k: Num) -> Option<()> {
        if !k.is_one() {
            self.c = mul(self.c, k)?;
            for (_, v) in &mut self.terms {
                *v = mul(*v, k)?;
            }
        }
        Some(())
    }
}

/// `form < 0` if `strict`, else `form <= 0`.
#[derive(Clone, Debug)]
struct Fact {
    form: Form,
    strict: bool,
}

/// `a < b`, or `a <= b` if not `strict`, between two classes.
#[derive(Clone, Copy)]
struct Comparison {
    a: Id,
    b: Id,
    strict: bool,
}

/// The operands of the comparisons in `x`'s class.
pub(crate) fn compared(g: &EGraph, x: Id) -> Vec<[Id; 2]> {
    g.members(x)
        .filter_map(|n| match n {
            Node::Bin(BinOp::LtI | BinOp::LtR | BinOp::Eq, operands) => Some(operands),
            _ => None,
        })
        .collect()
}

/// Whether `goal` follows from the comparisons `g` has decided. The search starts at
/// the goal's atoms and at `about`, the operands of the comparison last assumed
/// ([`compared`]). The goal `false` has no atoms of its own, so without `about` it is
/// given up.
pub(crate) fn proves(g: &EGraph, goal: Id, about: &[[Id; 2]]) -> bool {
    let mut p = Problem {
        g,
        ints: HashSet::default(),
        read: HashSet::default(),
    };
    // Each case is to be refuted.
    let mut cases = Vec::new();
    if g.truth(goal) == Some(false) {
        if about.is_empty() {
            return false;
        }
        cases.push(Vec::new());
    } else if !p.negations(goal, true, DEPTH, &mut cases) {
        return false;
    }
    let roots: Vec<Id> = cases
        .iter()
        .flatten()
        .flat_map(|c| [c.a, c.b])
        .chain(about.iter().flatten().copied())
        .collect();
    let mut near = Neighborhood::new(&mut p, &roots);
    let mut tried = 0;
    let mut fuel = Fuel(FUEL);
    loop {
        let done = !near.grow(&p);
        // A system not much larger than the last would mostly repeat its work.
        if !done && near.size < tried + tried / 2 {
            continue;
        }
        tried = near.size;
        let mut gave_up = false;
        cases.retain(|case| {
            let mut facts = near.facts.clone();
            facts.extend(case.iter().filter_map(|c| p.fact(*c)));
            let refuted = refutes(&p, near.equations(), facts, &mut fuel);
            gave_up |= refuted.is_none();
            refuted != Some(true)
        });
        if cases.is_empty() {
            return true;
        }
        if done || gave_up {
            return false;
        }
    }
}

/// What is left of [`FUEL`].
struct Fuel(usize);

impl Fuel {
    /// Pay for reading or writing `form`. `None` if that is too much.
    fn spend(&mut self, form: &Form) -> Option<()> {
        self.0 = self.0.checked_sub(form.terms.len() + 1)?;
        Some(())
    }
}

/// Whether the constraints contradict each other. `None`: out of fuel, or a number
/// does not fit.
fn refutes(
    p: &Problem<'_>,
    equations: Vec<(Id, Form)>,
    facts: Vec<Fact>,
    fuel: &mut Fuel,
) -> Option<bool> {
    p.eliminate(substitute(equations, facts, fuel)?, fuel)
}

/// The equations and facts about the atoms within some distance of the goal's.
struct Neighborhood {
    decided: Vec<Comparison>,
    /// The comparisons each class is an operand of.
    compared: HashMap<Id, Vec<usize>>,
    /// The classes next to each: its operands, the sums it is an operand of as far as
    /// a comparison or the goal reaches them, and what it is compared with.
    next: HashMap<Id, Vec<Id>>,
    /// The classes looked at, and those to look at next.
    seen: HashSet<Id>,
    frontier: Vec<Id>,
    taken: HashSet<usize>,
    /// `x = form`, by `x`.
    equations: BTreeMap<Id, Vec<Form>>,
    facts: Vec<Fact>,
    /// How many equations and facts.
    size: usize,
}

impl Neighborhood {
    /// Nothing yet, around `roots`. One walk over the operands of the decided
    /// comparisons.
    fn new(p: &mut Problem<'_>, roots: &[Id]) -> Self {
        let g = p.g;
        let decided = p.decided();
        let mut next: HashMap<Id, Vec<Id>> = HashMap::default();
        let mut compared: HashMap<Id, Vec<usize>> = HashMap::default();
        let mut open: Vec<Id> = roots.to_vec();
        for (i, c) in decided.iter().enumerate() {
            open.extend([c.a, c.b]);
            let sides = [c.a, c.b].map(|x| g.find(x));
            let known = sides.map(|x| p.known(x).is_some());
            for (x, other) in [(0, 1), (1, 0)] {
                if !known[x] {
                    compared.entry(sides[x]).or_default().push(i);
                    if !known[other] {
                        next.entry(sides[x]).or_default().push(sides[other]);
                    }
                }
            }
        }
        // Terms point down only: which sums a class is in is found from above.
        let mut seen: HashSet<Id> = HashSet::default();
        while let Some(x) = open.pop() {
            let x = g.find(x);
            if p.known(x).is_some() || !seen.insert(x) {
                continue;
            }
            for a in p.operands(x) {
                let a = g.find(a);
                if p.known(a).is_none() {
                    next.entry(x).or_default().push(a);
                    next.entry(a).or_default().push(x);
                    open.push(a);
                }
            }
        }
        Self {
            decided,
            compared,
            next,
            seen: HashSet::default(),
            frontier: roots.iter().map(|x| g.find(*x)).collect(),
            taken: HashSet::default(),
            equations: BTreeMap::new(),
            facts: Vec::new(),
            size: 0,
        }
    }

    /// Take in what is known about the classes of the frontier, and move it one
    /// step out. `false` if there was nothing left to take in.
    fn grow(&mut self, p: &Problem<'_>) -> bool {
        for x in std::mem::take(&mut self.frontier) {
            if p.known(x).is_some() || !self.seen.insert(x) {
                continue;
            }
            let meaning = p.meaning(x);
            self.size += meaning.equations.len() + meaning.facts.len();
            self.facts.extend(meaning.facts);
            if !meaning.equations.is_empty() {
                self.equations.insert(x, meaning.equations);
            }
            for &i in self.compared.get(&x).into_iter().flatten() {
                if self.taken.insert(i) {
                    self.facts.extend(p.fact(self.decided[i]));
                    self.size += 1;
                }
            }
            let next = self.next.get(&x).into_iter().flatten();
            let seen = &self.seen;
            self.frontier
                .extend(next.copied().filter(|y| !seen.contains(y)));
        }
        !self.frontier.is_empty()
    }

    /// The equations, highest class first. Classes are numbered as they are built,
    /// so mostly a sum comes before its parts and [`substitute`] takes it apart from
    /// the top, a term at a time. From the bottom it would carry everything below
    /// into each sum above it. Only the cost depends on the order.
    fn equations(&self) -> Vec<(Id, Form)> {
        let all = self.equations.iter().rev();
        all.flat_map(|(x, forms)| forms.iter().map(|f| (*x, f.clone())))
            .collect()
    }
}

struct Problem<'g> {
    g: &'g EGraph,
    /// Classes that are integers: operands and results of integer operators.
    ints: HashSet<Id>,
    /// What [`Self::negations`] has read: a class, and the truth it was read for.
    read: HashSet<(Id, bool)>,
}

/// What the arithmetic terms of a class say about it.
struct Meaning {
    /// `x = form`.
    equations: Vec<Form>,
    facts: Vec<Fact>,
}

impl<'g> Problem<'g> {
    /// The number class `x` is known to be. One that does not fit is unknown.
    fn known(&self, x: Id) -> Option<Num> {
        fits(match self.g.known(x)? {
            Literal::Int(i) => int(i.to_i128()?),
            Literal::Real(r) => Num::new_raw(r.numer().to_i128()?, r.denom().to_i128()?),
            _ => return None,
        })
    }

    /// The sum of `k * x`, a class whose number is known being that number.
    fn sum(&self, summands: &[(Num, Id)]) -> Option<Form> {
        let mut form = Form::default();
        for &(k, x) in summands {
            match self.known(x) {
                Some(c) => form.c = add(form.c, mul(k, c)?)?,
                None => form.add_atom(k, self.g.find(x))?,
            }
        }
        Some(form)
    }

    fn fact(&self, c: Comparison) -> Option<Fact> {
        Some(Fact {
            form: self.sum(&[(int(1), c.a), (int(-1), c.b)])?,
            strict: c.strict,
        })
    }

    /// `a < b`, or its negation.
    fn less(&mut self, op: BinOp, a: Id, b: Id, holds: bool) -> Comparison {
        if op == BinOp::LtI {
            self.ints.extend([a, b].map(|x| self.g.find(x)));
        }
        let (a, b) = if holds { (a, b) } else { (b, a) };
        Comparison {
            a,
            b,
            strict: holds,
        }
    }

    /// The comparisons the graph has decided.
    fn decided(&mut self) -> Vec<Comparison> {
        let g = self.g;
        let mut out = Vec::new();
        for (side, holds) in [(TRUE, true), (FALSE, false)] {
            for n in g.members(side) {
                if let Node::Bin(op @ (BinOp::LtI | BinOp::LtR), [a, b]) = n {
                    out.push(self.less(op, a, b, holds));
                }
            }
        }
        out
    }

    /// Push onto `out` the cases that must all be refuted for `goal` to be `want`.
    /// Returns `false` if the goal has no arithmetic reading.
    ///
    /// A class is read once: many terms can share one, and it can contain itself, so
    /// reading it wherever it comes up would be exponential in `depth`. A goal that
    /// needs it a second time counts as having no reading.
    fn negations(
        &mut self,
        goal: Id,
        want: bool,
        depth: u32,
        out: &mut Vec<Vec<Comparison>>,
    ) -> bool {
        let g = self.g;
        if g.truth(goal) == Some(want) {
            return true;
        }
        if depth == 0 || g.truth(goal).is_some() || !self.read.insert((g.find(goal), want)) {
            return false;
        }
        for n in g.members(goal) {
            let start = out.len();
            let read = match n {
                Node::Bin(op @ (BinOp::LtI | BinOp::LtR), [a, b]) => {
                    out.push(vec![self.less(op, a, b, !want)]);
                    true
                }
                // `a == b` holds if `a < b` and `b < a` are each refuted (two cases),
                // `a != b` if `a <= b && b <= a` is (one case).
                Node::Bin(BinOp::Eq, [a, b]) => {
                    if self.is_numeric(a) || self.is_numeric(b) {
                        let strict = want;
                        let sides = [(a, b), (b, a)].map(|(a, b)| Comparison { a, b, strict });
                        if want {
                            out.extend(sides.map(|c| vec![c]));
                        } else {
                            out.push(sides.to_vec());
                        }
                        true
                    } else {
                        false
                    }
                }
                Node::Ite([c, t, e]) => {
                    let (t_, e_) = (g.truth(t), g.truth(e));
                    if (t_, e_) == (Some(false), Some(true)) {
                        self.negations(c, !want, depth - 1, out)
                    } else if want && e_ == Some(false) {
                        self.negations(c, true, depth - 1, out)
                            && self.negations(t, true, depth - 1, out)
                    } else {
                        false
                    }
                }
                _ => false,
            };
            if read {
                return true;
            }
            out.truncate(start);
        }
        false
    }

    /// Whether something arithmetic is known about `x`: its number, a term, or a
    /// decided comparison.
    fn is_numeric(&self, x: Id) -> bool {
        let x = self.g.find(x);
        self.known(x).is_some()
            || self.g.members(x).any(|n| match n {
                Node::Bin(op, _) => !matches!(op, BinOp::LtI | BinOp::LtR | BinOp::Eq),
                Node::Cast(_) => true,
                _ => false,
            })
            || [TRUE, FALSE].into_iter().any(|side| {
                self.g.members(side).any(|n| {
                    matches!(n, Node::Bin(BinOp::LtI | BinOp::LtR, [a, b])
                        if self.g.find(a) == x || self.g.find(b) == x)
                })
            })
    }

    /// The operands of the arithmetic terms in class `x` that [`Self::meaning`]
    /// reads, marking the integers among them and `x`.
    fn operands(&mut self, x: Id) -> Vec<Id> {
        use BinOp::*;
        let g = self.g;
        let mut out = Vec::new();
        for n in g.members(x) {
            match n {
                Node::Bin(op @ (AddI | SubI | MulI | DivI), [a, b]) => {
                    self.ints.extend([x, g.find(a), g.find(b)]);
                    if op != DivI || self.known(b).is_some() {
                        out.extend([a, b]);
                    }
                }
                Node::Bin(AddR | SubR | MulR | DivR, args) => out.extend(args),
                Node::Cast(a) => {
                    self.ints.insert(g.find(a));
                    out.push(a);
                }
                _ => {}
            }
        }
        out
    }

    /// What the terms of class `x` say about it.
    fn meaning(&self, x: Id) -> Meaning {
        use BinOp::*;
        let mut out = Meaning {
            equations: Vec::new(),
            facts: Vec::new(),
        };
        // `lo <= form <= hi`.
        let between = |form: Form, lo: Num, hi: Num| {
            let (mut below, mut above) = (form.clone(), form);
            below.scale(int(-1))?;
            below.c = add(below.c, lo)?;
            above.c = add(above.c, -hi)?;
            Some([below, above].map(|form| Fact {
                form,
                strict: false,
            }))
        };
        for n in self.g.members(x) {
            let equation = match n {
                Node::Bin(AddI | AddR, [a, b]) => self.sum(&[(int(1), a), (int(1), b)]),
                Node::Bin(SubI | SubR, [a, b]) => self.sum(&[(int(1), a), (int(-1), b)]),
                Node::Bin(MulI | MulR, [a, b]) => match (self.known(a), self.known(b)) {
                    (Some(k), _) => self.sum(&[(k, b)]),
                    (_, Some(k)) => self.sum(&[(k, a)]),
                    _ => continue,
                },
                Node::Bin(DivR, [a, b]) => match self.known(b) {
                    Some(k) if !k.is_zero() => self.sum(&[(k.recip(), a)]),
                    _ => continue,
                },
                // `0 <= a - k * x <= k - 1`, for a positive `k`.
                Node::Bin(DivI, [a, b]) => {
                    if let Some(k) = self.known(b).filter(|k| k.is_positive()) {
                        let rest = self.sum(&[(int(1), a), (-k, x)]);
                        let within = rest.and_then(|f| between(f, int(0), k - int(1)));
                        out.facts.extend(within.into_iter().flatten());
                    }
                    continue;
                }
                Node::Cast(a) => self.sum(&[(int(1), a)]),
                // One of the arms: between them if both are known.
                Node::Ite([_, t, e]) => {
                    if let (Some(t), Some(e)) = (self.known(t), self.known(e)) {
                        let (lo, hi) = if t < e { (t, e) } else { (e, t) };
                        let one = self.sum(&[(int(1), x)]);
                        let within = one.and_then(|f| between(f, lo, hi));
                        out.facts.extend(within.into_iter().flatten());
                    }
                    continue;
                }
                _ => continue,
            };
            out.equations.extend(equation);
        }
        out
    }

    /// Whether the facts have no solution, by Fourier-Motzkin elimination. `None`:
    /// as for [`refutes`].
    fn eliminate(&self, facts: Vec<Fact>, fuel: &mut Fuel) -> Option<bool> {
        let mut set = Facts::default();
        for f in facts {
            fuel.spend(&f.form)?;
            if !set.insert(self.normal(f)?) {
                return Some(true);
            }
        }
        while let Some((above, mut below)) = set.take_cheapest() {
            for (i, (p, f)) in above.iter().enumerate() {
                let last = i + 1 == above.len();
                for (n, h) in &mut below {
                    // The last use of a fact needs no copy of it, and the shorter
                    // side is added to the longer: a long sum is changed in place.
                    fuel.spend(&f.form)?;
                    fuel.spend(&h.form)?;
                    let strict = f.strict || h.strict;
                    let form = if last && h.form.terms.len() >= f.form.terms.len() {
                        let mut form = std::mem::take(&mut h.form);
                        form.scale(*p)?;
                        form.add(*n, &f.form)?;
                        form
                    } else {
                        let mut form = f.form.clone();
                        form.scale(*n)?;
                        form.add(*p, &h.form)?;
                        form
                    };
                    if !set.insert(self.normal(Fact { form, strict })?) {
                        return Some(true);
                    }
                }
            }
        }
        Some(false)
    }

    /// Scaled to coprime integer coefficients; over integers, rounded.
    fn normal(&self, f: Fact) -> Option<Fact> {
        let Fact {
            mut form,
            mut strict,
        } = f;
        let (mut gcd, mut lcm) = (0, int(1));
        for (_, k) in &form.terms {
            // `lcm` of the two, checked: `Integer::lcm` multiplies them unchecked.
            let d = *k.denom();
            lcm = mul(lcm, int(d / d.gcd(lcm.numer())))?;
        }
        for (_, k) in &form.terms {
            gcd = gcd.gcd(mul(*k, lcm)?.numer());
        }
        if gcd == 0 {
            return Some(Fact { form, strict });
        }
        form.scale(lcm / int(gcd))?;
        if form.terms.iter().all(|(x, _)| self.ints.contains(x)) {
            // `t + c < 0` is `t <= ceil(-c) - 1`, and `t + c <= 0` is `t <= floor(-c)`.
            let most = if strict {
                (-form.c).ceil() - int(1)
            } else {
                (-form.c).floor()
            };
            form.c = fits(-most)?;
            strict = false;
        }
        Some(Fact { form, strict })
    }
}

/// Use every equation `x = form` to eliminate an atom from the others and from
/// `facts`. The facts left, or `0 < 0` if the equations contradict each other.
/// `None`: as for [`refutes`].
fn substitute(equations: Vec<(Id, Form)>, facts: Vec<Fact>, fuel: &mut Fuel) -> Option<Vec<Fact>> {
    let n = equations.len();
    let mut names = Vec::with_capacity(n);
    let mut stricts = Vec::with_capacity(facts.len());
    // The equations as forms that are zero, then the facts.
    let mut rows: Vec<Form> = Vec::with_capacity(n + facts.len());
    for (x, mut form) in equations {
        form.add_atom(int(-1), x)?;
        names.push(x);
        rows.push(form);
    }
    for f in facts {
        stricts.push(f.strict);
        rows.push(f.form);
    }
    // The rows each atom is in.
    let mut uses: HashMap<Id, BTreeSet<usize>> = HashMap::default();
    for (i, row) in rows.iter().enumerate() {
        fuel.spend(row)?;
        for (x, _) in &row.terms {
            uses.entry(*x).or_default().insert(i);
        }
    }
    for i in 0..n {
        let zero = std::mem::take(&mut rows[i]);
        for (x, _) in &zero.terms {
            uses.get_mut(x).expect("listed").remove(&i);
        }
        // The class itself, if it is still there.
        let of_name = zero.of(names[i]).map(|k| (names[i], k));
        let Some((x, k)) = of_name.or_else(|| zero.terms.first().copied()) else {
            if zero.c.is_zero() {
                continue;
            }
            return Some(vec![Fact {
                form: Form::default(),
                strict: true,
            }]);
        };
        for r in uses.remove(&x).into_iter().flatten() {
            let row = &mut rows[r];
            fuel.spend(&zero)?;
            let by = mul(-row.of(x).expect("listed"), k.recip())?;
            row.add(by, &zero)?;
            for (y, _) in zero.terms.iter().filter(|(y, _)| *y != x) {
                let of_y = uses.entry(*y).or_default();
                if row.of(*y).is_some() {
                    of_y.insert(r);
                } else {
                    of_y.remove(&r);
                }
            }
        }
    }
    let facts = rows.into_iter().skip(n).zip(stricts);
    Some(facts.map(|(form, strict)| Fact { form, strict }).collect())
}

/// Facts under elimination, the tightest one of each left-hand side.
#[derive(Default)]
struct Facts {
    all: BTreeMap<u32, Fact>,
    /// The fact with these terms.
    ids: HashMap<Vec<(Id, Num)>, u32>,
    fresh: u32,
    /// The facts that bound each atom from above, and from below.
    uses: HashMap<Id, [BTreeSet<u32>; 2]>,
    /// How many facts eliminating each atom makes, and the atom.
    cost: BTreeSet<(usize, Id)>,
}

/// Facts about one atom, each with the size of its factor.
type Side = Vec<(Num, Fact)>;

impl Facts {
    /// Add a normal fact. `false` if it cannot hold.
    fn insert(&mut self, f: Fact) -> bool {
        if f.form.terms.is_empty() {
            return f.form.c.is_negative() || (f.form.c.is_zero() && !f.strict);
        }
        if let Some(id) = self.ids.get(&f.form.terms) {
            let old = self.all.get_mut(id).expect("listed");
            if (&f.form.c, f.strict) > (&old.form.c, old.strict) {
                *old = f;
            }
            return true;
        }
        let id = self.fresh;
        self.fresh += 1;
        self.list(id, &f, true);
        self.ids.insert(f.form.terms.clone(), id);
        self.all.insert(id, f);
        true
    }

    /// Add `id` to the uses of its atoms, or take it out.
    fn list(&mut self, id: u32, f: &Fact, add: bool) {
        for (x, k) in &f.form.terms {
            let sides = self.uses.entry(*x).or_default();
            self.cost.remove(&(sides[0].len() * sides[1].len(), *x));
            let side = &mut sides[usize::from(k.is_negative())];
            if add {
                side.insert(id);
            } else {
                side.remove(&id);
            }
            if sides.iter().any(|s| !s.is_empty()) {
                self.cost.insert((sides[0].len() * sides[1].len(), *x));
            }
        }
    }

    /// Take out the facts about the atom whose elimination makes the fewest: those
    /// that bound it from above and from below. `None` if no facts are left.
    fn take_cheapest(&mut self) -> Option<(Side, Side)> {
        let (_, x) = *self.cost.first()?;
        let ids = self.uses[&x].clone();
        let [above, below] = ids.map(|side| {
            side.into_iter()
                .map(|id| {
                    let f = self.all.remove(&id).expect("listed");
                    self.ids.remove(&f.form.terms);
                    self.list(id, &f, false);
                    (f.form.of(x).expect("listed").abs(), f)
                })
                .collect()
        });
        Some((above, below))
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

    /// `x + y1 + .. + yn`, all different.
    fn deep(g: &mut EGraph, mut x: Id, n: usize) -> Id {
        for _ in 0..n {
            let [y] = fresh(g);
            x = bin(g, BinOp::AddI, x, y);
        }
        x
    }

    /// A sum so deep that recursing over it would overflow the stack.
    #[test]
    fn deep_sums() {
        let mut g = graph();
        let [x, a, b] = fresh(&mut g);
        let sum = deep(&mut g, x, 20_000);
        let less = bin(&mut g, BinOp::LtI, sum, a);
        g.union(less, TRUE);
        let next = bin(&mut g, BinOp::LtI, a, b);
        g.union(next, TRUE);
        let goal = bin(&mut g, BinOp::LtI, sum, b);
        let wrong = bin(&mut g, BinOp::LtI, b, sum);
        // `sum < sum + b - x`, which also reaches the sum from its bottom.
        let below = bin(&mut g, BinOp::LtI, x, b);
        g.union(below, TRUE);
        let more = bin(&mut g, BinOp::AddI, sum, b);
        let more = bin(&mut g, BinOp::SubI, more, x);
        let cancels = bin(&mut g, BinOp::LtI, sum, more);
        g.rebuild();
        assert!(proves(&g, cancels, &[]));
        assert!(proves(&g, goal, &[]));
        assert!(!proves(&g, wrong, &[]));
    }

    /// The sizes around which arithmetic on 128 bits would wrap.
    #[test]
    fn numbers_that_do_not_fit() {
        let most = int(WIDEST as i128 - 1);
        assert_eq!(fits(most), Some(most));
        assert_eq!(fits(-most), Some(-most));
        assert_eq!(fits(most + int(1)), None);
        assert_eq!(fits(int(i128::MIN)), None);
        assert_eq!(fits(int(i128::MAX)), None);
        assert_eq!(mul(int(-1 << 64), int(1 << 63)), None);
        assert_eq!(add(most, int(1)), None);

        // The common denominator is `2^64 * (2^64 - 1)`.
        let mut g = graph();
        let [x, y] = fresh(&mut g);
        let p = Problem {
            g: &g,
            ints: [x, y].into_iter().collect(),
            read: HashSet::default(),
        };
        let wide = Form {
            c: int(0),
            terms: vec![(x, Num::new(-1, 1 << 64)), (y, Num::new(-1, (1 << 64) - 1))],
        };
        let fact = |form| Fact { form, strict: true };
        assert!(p.normal(fact(wide)).is_none());

        // `x / 2 + y / 3 < 1 / 6` is `3 x + 2 y <= 0`.
        let small = Form {
            c: Num::new(-1, 6),
            terms: vec![(x, Num::new(1, 2)), (y, Num::new(1, 3))],
        };
        let normal = p.normal(fact(small)).expect("fits");
        assert_eq!(normal.form.terms, [(x, int(3)), (y, int(2))]);
        assert_eq!((normal.form.c, normal.strict), (int(0), false));
    }

    /// `goal == (x < i && goal)` for many `i`: conjunctions that lead back to their own
    /// class. The goal follows from the last member, but needs itself for the others.
    #[test]
    fn goal_with_many_terms() {
        let mut g = graph();
        let [goal, a, b, c] = fresh(&mut g);
        for _ in 0..200 {
            let [x, i] = fresh(&mut g);
            let less = bin(&mut g, BinOp::LtI, x, i);
            let both = g.add(Symbolic::Ite([less, goal, FALSE]));
            g.union(goal, both);
        }
        g.rebuild();
        assert!(!proves(&g, goal, &[]));

        for [a, b] in [[a, b], [b, c]] {
            let less = bin(&mut g, BinOp::LtI, a, b);
            g.union(less, TRUE);
        }
        let less = bin(&mut g, BinOp::LtI, a, c);
        g.union(goal, less);
        g.rebuild();
        assert!(proves(&g, goal, &[]));
    }

    /// A running sum of bounded parts: each step needs only the one before it.
    #[test]
    fn running_sum() {
        let mut g = graph();
        let zero = g.add(Symbolic::Lit(Literal::Int(0.into())));
        let [mut sum] = fresh(&mut g);
        let start = bin(&mut g, BinOp::LtI, sum, zero);
        g.union(start, FALSE);
        for _ in 0..300 {
            let [part] = fresh(&mut g);
            let negative = bin(&mut g, BinOp::LtI, part, zero);
            g.union(negative, FALSE);
            sum = bin(&mut g, BinOp::AddI, sum, part);
            let negative = bin(&mut g, BinOp::LtI, sum, zero);
            let goal = g.add(Symbolic::Ite([negative, FALSE, TRUE]));
            g.rebuild();
            assert!(proves(&g, goal, &[]));
            g.union(negative, FALSE);
        }
    }

    /// Thousands of comparisons about one atom. The goal that holds needs two of
    /// them. The one that does not would pair everything below `x` with everything
    /// above it, and is given up.
    #[test]
    fn many_comparisons() {
        let mut g = graph();
        let [x, lo, hi] = fresh(&mut g);
        let mut pairs = vec![[lo, x], [x, hi]];
        for _ in 0..2_000 {
            let [a, b] = fresh(&mut g);
            pairs.extend([[a, x], [x, b]]);
        }
        for [a, b] in pairs {
            let less = bin(&mut g, BinOp::LtI, a, b);
            g.union(less, TRUE);
        }
        let goal = bin(&mut g, BinOp::LtI, lo, hi);
        let wrong = bin(&mut g, BinOp::LtI, hi, lo);
        g.rebuild();
        assert!(proves(&g, goal, &[]));
        assert!(!proves(&g, wrong, &[]));
    }
}
