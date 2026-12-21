//! Linear arithmetic for **one goal**, by refuting its negation.
//!
//! Nothing here is a rule and nothing is written to the graph. [`proves`] negates
//! the goal and looks for a contradiction with the comparisons the graph has
//! decided: the `<` terms in its `true` and `false` classes.
//!
//! 1. A walk over the operands ([`Problem::walk`]) finds which classes arithmetic
//!    terms and comparisons connect to the goal. Only those are looked at further.
//! 2. Every class is one atom, and every arithmetic term in it one short equation
//!    (`x = a + b`). Sums are not multiplied out, so a deep one costs no more than
//!    its terms. The equations are eliminated by substitution.
//! 3. The comparisons left are eliminated by Fourier-Motzkin, so `i < j` and
//!    `j < n` give `i < n`, which bounds on single atoms do not.
//!
//! Every constraint is a fact of the graph or follows from what an operator means,
//! so a refutation is a proof wherever the graph's facts hold. Incomplete:
//!
//! - a product or quotient of two atoms is an atom;
//! - integers are only rounded, never split into cases;
//! - an equation is read off a term of a class the goal or a comparison reaches.
//!   `x + y == 10` puts `x + y` in the class of `10`, which is just a number;
//! - a problem that grows past [`LIMIT`] is given up.

use std::collections::{BTreeMap, BTreeSet};

use num::{BigInt, BigRational, Integer, One, Signed, Zero};

use crate::dhash::{HashMap, HashSet};
use crate::verify::egraph::{EGraph, FALSE, Id, Node, TRUE};
use crate::vmir::{BinOp, Literal};

/// The most comparisons an elimination may grow to, if it did not start with more.
/// Eliminating one atom can square their number, which over all atoms is doubly
/// exponential: this is what keeps the cost polynomial. A goal given up here goes
/// on to the other tiers and to Z3.
const LIMIT: usize = 400;
/// How many `&&` and `!` a goal is read through. Each level tries every term of a
/// class, and classes can be cyclic, so some bound is needed; goals are negated
/// comparisons or a conjunction of a few. A deeper one goes on to the other tiers,
/// which take it apart themselves.
const DEPTH: u32 = 6;

/// `c + sum of k * x`, no `k` zero.
#[derive(Clone, Debug, Default)]
struct Form {
    c: BigRational,
    terms: BTreeMap<Id, BigRational>,
}

fn int(n: i64) -> BigRational {
    BigRational::from_integer(n.into())
}

impl Form {
    /// `self += k * x`.
    fn add_atom(&mut self, k: &BigRational, x: Id) {
        let sum = self.terms.entry(x).or_default();
        *sum += k;
        if sum.is_zero() {
            self.terms.remove(&x);
        }
    }

    /// `self += k * o`.
    fn add(&mut self, k: &BigRational, o: &Form) {
        self.c += k * &o.c;
        for (x, v) in &o.terms {
            self.add_atom(&(k * v), *x);
        }
    }

    fn scale(&mut self, k: &BigRational) {
        if k.is_one() {
            return;
        }
        self.c *= k;
        self.terms.values_mut().for_each(|v| *v *= k);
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

/// Whether `goal` follows from the comparisons `g` has decided. For the goal
/// `false`, whether those connected to `about` contradict each other: the operands
/// of the comparison last assumed ([`compared`]).
pub(crate) fn proves(g: &EGraph, goal: Id, about: &[[Id; 2]]) -> bool {
    let mut p = Problem {
        g,
        ints: HashSet::default(),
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
    let (equations, facts) = p.connected(&roots);
    cases.into_iter().all(|case| {
        let mut facts = facts.clone();
        facts.extend(case.into_iter().map(|c| p.fact(c)));
        match substitute(equations.clone(), facts) {
            None => true,
            Some(facts) => p.eliminate(facts),
        }
    })
}

struct Problem<'g> {
    g: &'g EGraph,
    /// Classes that are integers: operands and results of integer operators.
    ints: HashSet<Id>,
}

/// What the arithmetic terms of a class say about it.
struct Meaning {
    /// `x = form`.
    equations: Vec<Form>,
    facts: Vec<Fact>,
}

impl<'g> Problem<'g> {
    fn known(&self, x: Id) -> Option<BigRational> {
        match self.g.known(x)? {
            Literal::Int(i) => Some(BigRational::from_integer(i)),
            Literal::Real(r) => Some(r),
            _ => None,
        }
    }

    /// `form += k * x`, a class whose number is known being that number.
    fn add(&self, form: &mut Form, k: &BigRational, x: Id) {
        match self.known(x) {
            Some(c) => form.c += k * c,
            None => form.add_atom(k, self.g.find(x)),
        }
    }

    fn sum(&self, summands: &[(BigRational, Id)]) -> Form {
        let mut form = Form::default();
        for (k, x) in summands {
            self.add(&mut form, k, *x);
        }
        form
    }

    fn fact(&self, c: Comparison) -> Fact {
        Fact {
            form: self.sum(&[(int(1), c.a), (int(-1), c.b)]),
            strict: c.strict,
        }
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

    /// The cases to refute for `goal` to be `want`, or `false` if it has no
    /// arithmetic reading.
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
        if depth == 0 || g.truth(goal).is_some() {
            return false;
        }
        for n in g.members(goal) {
            let start = out.len();
            let read = match n {
                Node::Bin(op @ (BinOp::LtI | BinOp::LtR), [a, b]) => {
                    out.push(vec![self.less(op, a, b, !want)]);
                    true
                }
                // To be refuted: `a < b` and `b < a`, each, or for `!(a == b)` that
                // neither holds.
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
        let between = |form: Form, lo: BigRational, hi: BigRational| {
            let (mut below, mut above) = (Form::default(), form);
            below.add(&int(-1), &above);
            below.c += lo;
            above.c -= hi;
            [below, above].map(|form| Fact {
                form,
                strict: false,
            })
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
                        let rest = self.sum(&[(int(1), a), (-k.clone(), x)]);
                        out.facts.extend(between(rest, int(0), k - int(1)));
                    }
                    continue;
                }
                Node::Cast(a) => self.sum(&[(int(1), a)]),
                // One of the arms: between them if both are known.
                Node::Ite([_, t, e]) => {
                    if let (Some(t), Some(e)) = (self.known(t), self.known(e)) {
                        let (lo, hi) = if t < e { (t, e) } else { (e, t) };
                        out.facts.extend(between(self.sum(&[(int(1), x)]), lo, hi));
                    }
                    continue;
                }
                _ => continue,
            };
            out.equations.push(equation);
        }
        out
    }

    /// The equations and facts connected to `roots`: `(x, form)` for `x = form`,
    /// the newest class first. A term is built after its operands, so
    /// [`substitute`] takes a sum apart from the top, one term at a time. From the
    /// bottom it would carry everything below into each sum above it.
    fn connected(&mut self, roots: &[Id]) -> (Vec<(Id, Form)>, Vec<Fact>) {
        let decided = self.decided();
        let mut reached = self.walk(roots, &decided);
        reached.sort_unstable_by(|a, b| b.cmp(a));
        let (mut equations, mut facts) = (Vec::new(), Vec::new());
        for &x in &reached {
            let meaning = self.meaning(x);
            equations.extend(meaning.equations.into_iter().map(|f| (x, f)));
            facts.extend(meaning.facts);
        }
        let reached: HashSet<Id> = reached.into_iter().collect();
        for c in decided {
            if [c.a, c.b]
                .iter()
                .any(|x| reached.contains(&self.g.find(*x)))
            {
                facts.push(self.fact(c));
            }
        }
        (equations, facts)
    }

    /// The classes connected to `roots`, through the arithmetic terms of classes and
    /// through `decided`. A class whose number is known connects nothing.
    fn walk(&mut self, roots: &[Id], decided: &[Comparison]) -> Vec<Id> {
        let g = self.g;
        // Every class below a root or a comparison, and what each is next to. The
        // terms point down only, so what is above a class is found from the
        // comparisons it is below.
        let mut next: HashMap<Id, Vec<Id>> = HashMap::default();
        let mut open: Vec<Id> = roots.to_vec();
        open.extend(decided.iter().flat_map(|c| [c.a, c.b]));
        let mut seen: HashSet<Id> = HashSet::default();
        while let Some(x) = open.pop() {
            let x = g.find(x);
            if self.known(x).is_some() || !seen.insert(x) {
                continue;
            }
            for a in self.operands(x) {
                let a = g.find(a);
                if self.known(a).is_none() {
                    next.entry(x).or_default().push(a);
                    next.entry(a).or_default().push(x);
                    open.push(a);
                }
            }
        }
        for c in decided {
            let (a, b) = (g.find(c.a), g.find(c.b));
            if self.known(a).is_none() && self.known(b).is_none() {
                next.entry(a).or_default().push(b);
                next.entry(b).or_default().push(a);
            }
        }
        let mut reached = Vec::new();
        let mut seen: HashSet<Id> = HashSet::default();
        let mut open: Vec<Id> = roots.iter().map(|x| g.find(*x)).collect();
        while let Some(x) = open.pop() {
            if self.known(x).is_none() && seen.insert(x) {
                reached.push(x);
                open.extend(next.get(&x).into_iter().flatten());
            }
        }
        reached
    }

    /// Whether the facts have no solution, by Fourier-Motzkin elimination.
    fn eliminate(&self, facts: Vec<Fact>) -> bool {
        let mut set = Facts::default();
        for f in facts {
            if !set.insert(self.normal(f)) {
                return true;
            }
        }
        let limit = LIMIT.max(set.len());
        while let Some((above, mut below)) = set.take_cheapest() {
            for (i, (p, f)) in above.iter().enumerate() {
                let last = i + 1 == above.len();
                for (n, h) in &mut below {
                    // The last use of a fact needs no copy of it, and the shorter
                    // side is added to the longer: a long sum is changed in place.
                    let strict = f.strict || h.strict;
                    let form = if last && h.form.terms.len() >= f.form.terms.len() {
                        let mut form = std::mem::take(&mut h.form);
                        form.scale(p);
                        form.add(n, &f.form);
                        form
                    } else {
                        let mut form = f.form.clone();
                        form.scale(n);
                        form.add(p, &h.form);
                        form
                    };
                    if !set.insert(self.normal(Fact { form, strict })) {
                        return true;
                    }
                    if set.len() > limit {
                        return false;
                    }
                }
            }
        }
        false
    }

    /// Scaled to coprime integer coefficients; over integers, rounded.
    fn normal(&self, f: Fact) -> Fact {
        let Fact {
            mut form,
            mut strict,
        } = f;
        if form.terms.is_empty() {
            return Fact { form, strict };
        }
        // Integers with a unit among them are coprime already.
        let ready = form.terms.values().all(|k| k.is_integer())
            && form.terms.values().any(|k| k.numer().magnitude().is_one());
        if !ready {
            let (mut gcd, mut lcm) = (BigInt::zero(), BigInt::one());
            for k in form.terms.values() {
                lcm = lcm.lcm(k.denom());
            }
            for k in form.terms.values() {
                gcd = gcd.gcd(&(k.numer() * (&lcm / k.denom())));
            }
            form.scale(&BigRational::new(lcm, gcd));
        }
        if form.terms.keys().all(|x| self.ints.contains(x)) {
            // `t + c < 0` is `t <= ceil(-c) - 1`, and `t + c <= 0` is `t <= floor(-c)`.
            let bound = -form.c.clone();
            let most = if strict {
                bound.ceil() - int(1)
            } else {
                bound.floor()
            };
            form.c = -most;
            strict = false;
        }
        Fact { form, strict }
    }
}

/// Use every equation `x = form` to eliminate an atom from the others and from
/// `facts`. `None` if they contradict each other.
fn substitute(equations: Vec<(Id, Form)>, facts: Vec<Fact>) -> Option<Vec<Fact>> {
    let n = equations.len();
    let mut names = Vec::with_capacity(n);
    let mut stricts = Vec::with_capacity(facts.len());
    // The equations as forms that are zero, then the facts.
    let mut rows: Vec<Form> = Vec::with_capacity(n + facts.len());
    for (x, mut form) in equations {
        form.add_atom(&int(-1), x);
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
        for x in row.terms.keys() {
            uses.entry(*x).or_default().insert(i);
        }
    }
    for i in 0..n {
        let zero = std::mem::take(&mut rows[i]);
        for x in zero.terms.keys() {
            uses.get_mut(x).expect("listed").remove(&i);
        }
        // The class itself, if it is still there.
        let Some((x, k)) = zero
            .terms
            .get_key_value(&names[i])
            .or_else(|| zero.terms.iter().next())
        else {
            if zero.c.is_zero() {
                continue;
            }
            return None;
        };
        for r in uses.remove(x).into_iter().flatten() {
            let row = &mut rows[r];
            let by = -(&row.terms[x] / k);
            row.add(&by, &zero);
            for y in zero.terms.keys().filter(|y| *y != x) {
                let of_y = uses.entry(*y).or_default();
                if row.terms.contains_key(y) {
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
    ids: HashMap<BTreeMap<Id, BigRational>, u32>,
    fresh: u32,
    /// The facts that bound each atom from above, and from below.
    uses: HashMap<Id, [BTreeSet<u32>; 2]>,
    /// How many facts eliminating each atom makes, and the atom.
    cost: BTreeSet<(usize, Id)>,
}

/// Facts about one atom, each with the size of its factor.
type Side = Vec<(BigRational, Fact)>;

impl Facts {
    fn len(&self) -> usize {
        self.all.len()
    }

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
                    (f.form.terms[&x].abs(), f)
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

    /// A sum nested deeper than the stack: once multiplying each part out by
    /// recursion overflowed it.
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

    /// Thousands of comparisons about one atom, almost all useless for the goal.
    #[test]
    fn many_comparisons() {
        let mut g = graph();
        let [x, lo, hi] = fresh(&mut g);
        for [a, b] in [[lo, x], [x, hi]] {
            let less = bin(&mut g, BinOp::LtI, a, b);
            g.union(less, TRUE);
        }
        for _ in 0..2_000 {
            let [a, b] = fresh(&mut g);
            for [a, b] in [[a, x], [x, b]] {
                let less = bin(&mut g, BinOp::LtI, a, b);
                g.union(less, TRUE);
            }
        }
        let goal = bin(&mut g, BinOp::LtI, lo, hi);
        let wrong = bin(&mut g, BinOp::LtI, hi, lo);
        g.rebuild();
        assert!(proves(&g, goal, &[]));
        assert!(!proves(&g, wrong, &[]));
    }
}
