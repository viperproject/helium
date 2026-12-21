//! Linear arithmetic for **one goal**, by refuting its negation.
//!
//! Nothing here is a rule and nothing is written to the graph. [`proves`] negates
//! the goal and looks for a contradiction with the comparisons the graph has
//! decided: the `<` terms in its `true` and `false` classes. Only those connected
//! to the goal through shared atoms are used. Equations are eliminated by
//! substitution and comparisons by Fourier-Motzkin, so `i < j` and `j < n` give
//! `i < n`, which bounds on single atoms do not.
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

use crate::dhash::HashMap;
use crate::verify::egraph::{EGraph, FALSE, Id, Node, TRUE};
use crate::vmir::{BinOp, Literal};

/// The most comparisons an elimination may hold. Eliminating one atom can square
/// their number, which over all atoms is doubly exponential: this is what keeps the
/// cost polynomial. A goal given up here goes on to the other tiers and to Z3.
const LIMIT: usize = 400;
/// How far a goal is taken apart (`&&`, `!`).
const DEPTH: u32 = 6;

/// `c + sum of k * x`, no `k` zero.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
struct Form {
    c: BigRational,
    terms: BTreeMap<Id, BigRational>,
}

fn int(n: i64) -> BigRational {
    BigRational::from_integer(n.into())
}

impl Form {
    fn constant(c: BigRational) -> Form {
        Form {
            c,
            terms: BTreeMap::new(),
        }
    }

    fn atom(x: Id) -> Form {
        Form {
            c: Zero::zero(),
            terms: BTreeMap::from([(x, One::one())]),
        }
    }

    /// `self + k * o`.
    fn plus(mut self, k: &BigRational, o: &Form) -> Form {
        self.c += k * &o.c;
        for (x, v) in &o.terms {
            *self.terms.entry(*x).or_default() += k * v;
        }
        self.terms.retain(|_, v| !v.is_zero());
        self
    }

    fn minus(self, o: &Form) -> Form {
        self.plus(&int(-1), o)
    }
}

/// `form < 0` if `strict`, else `form <= 0`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Fact {
    form: Form,
    strict: bool,
}

struct Problem<'g> {
    g: &'g EGraph,
    forms: HashMap<Id, Form>,
    /// Atoms that are integers.
    ints: BTreeSet<Id>,
    /// What the terms met so far mean: forms that are zero, and facts.
    zero: Vec<Form>,
    facts: Vec<Fact>,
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
        forms: HashMap::default(),
        ints: BTreeSet::new(),
        zero: Vec::new(),
        facts: Vec::new(),
    };
    let mut cases = Vec::new();
    let mut seeds = BTreeSet::new();
    if g.truth(goal) == Some(false) {
        if about.is_empty() {
            return false;
        }
        for x in about.iter().flatten() {
            seeds.extend(p.form(*x, false).terms.into_keys());
        }
        cases.push(Vec::new());
    } else if !p.negations(goal, true, DEPTH, &mut cases) {
        return false;
    }
    for (side, holds) in [(TRUE, true), (FALSE, false)] {
        for n in g.members(side) {
            if let Node::Bin(op @ (BinOp::LtI | BinOp::LtR), [a, b]) = n {
                let f = p.less(op, a, b, holds);
                p.facts.push(f);
            }
        }
    }
    cases.into_iter().all(|case| p.refutes(case, &seeds))
}

impl Problem<'_> {
    fn known(&self, x: Id) -> Option<BigRational> {
        match self.g.known(x)? {
            Literal::Int(i) => Some(BigRational::from_integer(i)),
            Literal::Real(r) => Some(r),
            _ => None,
        }
    }

    /// `a < b`, or its negation.
    fn less(&mut self, op: BinOp, a: Id, b: Id, holds: bool) -> Fact {
        let is_int = op == BinOp::LtI;
        let (a, b) = (self.form(a, is_int), self.form(b, is_int));
        if holds {
            Fact {
                form: a.minus(&b),
                strict: true,
            }
        } else {
            Fact {
                form: b.minus(&a),
                strict: false,
            }
        }
    }

    /// The cases to refute for `goal` to be `want`, or `false` if it has no
    /// arithmetic reading.
    fn negations(&mut self, goal: Id, want: bool, depth: u32, out: &mut Vec<Vec<Fact>>) -> bool {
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
                    let f = self.less(op, a, b, !want);
                    out.push(vec![f]);
                    true
                }
                // To be refuted: `a < b` and `b < a`, each, or for `!(a == b)` that
                // neither holds.
                Node::Bin(BinOp::Eq, [a, b]) => {
                    let numeric = |x| self.known(x).is_some() || self.is_arithmetic(x);
                    if numeric(a) || numeric(b) || self.bounded(a) {
                        let d = self.form(a, false).minus(&self.form(b, false));
                        let e = Form::default().minus(&d);
                        let [d, e] = [d, e].map(|form| Fact { form, strict: want });
                        if want {
                            out.extend([vec![d], vec![e]]);
                        } else {
                            out.push(vec![d, e]);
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

    fn is_arithmetic(&self, x: Id) -> bool {
        self.g.members(x).any(|n| match n {
            Node::Bin(op, _) => !matches!(op, BinOp::LtI | BinOp::LtR | BinOp::Eq),
            Node::Cast(_) => true,
            _ => false,
        })
    }

    /// Whether a decided comparison is about `x` itself.
    fn bounded(&self, x: Id) -> bool {
        let x = self.g.find(x);
        [TRUE, FALSE].into_iter().any(|side| {
            self.g.members(side).any(|n| {
                matches!(n, Node::Bin(BinOp::LtI | BinOp::LtR, [a, b])
                    if self.g.find(a) == x || self.g.find(b) == x)
            })
        })
    }

    /// The form of a class: that of its arithmetic term with the fewest atoms,
    /// else the class as an atom. The other arithmetic terms are equations.
    fn form(&mut self, x: Id, is_int: bool) -> Form {
        let g = self.g;
        let x = g.find(x);
        if is_int {
            self.ints.insert(x);
        }
        if let Some(f) = self.forms.get(&x) {
            return f.clone();
        }
        if let Some(c) = self.known(x) {
            return Form::constant(c);
        }
        let atom = Form::atom(x);
        // Where a cycle comes back to `x`, it is the atom.
        self.forms.insert(x, atom.clone());
        let mut all: BTreeSet<Form> = BTreeSet::new();
        for n in g.members(x) {
            match n {
                Node::Bin(op, [a, b]) => {
                    if let Some(f) = self.binary(x, op, a, b) {
                        all.insert(f);
                    }
                }
                Node::Cast(a) => {
                    all.insert(self.form(a, true));
                }
                Node::Ite([_, t, e]) => {
                    // One of the arms: between them if both are known.
                    if let (Some(t), Some(e)) = (self.known(t), self.known(e)) {
                        let (lo, hi) = if t < e { (t, e) } else { (e, t) };
                        let f = |form| Fact {
                            form,
                            strict: false,
                        };
                        self.facts.push(f(Form::constant(lo).minus(&atom)));
                        self.facts.push(f(atom.clone().minus(&Form::constant(hi))));
                    }
                }
                _ => {}
            }
        }
        let best = all
            .iter()
            .filter(|f| !f.terms.contains_key(&x))
            .min_by_key(|f| f.terms.len())
            .cloned()
            .unwrap_or_else(|| atom.clone());
        all.insert(atom);
        for f in all {
            let d = f.minus(&best);
            if d != Form::default() {
                self.zero.push(d);
            }
        }
        self.forms.insert(x, best.clone());
        best
    }

    fn binary(&mut self, x: Id, op: BinOp, a: Id, b: Id) -> Option<Form> {
        use BinOp::*;
        let is_int = matches!(op, AddI | SubI | MulI | DivI);
        Some(match op {
            AddI | AddR => self.form(a, is_int).plus(&int(1), &self.form(b, is_int)),
            SubI | SubR => self.form(a, is_int).minus(&self.form(b, is_int)),
            MulI | MulR => match (self.known(a), self.known(b)) {
                (Some(k), _) => Form::default().plus(&k, &self.form(b, is_int)),
                (_, Some(k)) => Form::default().plus(&k, &self.form(a, is_int)),
                _ => return None,
            },
            DivR => {
                let k = self.known(b).filter(|k| !k.is_zero())?;
                Form::default().plus(&k.recip(), &self.form(a, is_int))
            }
            // `k * x <= a <= k * x + k - 1`, for a positive `k`.
            DivI => {
                let k = self.known(b).filter(|k| k.is_positive())?;
                let rest = self.form(a, true).plus(&-k.clone(), &Form::atom(x));
                let most = Form::constant(k - int(1));
                let f = |form| Fact {
                    form,
                    strict: false,
                };
                self.facts.push(f(Form::default().minus(&rest)));
                self.facts.push(f(rest.minus(&most)));
                return None;
            }
            _ => return None,
        })
    }

    /// Whether `case` contradicts what is known.
    fn refutes(&self, case: Vec<Fact>, seeds: &BTreeSet<Id>) -> bool {
        // The facts and equations connected to it.
        let mut atoms: BTreeSet<Id> = case
            .iter()
            .flat_map(|f| f.form.terms.keys().copied())
            .chain(seeds.iter().copied())
            .collect();
        let (mut facts, mut zero) = (case, Vec::new());
        let mut open_facts: Vec<&Fact> = self.facts.iter().collect();
        let mut open_zero: Vec<&Form> = self.zero.iter().collect();
        loop {
            let before = atoms.len();
            let touches =
                |f: &Form, atoms: &BTreeSet<Id>| f.terms.keys().any(|x| atoms.contains(x));
            open_facts.retain(|f| {
                let hit = touches(&f.form, &atoms);
                if hit {
                    atoms.extend(f.form.terms.keys());
                    facts.push((*f).clone());
                }
                !hit
            });
            open_zero.retain(|f| {
                let hit = touches(f, &atoms);
                if hit {
                    atoms.extend(f.terms.keys());
                    zero.push((*f).clone());
                }
                !hit
            });
            if atoms.len() == before {
                break;
            }
        }
        // Gaussian elimination of the equations.
        while let Some(z) = zero.pop() {
            let Some((&x, k)) = z.terms.iter().next() else {
                if z.c.is_zero() {
                    continue;
                }
                return true;
            };
            let k = k.clone();
            let subst = |f: &mut Form| {
                if let Some(v) = f.terms.get(&x) {
                    let by = -(v / &k);
                    *f = std::mem::take(f).plus(&by, &z);
                }
            };
            zero.iter_mut().for_each(subst);
            facts.iter_mut().for_each(|f| subst(&mut f.form));
        }
        self.eliminate(facts)
    }

    /// Fourier-Motzkin: whether the facts have no solution.
    fn eliminate(&self, facts: Vec<Fact>) -> bool {
        let mut set: BTreeMap<BTreeMap<Id, BigRational>, (BigRational, bool)> = BTreeMap::new();
        let add = |set: &mut BTreeMap<_, (BigRational, bool)>, f: Fact| -> bool {
            let f = self.normal(f);
            if f.form.terms.is_empty() {
                return f.form.c.is_positive() || (f.form.c.is_zero() && f.strict);
            }
            let new = (f.form.c, f.strict);
            let old = set.entry(f.form.terms).or_insert_with(|| new.clone());
            if new > *old {
                *old = new;
            }
            false
        };
        for f in facts {
            if add(&mut set, f) {
                return true;
            }
        }
        loop {
            // The atom that leaves the fewest facts behind.
            let mut count: BTreeMap<Id, (usize, usize)> = BTreeMap::new();
            for terms in set.keys() {
                for (x, k) in terms {
                    let c = count.entry(*x).or_default();
                    if k.is_positive() { c.0 += 1 } else { c.1 += 1 }
                }
            }
            let Some((&x, _)) = count.iter().min_by_key(|(_, (p, n))| p * n) else {
                return false;
            };
            let (mut above, mut below) = (Vec::new(), Vec::new());
            let mut rest = BTreeMap::new();
            for (terms, (c, strict)) in std::mem::take(&mut set) {
                match terms.get(&x).cloned() {
                    None => {
                        rest.insert(terms, (c, strict));
                    }
                    Some(k) => {
                        let side = if k.is_positive() {
                            &mut above
                        } else {
                            &mut below
                        };
                        side.push((
                            k.abs(),
                            Fact {
                                form: Form { c, terms },
                                strict,
                            },
                        ));
                    }
                }
            }
            set = rest;
            for (p, f) in &above {
                for (n, h) in &below {
                    let form = Form::default().plus(n, &f.form).plus(p, &h.form);
                    if add(
                        &mut set,
                        Fact {
                            form,
                            strict: f.strict || h.strict,
                        },
                    ) {
                        return true;
                    }
                    if set.len() > LIMIT {
                        return false;
                    }
                }
            }
        }
    }

    /// Scaled to coprime integer coefficients; over integers, rounded.
    fn normal(&self, f: Fact) -> Fact {
        let Fact {
            mut form,
            mut strict,
        } = f;
        let (mut gcd, mut lcm) = (BigInt::zero(), BigInt::one());
        for k in form.terms.values() {
            lcm = lcm.lcm(k.denom());
        }
        for k in form.terms.values() {
            gcd = gcd.gcd(&(k * BigRational::from_integer(lcm.clone())).to_integer());
        }
        if gcd.is_zero() {
            return Fact { form, strict };
        }
        let by = BigRational::new(lcm, gcd);
        form = Form::default().plus(&by, &form);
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
