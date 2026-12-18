//! Linear arithmetic over e-classes: the values the rules of
//! [`crate::verify::rewrite::linear`] compute with.
//!
//! A [`Form`] is `c + Σ kᵢ·xᵢ`, its atoms `xᵢ` classes of one numeric sort. An
//! [`Interval`] is what is known about the value of a form. Both are interned
//! ([`Linear`]), so that they fit an egglog column.
//!
//! Interning means that a form does **not** follow the unions of its atoms: the
//! rules keep the atoms of every form in a table of classes, see there.

use std::cmp::Ordering;
use std::sync::RwLock;

use indexmap::IndexSet;
use num::{BigRational, One, Signed, Zero};
use rustc_hash::FxBuildHasher;

use crate::verify::egraph::Id;
use crate::vmir::Literal;

/// The numeric sorts. Part of a form: `3` the integer and `3` the real are
/// different values, whose classes must never be merged.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Sort {
    Int,
    Real,
}

/// See the module docs.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(crate) struct Form {
    pub(crate) sort: Sort,
    pub(crate) constant: BigRational,
    /// No atom twice, no coefficient zero, the largest atom first.
    terms: Vec<(Id, BigRational)>,
}

impl Form {
    pub(crate) fn constant(sort: Sort, constant: BigRational) -> Self {
        Self {
            sort,
            constant,
            terms: Vec::new(),
        }
    }

    pub(crate) fn atom(sort: Sort, x: Id) -> Self {
        Self {
            sort,
            constant: BigRational::zero(),
            terms: vec![(x, BigRational::one())],
        }
    }

    /// The numeric literal `lit`.
    pub(crate) fn of_literal(lit: &Literal) -> Option<Self> {
        match lit {
            Literal::Int(n) => Some(Self::constant(
                Sort::Int,
                BigRational::from_integer(n.clone()),
            )),
            Literal::Real(r) => Some(Self::constant(Sort::Real, r.clone())),
            _ => None,
        }
    }

    pub(crate) fn atoms(&self) -> impl ExactSizeIterator<Item = Id> + '_ {
        self.terms.iter().map(|t| t.0)
    }

    pub(crate) fn terms(&self) -> &[(Id, BigRational)] {
        &self.terms
    }

    pub(crate) fn is_constant(&self) -> bool {
        self.terms.is_empty()
    }

    /// The atom this form is, if it is nothing else.
    pub(crate) fn as_atom(&self) -> Option<Id> {
        match &self.terms[..] {
            [(x, k)] if k.is_one() && self.constant.is_zero() => Some(*x),
            _ => None,
        }
    }

    /// `self + k·other`.
    pub(crate) fn plus(&self, k: &BigRational, other: &Form) -> Form {
        assert_eq!(self.sort, other.sort, "a sum of two sorts");
        let mut terms = Vec::with_capacity(self.terms.len() + other.terms.len());
        let (mut a, mut b) = (self.terms.iter().peekable(), other.terms.iter().peekable());
        loop {
            let order = match (a.peek(), b.peek()) {
                (None, None) => break,
                (Some(_), None) => Ordering::Greater,
                (None, Some(_)) => Ordering::Less,
                (Some(x), Some(y)) => x.0.cmp(&y.0),
            };
            let term = match order {
                Ordering::Greater => a.next().expect("peeked").clone(),
                Ordering::Less => {
                    let (y, c) = b.next().expect("peeked");
                    (*y, k * c)
                }
                Ordering::Equal => {
                    let ((x, c), (_, d)) = (a.next().expect("peeked"), b.next().expect("peeked"));
                    (*x, c + k * d)
                }
            };
            if !term.1.is_zero() {
                terms.push(term);
            }
        }
        Form {
            sort: self.sort,
            constant: &self.constant + k * &other.constant,
            terms,
        }
    }

    pub(crate) fn minus(&self, other: &Form) -> Form {
        self.plus(&-BigRational::one(), other)
    }

    /// `k·self`.
    pub(crate) fn times(&self, k: &BigRational) -> Form {
        Form::constant(self.sort, BigRational::zero()).plus(k, self)
    }

    /// The form with every atom replaced by what `f` says it equals.
    pub(crate) fn substitute(&self, mut f: impl FnMut(Id) -> Option<Form>) -> Form {
        let mut out = Form::constant(self.sort, self.constant.clone());
        for (x, k) in &self.terms {
            let g = f(*x).unwrap_or_else(|| Form::atom(self.sort, *x));
            out = out.plus(k, &g);
        }
        out
    }

    /// `self == 0` solved for its largest atom. `None` for a constant.
    pub(crate) fn solve(&self) -> Option<(Id, Form)> {
        let (x, k) = self.terms.first()?;
        let rest = Form {
            sort: self.sort,
            constant: self.constant.clone(),
            terms: self.terms[1..].to_vec(),
        };
        Some((*x, rest.times(&-k.recip())))
    }

    /// Whether every atom is smaller than `x`: only then may `x` be replaced by
    /// this form, or replacing would not end.
    pub(crate) fn is_below(&self, x: Id) -> bool {
        self.terms.first().is_none_or(|t| t.0 < x)
    }

    /// The order the rules minimize by. Well-founded, and replacing an atom by a
    /// form [below](Self::is_below) it gives a smaller form: the atoms, the
    /// largest first, decide. The rest only makes it total.
    pub(crate) fn order(&self, other: &Form) -> Ordering {
        self.atoms()
            .cmp(other.atoms())
            .then_with(|| self.terms.cmp(&other.terms))
            .then_with(|| self.constant.cmp(&other.constant))
    }

    /// `(k, d)` with `self == constant + k·d`, the first coefficient of `d` being
    /// 1 and its constant 0. What is known about `d` is known about every
    /// multiple of it and every constant distance from it. `None` for a constant.
    pub(crate) fn direction(&self) -> Option<(BigRational, Form)> {
        let k = self.terms.first()?.1.clone();
        let inverse = k.recip();
        let direction = Form {
            sort: self.sort,
            constant: BigRational::zero(),
            terms: self.terms.iter().map(|(x, c)| (*x, c * &inverse)).collect(),
        };
        Some((k, direction))
    }

    /// Whether the value is an integer wherever the atoms are of sort `Int`.
    fn is_integral(&self) -> bool {
        self.sort == Sort::Int
            && self.constant.is_integer()
            && self.terms.iter().all(|t| t.1.is_integer())
    }
}

/// One end of an interval, and whether it is excluded.
type End = Option<(BigRational, bool)>;

/// The values something may have. `None`: no bound on that side.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub(crate) struct Interval {
    lo: End,
    hi: End,
}

/// The tighter of two ends, `sign` being how a tighter one compares.
fn tighter(a: &End, b: &End, sign: Ordering) -> End {
    match (a, b) {
        (None, x) | (x, None) => x.clone(),
        (Some(x), Some(y)) => Some(match x.0.cmp(&y.0) {
            Ordering::Equal => (x.0.clone(), x.1 || y.1),
            o if o == sign => x.clone(),
            _ => y.clone(),
        }),
    }
}

impl Interval {
    pub(crate) fn meet(&self, other: &Interval) -> Interval {
        Interval {
            lo: tighter(&self.lo, &other.lo, Ordering::Greater),
            hi: tighter(&self.hi, &other.hi, Ordering::Less),
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        matches!((&self.lo, &self.hi),
            (Some((l, ls)), Some((h, hs))) if l > h || (l == h && (*ls || *hs)))
    }

    pub(crate) fn is_unbounded(&self) -> bool {
        self.lo.is_none() && self.hi.is_none()
    }

    /// The values `c + k·x` may have for `x` in this interval, `k` not zero.
    fn affine(&self, k: &BigRational, c: &BigRational) -> Interval {
        let at = |e: &End| e.as_ref().map(|(v, strict)| (c + k * v, *strict));
        let (lo, hi) = (at(&self.lo), at(&self.hi));
        if k.is_positive() {
            Interval { lo, hi }
        } else {
            Interval { lo: hi, hi: lo }
        }
    }

    fn plus(&self, other: &Interval) -> Interval {
        let add = |a: &End, b: &End| {
            let ((a, s), (b, t)) = (a.as_ref()?, b.as_ref()?);
            Some((a + b, *s || *t))
        };
        Interval {
            lo: add(&self.lo, &other.lo),
            hi: add(&self.hi, &other.hi),
        }
    }

    /// The integers in the interval.
    fn integers(&self) -> Interval {
        let one = BigRational::one();
        Interval {
            lo: self.lo.as_ref().map(|(v, strict)| {
                let up = v.ceil();
                let n = if *strict && up == *v { up + &one } else { up };
                (n, false)
            }),
            hi: self.hi.as_ref().map(|(v, strict)| {
                let down = v.floor();
                let n = if *strict && down == *v {
                    down - &one
                } else {
                    down
                };
                (n, false)
            }),
        }
    }

    /// What a decided comparison `f < 0` says about the direction of `f`. `None`
    /// if `f` is a constant.
    pub(crate) fn of_comparison(f: &Form, holds: bool) -> Option<Interval> {
        let (k, d) = f.direction()?;
        let zero = BigRational::zero();
        let mut value = if holds {
            Interval {
                lo: None,
                hi: Some((zero, true)),
            }
        } else {
            Interval {
                lo: Some((zero, false)),
                hi: None,
            }
        };
        // `f` is the difference of two integers, whatever its coefficients.
        if f.sort == Sort::Int {
            value = value.integers();
        }
        // `d = (f − c) / k`.
        let inverse = k.recip();
        let shift = -&f.constant * &inverse;
        Some(value.affine(&inverse, &shift).rounded(&d))
    }

    /// The interval of `d` without the values `d` cannot have.
    fn rounded(self, d: &Form) -> Interval {
        if d.is_integral() {
            self.integers()
        } else {
            self
        }
    }

    /// The interval of `d` by those of its atoms.
    pub(crate) fn of_sum(d: &Form, mut atom: impl FnMut(Id) -> Option<Interval>) -> Interval {
        let zero = BigRational::zero();
        let mut sum = Interval {
            lo: Some((d.constant.clone(), false)),
            hi: Some((d.constant.clone(), false)),
        };
        for (x, k) in d.terms() {
            sum = match atom(*x) {
                Some(i) => sum.plus(&i.affine(k, &zero)),
                None => Interval::default(),
            };
            if sum.is_unbounded() {
                return sum;
            }
        }
        sum.rounded(d)
    }

    /// The interval of `f`, this being the interval of its direction.
    fn of_form(&self, f: &Form) -> Interval {
        match f.direction() {
            Some((k, _)) => self.affine(&k, &f.constant),
            None => {
                let end = Some((f.constant.clone(), false));
                Interval {
                    lo: end.clone(),
                    hi: end,
                }
            }
        }
    }

    /// Whether `f < 0`, if decided; this being the interval of the direction of
    /// `f` (anything, if `f` is a constant).
    pub(crate) fn decides_negative(&self, f: &Form) -> Option<bool> {
        let Interval { lo, hi } = self.of_form(f);
        match (lo, hi) {
            (_, Some((h, strict))) if h.is_negative() || (h.is_zero() && strict) => Some(true),
            (Some((l, _)), _) if !l.is_negative() => Some(false),
            _ => None,
        }
    }

    /// Whether `f != 0` is certain, under the premise of
    /// [`Self::decides_negative`].
    pub(crate) fn excludes_zero(&self, f: &Form) -> bool {
        let zero = Some((BigRational::zero(), false));
        let point = Interval {
            lo: zero.clone(),
            hi: zero,
        };
        self.of_form(f).meet(&point).is_empty()
    }
}

/// The forms and intervals of a program's graphs, by the numbers their rows hold.
/// Append-only and shared like the rest of
/// [`Symbols`](crate::verify::egraph::symbols::Symbols).
#[derive(Default)]
pub(crate) struct Linear {
    forms: RwLock<IndexSet<Form, FxBuildHasher>>,
    intervals: RwLock<IndexSet<Interval, FxBuildHasher>>,
}

const POISON: &str = "a thread panicked while interning";

fn intern<T: std::hash::Hash + Eq>(set: &RwLock<IndexSet<T, FxBuildHasher>>, value: T) -> u32 {
    if let Some(i) = set.read().expect(POISON).get_index_of(&value) {
        return i as u32;
    }
    set.write().expect(POISON).insert_full(value).0 as u32
}

impl Linear {
    pub(crate) fn add_form(&self, form: Form) -> u32 {
        intern(&self.forms, form)
    }

    pub(crate) fn form(&self, form: u32) -> Form {
        self.forms.read().expect(POISON)[form as usize].clone()
    }

    pub(crate) fn with_form<T>(&self, form: u32, f: impl FnOnce(&Form) -> T) -> T {
        f(&self.forms.read().expect(POISON)[form as usize])
    }

    /// The smaller of two forms by [`Form::order`].
    pub(crate) fn smaller(&self, a: u32, b: u32) -> u32 {
        if a == b {
            return a;
        }
        let forms = self.forms.read().expect(POISON);
        match forms[a as usize].order(&forms[b as usize]) {
            Ordering::Greater => b,
            _ => a,
        }
    }

    pub(crate) fn add_interval(&self, interval: Interval) -> u32 {
        intern(&self.intervals, interval)
    }

    pub(crate) fn interval(&self, interval: u32) -> Interval {
        self.intervals.read().expect(POISON)[interval as usize].clone()
    }

    pub(crate) fn meet(&self, a: u32, b: u32) -> u32 {
        if a == b {
            return a;
        }
        self.add_interval(self.interval(a).meet(&self.interval(b)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn q(n: i64, d: i64) -> BigRational {
        BigRational::new(n.into(), d.into())
    }

    /// `c + Σ k·x`.
    fn form(sort: Sort, c: BigRational, terms: &[(u32, BigRational)]) -> Form {
        terms.iter().fold(Form::constant(sort, c), |f, (x, k)| {
            f.plus(k, &Form::atom(sort, Id(*x)))
        })
    }

    #[test]
    fn solving_puts_the_largest_atom_in_terms_of_smaller_ones() {
        // 2·x9 − x4 + 6 == 0.
        let f = form(Sort::Real, q(6, 1), &[(4, q(-1, 1)), (9, q(2, 1))]);
        let (x, g) = f.solve().unwrap();
        assert_eq!(x, Id(9));
        assert_eq!(g, form(Sort::Real, q(-3, 1), &[(4, q(1, 2))]));
        assert!(g.is_below(x));
        assert!(f.substitute(|y| (y == x).then(|| g.clone())).is_constant());
    }

    #[test]
    fn substitution_makes_a_form_smaller() {
        let f = form(Sort::Int, q(0, 1), &[(9, q(1, 1)), (3, q(1, 1))]);
        let g = form(Sort::Int, q(0, 1), &[(8, q(1, 1)), (7, q(5, 1))]);
        let h = f.substitute(|x| (x == Id(9)).then(|| g.clone()));
        assert_eq!(h.order(&f), Ordering::Less);
    }

    /// Every operation against enumeration: for small coefficients and bounds,
    /// what a decided comparison says about a direction holds of exactly the
    /// values the comparison allows, over the integers and over the halves.
    #[test]
    fn a_comparison_bounds_its_direction_soundly() {
        for sort in [Sort::Int, Sort::Real] {
            for (k, c, holds) in itertools::iproduct!(-3i64..=3, -4i64..=4, [true, false]) {
                if k == 0 {
                    continue;
                }
                let f = form(sort, q(c, 1), &[(7, q(k, 1))]);
                let i = Interval::of_comparison(&f, holds).unwrap();
                let step = if sort == Sort::Int { 2 } else { 1 };
                for x2 in (-20i64..=20).filter(|x| x % step == 0) {
                    let x = q(x2, 2);
                    let at = Interval {
                        lo: Some((x.clone(), false)),
                        hi: Some((x.clone(), false)),
                    };
                    let negative = (q(c, 1) + q(k, 1) * &x).is_negative();
                    assert_eq!(
                        !i.meet(&at).is_empty(),
                        negative == holds,
                        "{sort:?}: {k}·{x} + {c} < 0 is {holds}, {i:?}"
                    );
                    assert_eq!(at.decides_negative(&f), Some(negative));
                    let zero = (q(c, 1) + q(k, 1) * &x).is_zero();
                    assert_eq!(at.excludes_zero(&f), !zero);
                }
            }
        }
    }

    #[test]
    fn an_interval_of_a_sum_needs_every_atom() {
        let d = form(Sort::Real, q(0, 1), &[(1, q(1, 1)), (2, q(-1, 1))]);
        let unit = Interval {
            lo: Some((q(0, 1), true)),
            hi: Some((q(1, 1), false)),
        };
        let both = Interval::of_sum(&d, |_| Some(unit.clone()));
        assert_eq!(both.lo, Some((q(-1, 1), true)));
        assert_eq!(both.hi, Some((q(1, 1), true)));
        let one = Interval::of_sum(&d, |x| (x == Id(1)).then(|| unit.clone()));
        assert!(one.is_unbounded());
    }
}
