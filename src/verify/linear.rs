//! Linear arithmetic by **normal form and bounds**: a goal `a < b`, `¬(a < b)` or
//! `a == b` over Int/Real is decided by writing `a − b` as `c₀ + Σ cᵢ·xᵢ` and
//! evaluating it over the bounds the graph already holds on each atom `xᵢ`.
//!
//! The e-graph has no order reasoning on numbers: `0 < x` never yields
//! `x/66 < x`, however long it saturates, so such goals used to reach Z3 after a
//! full saturate-and-probe. Prusti's lifetime tokens mint exactly these
//! (`x ≥ x/k`, `0 < x − x/k − x/k`, ...): one atom with literal scalings.
//!
//! Path-independent and pc-free: an atom's bounds are `<` nodes already in the
//! `true`/`false` class, and every node of a class denotes the same value, so a
//! verdict here holds on every path. Incomplete, never unsound: an atom without
//! bounds is unbounded, relations between atoms are not used.

use crate::dhash::HashMap;
use crate::verify::{analysis::ConstFold, lang::Symbolic};
use crate::vmir::{BinOp, Literal};
use egg::{EGraph, Id};
use num::{BigRational, Signed, Zero};
use std::collections::BTreeMap;

type Graph = EGraph<Symbolic, ConstFold>;

/// `c₀ + Σ cᵢ·xᵢ`, atoms by canonical id.
#[derive(Clone, Default)]
struct Form {
    c: BigRational,
    terms: BTreeMap<Id, BigRational>,
}

impl Form {
    fn add(mut self, k: &BigRational, o: &Form) -> Form {
        self.c += k * &o.c;
        for (x, v) in &o.terms {
            let e = self.terms.entry(*x).or_default();
            *e += k * v;
        }
        self.terms.retain(|_, v| !v.is_zero());
        self
    }
}

/// One side of an interval: the value, and whether it is excluded.
type End = Option<(BigRational, bool)>;

/// Whether `goal` holds by linear arithmetic over the bounds in `g`.
pub(crate) fn proves(g: &Graph, goal: Id) -> bool {
    let one = BigRational::from_integer(1.into());
    g[g.find(goal)].nodes.iter().any(|n| match n {
        Symbolic::Binary(BinOp::LtI | BinOp::LtR, [a, b]) => {
            // a − b < 0: its upper end is below 0, or at 0 and excluded.
            matches!(range(g, *a, *b).1, Some((h, s)) if h.is_negative() || (h.is_zero() && s))
        }
        Symbolic::Ite([c, t, e]) if is_bool(g, *t, false) && is_bool(g, *e, true) => {
            g[g.find(*c)].nodes.iter().any(|n| {
                // ¬(a < b): a − b ≥ 0.
                matches!(n, Symbolic::Binary(BinOp::LtI | BinOp::LtR, [a, b])
                    if matches!(range(g, *a, *b).0, Some((l, _)) if !l.is_negative()))
            })
        }
        Symbolic::Binary(BinOp::Eq, [a, b]) => {
            let mut memo = HashMap::default();
            let d = form(g, *a, &mut memo).add(&-one.clone(), &form(g, *b, &mut memo));
            d.c.is_zero() && d.terms.is_empty()
        }
        _ => false,
    })
}

fn is_bool(g: &Graph, id: Id, b: bool) -> bool {
    matches!(g[g.find(id)].data.known(), Some(Literal::Bool(v)) if *v == b)
}

fn known(g: &Graph, id: Id) -> Option<BigRational> {
    match g[g.find(id)].data.known()? {
        Literal::Int(i) => Some(BigRational::from_integer(i.clone())),
        Literal::Real(r) => Some(r.clone()),
        _ => None,
    }
}

/// The lower and upper end of `a − b`.
fn range(g: &Graph, a: Id, b: Id) -> (End, End) {
    let mut memo = HashMap::default();
    let minus = -BigRational::from_integer(1.into());
    let d = form(g, a, &mut memo).add(&minus, &form(g, b, &mut memo));
    let (mut lo, mut hi): (End, End) = (Some((d.c.clone(), false)), Some((d.c, false)));
    for (x, k) in &d.terms {
        let (xl, xh) = bounds(g, *x);
        let (l, h) = if k.is_positive() { (xl, xh) } else { (xh, xl) };
        let acc = |s: End, e: End| {
            let ((sv, ss), (ev, es)) = (s?, e?);
            Some((sv + k * ev, ss || es))
        };
        lo = acc(lo, l);
        hi = acc(hi, h);
    }
    (lo, hi)
}

/// The linear form of `id`. Every node of a class is a valid witness; the one
/// with the fewest atoms wins, and one mentioning `id` itself (`1 * id`) is no
/// witness at all. The memo entry is the atom while `id` is in progress, so a
/// cycle back to `id` stops there.
fn form(g: &Graph, id: Id, memo: &mut HashMap<Id, Form>) -> Form {
    let id = g.find(id);
    if let Some(f) = memo.get(&id) {
        return f.clone();
    }
    let atom = Form {
        c: Zero::zero(),
        terms: BTreeMap::from([(id, BigRational::from_integer(1.into()))]),
    };
    if let Some(c) = known(g, id) {
        return Form {
            c,
            ..Form::default()
        };
    }
    memo.insert(id, atom.clone());
    let one = BigRational::from_integer(1.into());
    let f = g[id]
        .nodes
        .iter()
        .filter_map(|n| {
            let Symbolic::Binary(op, [a, b]) = n else {
                return None;
            };
            Some(match op {
                BinOp::AddI | BinOp::AddR => form(g, *a, memo).add(&one, &form(g, *b, memo)),
                BinOp::SubI | BinOp::SubR => {
                    form(g, *a, memo).add(&-one.clone(), &form(g, *b, memo))
                }
                BinOp::MulI | BinOp::MulR => match (known(g, *a), known(g, *b)) {
                    (Some(k), _) => Form::default().add(&k, &form(g, *b, memo)),
                    (_, Some(k)) => Form::default().add(&k, &form(g, *a, memo)),
                    _ => return None,
                },
                BinOp::DivR => {
                    let k = known(g, *b).filter(|k| !k.is_zero())?;
                    Form::default().add(&k.recip(), &form(g, *a, memo))
                }
                _ => return None,
            })
        })
        .filter(|f| !f.terms.contains_key(&id))
        .min_by_key(|f| f.terms.len())
        .unwrap_or(atom);
    memo.insert(id, f.clone());
    f
}

/// The bounds on atom `x` stated by `<` nodes against a literal: `x < c` in the
/// `true` class is an excluded upper end, in the `false` class (`c ≤ x`) an
/// included lower end; `c < x` the mirror image. The tightest of each wins.
fn bounds(g: &Graph, x: Id) -> (End, End) {
    let (mut lo, mut hi): (End, End) = (None, None);
    for p in g[x].parents() {
        let Symbolic::Binary(BinOp::LtI | BinOp::LtR, [a, b]) = g.id_to_node(p) else {
            continue;
        };
        let Some(Literal::Bool(holds)) = g[g.find(p)].data.known() else {
            continue;
        };
        let (upper, c) = match (g.find(*a) == x, g.find(*b) == x) {
            (true, false) => (*holds, known(g, *b)),
            (false, true) => (!*holds, known(g, *a)),
            _ => continue,
        };
        let Some(c) = c else { continue };
        // `true` makes the end excluded (strict `<`), `false` included (`≤`).
        let end = Some((c, *holds));
        let (slot, tighter): (&mut End, fn(&BigRational, &BigRational) -> bool) = if upper {
            (&mut hi, |n, o| n < o)
        } else {
            (&mut lo, |n, o| n > o)
        };
        let better = match (&end, &*slot) {
            (Some((n, ns)), Some((o, os))) => tighter(n, o) || (n == o && *ns && !os),
            _ => true,
        };
        if better {
            *slot = end;
        }
    }
    (lo, hi)
}
