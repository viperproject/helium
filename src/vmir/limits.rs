//! How many locations and amounts a quantified permission has: finitely many, or
//! perhaps not. One `wildcard` can be taken from all of its locations only if some
//! amount is below what each of them has
//! (`failing/qp/wildcard_is_one_amount.vpr`).
//!
//! It is read off the conditions in the body. `x in s` leaves finitely many `x`, and so
//! do `0 <= i` and `i < n` together, one for each [`End`] of `i`. For each step the walk
//! keeps which ends are still without a limit ([`Limits`]). A `? :` has the values of
//! both arms, each limited by the condition as well.

use crate::vmir::{
    BinOp, CollOp, InstKind, Literal, PermInst, PermVal, PureInst, QuantChunks, SeqOp, SetOp, Type,
    Val, none,
};
use std::collections::BTreeSet;

/// What is finite about a quantified permission, as far as its body says.
#[derive(Debug, Clone, Copy)]
pub struct Finite {
    /// Finitely many bindings have an amount above zero: `x in s ==> acc(x.f, rd(x))`.
    pub locations: bool,
    /// Finitely many different amounts above zero occur, which is so if there are finitely
    /// many locations, and also in `p < 1/2 ? 1/3 : q` for all `p`. In `acc(Q(p), p)` for
    /// every `p > 0` it is not so. A `wildcard` is one amount.
    pub amounts: bool,
}

/// An end of the values of a binder. An `Int` between two limits has finitely many values.
/// A binder of another type, as in `x in s`, gets a limit at both ends or at none.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum End {
    Lower,
    Upper,
}

/// Ends of binders, by their temps. A `Bool` has two values and needs no limit.
type Ends = BTreeSet<(usize, End)>;

/// What a step of the body says about the ends of the binders.
#[derive(Clone)]
struct Limits {
    /// The ends that need a limit for the step to have finitely many values.
    depend: Ends,
    /// The ends without a limit where the step is `false`, and where it is `true`; for an
    /// amount, where it is zero, and where it is above.
    open: [Ends; 2],
    /// The ends that get a limit if the value of the step has a lower one, and an upper one.
    passed_on: [Ends; 2],
}

impl Limits {
    /// The ends that get a limit if `by` is a lower limit of this value, and an upper one.
    /// Only a value that is one of finitely many is a limit: these have a smallest and a
    /// largest.
    fn limited_by(&self, by: &Limits) -> [Ends; 2] {
        if by.depend.is_empty() {
            self.passed_on.clone()
        } else {
            Default::default()
        }
    }

    /// `self ? then : els`.
    fn ite(&self, then: &Limits, els: &Limits) -> Limits {
        let arms = |t: &Ends, e: &Ends| &(&self.open[1] & t) | &(&self.open[0] & e);
        Limits {
            depend: arms(&then.depend, &els.depend),
            open: [0, 1].map(|i| arms(&then.open[i], &els.open[i])),
            passed_on: Default::default(),
        }
    }
}

impl QuantChunks {
    /// What is finite about this permission, where `known` says what a captured `Bool` is.
    pub fn finite(&self, known: &dyn Fn(usize) -> Option<bool>) -> Finite {
        let amount = Walk::new(self, known).amount_of_body(self);
        Finite {
            locations: amount.open[1].is_empty(),
            amounts: amount.depend.is_empty(),
        }
    }

    /// The captured temps that are a condition in the body.
    pub fn captured_conditions(&self) -> BTreeSet<usize> {
        let conditions = self.body.insts.iter().filter_map(|i| match &i.kind {
            InstKind::Pure(_, PureInst::Ternary(Val::Temp(c), ..))
            | InstKind::Perm(PermInst::Ite(Val::Temp(c), ..)) => Some(*c),
            _ => None,
        });
        conditions.filter(|c| *c < self.binder_base).collect()
    }
}

/// The walk over the steps of a body.
struct Walk<'a> {
    /// The ends of all binders.
    all: Ends,
    /// The first temp of the scope.
    base: usize,
    known: &'a dyn Fn(usize) -> Option<bool>,
    /// Per temp of the scope: the binders, then the steps.
    temps: Vec<Limits>,
    perms: Vec<Limits>,
}

impl<'a> Walk<'a> {
    fn new(q: &QuantChunks, known: &'a dyn Fn(usize) -> Option<bool>) -> Self {
        let binders = || (q.binder_base..).zip(&q.bound);
        let ends = |b| [End::Lower, End::Upper].map(|end| Ends::from([(b, end)]));
        let all_of = |b, ty: &Type| match ty {
            Type::Bool => Ends::new(),
            _ => ends(b).into_iter().flatten().collect(),
        };
        let all: Ends = binders().flat_map(|(b, ty)| all_of(b, ty)).collect();
        let temps = binders().map(|(b, ty)| Limits {
            depend: all_of(b, ty),
            open: [all.clone(), all.clone()],
            passed_on: ends(b),
        });
        Walk {
            temps: temps.collect(),
            all,
            base: q.binder_base,
            known,
            perms: Vec::new(),
        }
    }

    fn amount_of_body(mut self, q: &QuantChunks) -> Limits {
        for inst in &q.body.insts {
            match &inst.kind {
                InstKind::Pure(_, PureInst::Fresh) => {
                    panic!("a quantified permission has no `fresh` step")
                }
                InstKind::Pure(ty, pure) => {
                    let mut step = self.step(pure);
                    if *ty == Type::Bool {
                        step.depend.clear();
                    }
                    self.temps.push(step);
                }
                InstKind::Heap(_) => {
                    let mut step = self.constant(None);
                    inst.for_each_operand(&mut |v| step.depend.append(&mut self.value(v).depend));
                    self.temps.push(step);
                }
                InstKind::Perm(PermInst::Ite(c, t, e)) => {
                    let amount = self.value(c).ite(&self.amount(t), &self.amount(e));
                    self.perms.push(amount);
                }
                InstKind::Assume(_) | InstKind::Assert(_) | InstKind::Refute(_) => {}
            }
        }
        self.amount(&q.body.perm)
    }

    /// One value for all bindings, a `Bool` that is `truth` if that is known (an amount that
    /// is above zero if it is `true`).
    fn constant(&self, truth: Option<bool>) -> Limits {
        let open = |at| match truth {
            Some(truth) if truth != at => Ends::new(),
            _ => self.all.clone(),
        };
        Limits {
            depend: Ends::new(),
            open: [open(false), open(true)],
            passed_on: Default::default(),
        }
    }

    fn value(&self, v: &Val) -> Limits {
        match v {
            Val::Temp(k) if *k >= self.base => self.temps[*k - self.base].clone(),
            Val::Temp(k) => self.constant((self.known)(*k)),
            Val::Literal(Literal::Bool(b)) => self.constant(Some(*b)),
            v if *v == none() => self.constant(Some(false)),
            Val::Literal(_) => self.constant(None),
        }
    }

    fn amount(&self, p: &PermVal) -> Limits {
        match p {
            PermVal::Temp(i) => self.perms[*i].clone(),
            PermVal::Amount(v) => self.value(v),
            PermVal::Wildcard => self.constant(None),
        }
    }

    fn step(&self, pure: &PureInst) -> Limits {
        if let PureInst::Ternary(c, t, e) = pure {
            return self.value(c).ite(&self.value(t), &self.value(e));
        }
        let mut step = self.constant(None);
        pure.for_each_operand(&mut |v| step.depend.append(&mut self.value(v).depend));
        // The lower and upper ends that each side gets a limit for from the other one.
        let sides = |l: &Val, r: &Val| {
            let (l, r) = (self.value(l), self.value(r));
            (l.limited_by(&r), r.limited_by(&l))
        };
        match pure {
            PureInst::Coll {
                op: CollOp::Set(SetOp::Contains) | CollOp::Seq(SeqOp::Contains),
                args,
                ..
            } => {
                let (_, [lower, upper]) = sides(&args[0], &args[1]);
                step.open[1] = &self.all - &(&lower | &upper);
            }
            PureInst::Binary(BinOp::Eq, l, r) => {
                let ([l_lower, l_upper], [r_lower, r_upper]) = sides(l, r);
                step.open[1] = &(&self.all - &(&l_lower | &l_upper)) - &(&r_lower | &r_upper);
            }
            // `r <= l`, or `l < r`.
            PureInst::Binary(BinOp::LtI, l, r) => {
                let ([l_lower, l_upper], [r_lower, r_upper]) = sides(l, r);
                step.open = [&l_lower | &r_upper, &l_upper | &r_lower].map(|has| &self.all - &has);
            }
            PureInst::Binary(BinOp::AddI, l, r) => {
                let ([l_lower, l_upper], [r_lower, r_upper]) = sides(l, r);
                step.passed_on = [&l_lower | &r_lower, &l_upper | &r_upper];
            }
            PureInst::Binary(BinOp::SubI, l, r) => {
                let ([l_lower, l_upper], [r_lower, r_upper]) = sides(l, r);
                step.passed_on = [&l_lower | &r_upper, &l_upper | &r_lower];
            }
            _ => {}
        }
        step
    }
}
