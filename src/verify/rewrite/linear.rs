//! Linear arithmetic as egglog rules: Gaussian elimination on the equations the
//! arithmetic terms state, and intervals for the comparisons.
//!
//! **Equations.** `x = a + b` is the linear form `x − a − b`, which is zero
//! ([`Table::Zero`]). It is solved for its **largest** atom, which gives that atom
//! a definition by smaller ones ([`Table::Def`]), and definitions are substituted
//! into every form that mentions the atom. One fixed order (by class id) for all
//! of them is what makes this end, and end in the same normal form whatever order
//! the facts arrive in. Classes with one normal form are one class
//! ([`Table::ClassOf`]).
//!
//! **Comparisons.** `a < b` is `a − b < 0` ([`Table::Comparison`], in normal
//! form). A decided one bounds the *direction* of its form ([`Table::Range`]),
//! i.e. the form up to a factor and a constant, so `x < y` also decides
//! `2·x < 2·y + 1`. The range of a sum follows from those of its atoms. Never the
//! other way around: bounds flowing back into atoms may tighten forever on a
//! cycle, so a range of one atom comes from comparisons about it alone.
//!
//! **Unions.** A form is an interned symbol and does not follow the unions of its
//! atoms. [`Table::Atom`] lists them in a column of classes, which egglog keeps
//! canonical: where it no longer agrees with the form, the form is stale and is
//! normalized again. (egglog's containers would do this by themselves, but they
//! draw their ids from the counter of the classes, which are the host's to
//! number.)
//!
//! Every row states something that is true and stays true, also one whose form is
//! stale or not normal yet, so nothing has to be taken back. Incomplete, never
//! unsound: two inequalities are only ever combined through the atoms of a sum.

use std::sync::Arc;

use egglog_bridge::EGraph as Db;
use egglog_core_relations::ExternalFunctionId;
use num::{BigRational, One, Zero};

use crate::verify::egraph::symbols::{Symbols, ValueId};
use crate::verify::egraph::{
    Action, EGraph, FALSE, Id, Phase, Rows as _, TRUE, Table, action, op_code, op_of, primitive,
    words,
};
use crate::verify::linear::{Form, Interval, Sort};
use crate::vmir::{BinOp, Literal};

/// Every rule of this module, for `rewrite.drop_rules`.
pub(super) const RULES: [&str; 20] = [
    "linear-sum",
    "linear-scale-l",
    "linear-scale-r",
    "linear-literal",
    "linear-reduce-equation",
    "linear-stale-equation",
    "linear-reduce-definition",
    "linear-stale-definition",
    "linear-misoriented-definition",
    "linear-second-definition",
    "linear-same-atom",
    "linear-constant",
    "linear-compare",
    "linear-compare-eq",
    "linear-reduce-comparison",
    "linear-stale-comparison",
    "linear-assume",
    "linear-range-of-sum",
    "linear-decide",
    "linear-decide-constant",
];

pub(crate) struct Prims {
    /// `(op, a, b, x) -> form`: `x − (a op b)`, for `+` and `-`.
    sum: ExternalFunctionId,
    /// `(op, a, b, value, x) -> form`: `x − (a op b)`, the value being that of the
    /// left or the right operand.
    scale_l: ExternalFunctionId,
    scale_r: ExternalFunctionId,
    /// `(value) -> form`, of a numeric literal.
    literal: ExternalFunctionId,
    /// `(form, i, x)`: the `i`-th atom of the form is not `x` any more.
    is_stale: ExternalFunctionId,
    /// `(form, x)`: the form has an atom not smaller than `x`.
    is_misoriented: ExternalFunctionId,
    /// `(form, x) -> form`: `x − form`.
    atom_minus: ExternalFunctionId,
    /// `(form, form) -> form`, unless they are the same.
    difference: ExternalFunctionId,
    /// `(form) -> class`: the atom it is.
    as_atom: ExternalFunctionId,
    is_constant: ExternalFunctionId,
    /// `(form, true or false) -> interval` of the direction.
    bound: ExternalFunctionId,
    /// `(op, form, interval) -> true or false`.
    decide: ExternalFunctionId,
    decide_constant: ExternalFunctionId,
    is_lt: ExternalFunctionId,
    /// `(form) -> 0` for `Int` and `1` for `Real`.
    sort: ExternalFunctionId,

    /// `(key, form)`: the form is zero.
    equate: ExternalFunctionId,
    /// `(x, form)`: normalize the definition of `x`.
    redefine: ExternalFunctionId,
    /// `(x, form)`: `x` is the literal.
    become_constant: ExternalFunctionId,
    /// `(op, a, b, sort)`: start the comparison.
    compare: ExternalFunctionId,
    /// `(op, a, b, form)`: normalize the comparison.
    recompare: ExternalFunctionId,
    /// `(direction)`.
    range_of_sum: ExternalFunctionId,
}

/// The sort a linear operator works on.
fn sort_of(op: BinOp) -> Option<Sort> {
    use BinOp::*;
    match op {
        AddI | SubI | MulI | LtI => Some(Sort::Int),
        AddR | SubR | MulR | DivR | LtR => Some(Sort::Real),
        _ => None,
    }
}

/// `x − a − b` or `x − a + b`.
fn sum(op: BinOp, a: Id, b: Id, x: Id) -> Option<Form> {
    let sort = sort_of(op)?;
    let sign = match op {
        BinOp::AddI | BinOp::AddR => -BigRational::one(),
        BinOp::SubI | BinOp::SubR => BigRational::one(),
        _ => return None,
    };
    let [x, a, b] = [x, a, b].map(|c| Form::atom(sort, c));
    Some(x.minus(&a).plus(&sign, &b))
}

/// `x − k·other`, for a product with the literal `k` on one side or a quotient by
/// it. Nothing is known about a quotient by zero.
fn scale(op: BinOp, other: Id, k: &Literal, k_right: bool, x: Id) -> Option<Form> {
    let sort = sort_of(op)?;
    let k = Form::of_literal(k)?.constant;
    let k = match op {
        BinOp::MulI | BinOp::MulR => k,
        BinOp::DivR if k_right && !k.is_zero() => k.recip(),
        _ => return None,
    };
    Some(Form::atom(sort, x).plus(&-k, &Form::atom(sort, other)))
}

/// The normal form of `f` by the definitions in the graph. Ends because each
/// substitution puts smaller atoms in the place of one ([`Form::is_below`]).
fn normalize(act: &mut Action<'_, '_>, mut f: Form) -> Form {
    let symbols = Arc::clone(act.host.symbols());
    let linear = &symbols.linear;
    loop {
        let b = act.builder();
        let mut changed = false;
        let next = f.substitute(|x| {
            let root = b.host.find(x);
            changed |= root != x;
            let def = b
                .rows
                .get(Table::Def, &[root])
                .map(|g| linear.form(g.0))
                .map(|g| g.substitute(|y| Some(Form::atom(g.sort, b.host.find(y)))))
                .filter(|g| g.is_below(root));
            changed |= def.is_some();
            Some(def.unwrap_or_else(|| Form::atom(f.sort, root)))
        });
        if !changed {
            return f;
        }
        f = next;
    }
}

/// Intern `f` and list its atoms.
fn publish(act: &mut Action<'_, '_>, f: Form) -> Id {
    let atoms: Vec<Id> = f.atoms().collect();
    let f = Id(act.host.symbols().linear.add_form(f));
    for (i, x) in atoms.into_iter().enumerate() {
        act.insert(Table::Atom, &[f, Id(i as u32), x]);
    }
    f
}

/// State `x == f`, `f` being normal.
fn define(act: &mut Action<'_, '_>, x: Id, f: Form) {
    debug_assert!(f.is_below(x));
    let f = publish(act, f);
    act.insert(Table::Def, &[x, f]);
    act.insert(Table::ClassOf, &[f, x]);
}

/// State that comparison `(op, a, b)` is about the normal form `f`.
fn set_comparison(act: &mut Action<'_, '_>, op: Id, a: Id, b: Id, f: Form) {
    let direction = f.direction();
    let f = publish(act, f);
    if let Some((_, d)) = direction {
        let symbols = Arc::clone(act.host.symbols());
        let summands: Vec<u32> = d
            .atoms()
            .map(|x| symbols.linear.add_form(Form::atom(d.sort, x)))
            .collect();
        let d = Id(symbols.linear.add_form(d));
        act.insert(Table::Direction, &[f, d]);
        if summands.len() > 1 {
            for (i, x) in summands.into_iter().enumerate() {
                act.insert(Table::Summand, &[d, Id(i as u32), Id(x)]);
            }
        }
    }
    act.insert(Table::Comparison, &[op, a, b, f]);
}

impl Prims {
    pub(crate) fn register(db: &mut Db, symbols: &Arc<Symbols>) -> Self {
        let holds = |b: bool| b.then_some(0);
        let verdict = |b: bool| if b { TRUE.0 } else { FALSE.0 };
        macro_rules! prim {
            (|$s:ident, [$($a:ident),*]| $body:expr) => {{
                let symbols = Arc::clone(symbols);
                primitive(db, move |args| {
                    let [$($a),*] = words(args);
                    let $s = &*symbols;
                    let _ = $s;
                    $body
                })
            }};
        }
        let decide = move |op: u32, f: &Form, i: &Interval| match op_of(op) {
            BinOp::LtI | BinOp::LtR => i.decides_negative(f).map(verdict),
            BinOp::Eq => i.excludes_zero(f).then_some(FALSE.0),
            op => unreachable!("{op:?} is no comparison"),
        };
        Self {
            sum: prim!(|s, [op, a, b, x]| sum(op_of(op), Id(a), Id(b), Id(x))
                .map(|f| s.linear.add_form(f))),
            scale_l: prim!(|s, [op, _a, b, v, x]| scale(
                op_of(op),
                Id(b),
                &s.known(ValueId(v))?,
                false,
                Id(x)
            )
            .map(|f| s.linear.add_form(f))),
            scale_r: prim!(|s, [op, a, _b, v, x]| scale(
                op_of(op),
                Id(a),
                &s.known(ValueId(v))?,
                true,
                Id(x)
            )
            .map(|f| s.linear.add_form(f))),
            literal: prim!(
                |s, [v]| Form::of_literal(&s.known(ValueId(v))?).map(|f| s.linear.add_form(f))
            ),
            is_stale: prim!(|s, [f, i, x]| holds(
                s.linear.with_form(f, |f| f.terms()[i as usize].0 != Id(x))
            )),
            is_misoriented: prim!(|s, [f, x]| holds(s.linear.with_form(f, |f| !f.is_below(Id(x))))),
            atom_minus: prim!(|s, [f, x]| {
                let f = s.linear.form(f);
                Some(s.linear.add_form(Form::atom(f.sort, Id(x)).minus(&f)))
            }),
            difference: prim!(|s, [f, g]| (f != g)
                .then(|| s.linear.add_form(s.linear.form(f).minus(&s.linear.form(g))))),
            as_atom: prim!(|s, [f]| s.linear.with_form(f, |f| f.as_atom()).map(|x| x.0)),
            is_constant: prim!(|s, [f]| holds(s.linear.with_form(f, |f| f.is_constant()))),
            bound: prim!(|s, [f, t]| {
                let i = Interval::of_comparison(&s.linear.form(f), Id(t) == TRUE)?;
                Some(s.linear.add_interval(i))
            }),
            decide: prim!(|s, [op, f, i]| decide(op, &s.linear.form(f), &s.linear.interval(i))),
            decide_constant: prim!(|s, [op, f]| {
                let f = s.linear.form(f);
                f.is_constant()
                    .then(|| decide(op, &f, &Interval::default()))?
            }),
            is_lt: prim!(|_s, [op]| holds(matches!(op_of(op), BinOp::LtI | BinOp::LtR))),
            sort: prim!(|s, [f]| Some(s.linear.with_form(f, |f| f.sort as u32))),

            equate: action(db, |act, args| {
                let &[key, f] = args else { unreachable!() };
                let old = act.host.symbols().linear.form(f.0);
                let new = normalize(act, old.clone());
                if key != f && new == old {
                    return;
                }
                if let Some((x, g)) = new.solve() {
                    define(act, x, g);
                } else if !new.constant.is_zero() {
                    act.host.union(TRUE, FALSE);
                } else if act.builder().rows.get(Table::Zero, &[key]).is_none() {
                    // It says nothing new: not worth a row.
                    return;
                }
                let new = publish(act, new);
                act.insert(Table::Zero, &[key, new]);
            }),
            redefine: action(db, |act, args| {
                let &[x, f] = args else { unreachable!() };
                let old = act.host.symbols().linear.form(f.0);
                let new = normalize(act, old.clone());
                // A misoriented one is an equation like any other.
                if new != old && new.is_below(x) {
                    define(act, x, new);
                }
            }),
            become_constant: action(db, |act, args| {
                let &[x, f] = args else { unreachable!() };
                let f = act.host.symbols().linear.form(f.0);
                let lit = match f.sort {
                    Sort::Real => Literal::Real(f.constant),
                    Sort::Int if f.constant.is_integer() => Literal::Int(f.constant.to_integer()),
                    // An integer that is a fraction.
                    Sort::Int => {
                        act.host.union(TRUE, FALSE);
                        return;
                    }
                };
                let lit = act.host.symbols().lit(&lit);
                let b = act.builder();
                let lit = b.host.lit_of(&b.rows, lit, x);
                b.host.union(x, lit);
            }),
            compare: action(db, |act, args| {
                let &[op, a, b, sort] = args else {
                    unreachable!()
                };
                let sort = if sort.0 == Sort::Int as u32 {
                    Sort::Int
                } else {
                    Sort::Real
                };
                let f = Form::atom(sort, a).minus(&Form::atom(sort, b));
                let f = normalize(act, f);
                set_comparison(act, op, a, b, f);
            }),
            recompare: action(db, |act, args| {
                let &[op, a, b, f] = args else { unreachable!() };
                let old = act.host.symbols().linear.form(f.0);
                let new = normalize(act, old.clone());
                if new != old {
                    set_comparison(act, op, a, b, new);
                }
            }),
            range_of_sum: action(db, |act, args| {
                let &[d] = args else { unreachable!() };
                let symbols = Arc::clone(act.host.symbols());
                let linear = &symbols.linear;
                let form = linear.form(d.0);
                let rows = act.builder().rows;
                let range = Interval::of_sum(&form, |x| {
                    let atom = linear.add_form(Form::atom(form.sort, x));
                    let range = rows.get(Table::Range, &[Id(atom)])?;
                    Some(linear.interval(range.0))
                });
                if !range.is_unbounded() {
                    let range = linear.add_interval(range);
                    act.insert(Table::Range, &[d, Id(range)]);
                }
            }),
        }
    }
}

/// The rules of this module.
pub(crate) fn install(g: &mut EGraph) {
    let prims = g.prims();
    let p = &prims.linear;

    // ---- What arithmetic terms state -----------------------------------------

    g.rule(Phase::Linear, "linear-sum", |r| {
        let [a, b, x] = r.classes();
        let [op, f] = r.symbols();
        r.row(Table::Bin, &[op.clone(), a.clone(), b.clone(), x.clone()]);
        r.prim(p.sum, &[op, a, b, x, f.clone()]);
        r.run(p.equate, &[f.clone(), f]);
    });
    for (name, left) in [("linear-scale-l", true), ("linear-scale-r", false)] {
        g.rule(Phase::Linear, name, |r| {
            let [a, b, x] = r.classes();
            let [op, v, f] = r.symbols();
            r.row(Table::Bin, &[op.clone(), a.clone(), b.clone(), x.clone()]);
            r.row(
                Table::Value,
                &[if left { &a } else { &b }.clone(), v.clone()],
            );
            let prim = if left { p.scale_l } else { p.scale_r };
            r.prim(prim, &[op, a, b, v, x, f.clone()]);
            r.run(p.equate, &[f.clone(), f]);
        });
    }
    g.rule(Phase::Linear, "linear-literal", |r| {
        let x = r.class();
        let [v, f] = r.symbols();
        r.row(Table::Value, &[x.clone(), v.clone()]);
        r.prim(p.literal, &[v, f.clone()]);
        r.insert(Table::Def, &[x, f]);
    });

    // ---- Elimination -----------------------------------------------------------

    // An equation between an atom that has a definition, or was merged into
    // another class, and others. The one that defined the atom becomes `0 == 0`;
    // any other is left with a smaller atom to define.
    for (name, stale) in [
        ("linear-reduce-equation", false),
        ("linear-stale-equation", true),
    ] {
        g.rule(Phase::Linear, name, |r| {
            let x = r.class();
            let [key, f, i, d] = r.symbols();
            r.row(Table::Zero, &[key.clone(), f.clone()]);
            r.row(Table::Atom, &[f.clone(), i.clone(), x.clone()]);
            if stale {
                r.check(p.is_stale, &[f.clone(), i, x]);
            } else {
                r.row(Table::Def, &[x, d]);
            }
            r.run(p.equate, &[key, f]);
        });
    }
    for (name, stale) in [
        ("linear-reduce-definition", false),
        ("linear-stale-definition", true),
    ] {
        g.rule(Phase::Linear, name, |r| {
            let [x, y] = r.classes();
            let [f, i, d] = r.symbols();
            r.row(Table::Def, &[y.clone(), f.clone()]);
            r.row(Table::Atom, &[f.clone(), i.clone(), x.clone()]);
            if stale {
                r.check(p.is_stale, &[f.clone(), i, x]);
            } else {
                r.row(Table::Def, &[x, d]);
            }
            r.run(p.redefine, &[y, f]);
        });
    }
    // A union moves a definition to a smaller class, which its atoms need not be
    // below. Such a definition is not used; what it says is an equation.
    g.rule(Phase::Linear, "linear-misoriented-definition", |r| {
        let x = r.class();
        let [f, g] = r.symbols();
        r.row(Table::Def, &[x.clone(), f.clone()]);
        r.check(p.is_misoriented, &[f.clone(), x.clone()]);
        r.prim(p.atom_minus, &[f, x, g.clone()]);
        r.run(p.equate, &[g.clone(), g]);
    });
    // Of two definitions of one class only the smaller is kept. `ClassOf` still
    // has the other.
    g.rule(Phase::Linear, "linear-second-definition", |r| {
        let x = r.class();
        let [f, g, h] = r.symbols();
        r.row(Table::ClassOf, &[f.clone(), x.clone()]);
        r.row(Table::Def, &[x, g.clone()]);
        r.prim(p.difference, &[f, g, h.clone()]);
        r.run(p.equate, &[h.clone(), h]);
    });
    g.rule(Phase::Linear, "linear-same-atom", |r| {
        let [x, y] = r.classes();
        let f = r.symbol();
        r.row(Table::Def, &[x.clone(), f.clone()]);
        r.prim(p.as_atom, &[f, y.clone()]);
        r.union(&x, &y);
    });
    g.rule(Phase::Linear, "linear-constant", |r| {
        let x = r.class();
        let f = r.symbol();
        r.row(Table::Def, &[x.clone(), f.clone()]);
        r.check(p.is_constant, std::slice::from_ref(&f));
        r.run(p.become_constant, &[x, f]);
    });

    // ---- Comparisons -------------------------------------------------------------

    // A rule that looks a row up by something computed from another row has that
    // in a table (`Direction`, `Summand`) and not in a primitive: egglog joins the
    // tables first and calls primitives on the result, so the join would be a
    // cross product.

    for (op, sort) in [(BinOp::LtI, Sort::Int), (BinOp::LtR, Sort::Real)] {
        g.rule(Phase::Linear, "linear-compare", |r| {
            let [a, b, x] = r.classes();
            let (op, sort) = (r.sym(op_code(op)), r.sym(sort as u32));
            r.row(Table::Bin, &[op.clone(), a.clone(), b.clone(), x]);
            r.run(p.compare, &[op, a, b, sort]);
        });
    }
    // An equality does not name its sort. It takes the one of an operand's
    // definition; without one there is nothing to say about it here.
    for flip in [false, true] {
        g.rule(Phase::Linear, "linear-compare-eq", |r| {
            let [a, b, x] = r.classes();
            let [f, sort] = r.symbols();
            let op = r.sym(op_code(BinOp::Eq));
            r.row(Table::Bin, &[op.clone(), a.clone(), b.clone(), x]);
            r.row(Table::Def, &[if flip { &b } else { &a }.clone(), f.clone()]);
            r.prim(p.sort, &[f, sort.clone()]);
            r.run(p.compare, &[op, a, b, sort]);
        });
    }
    for (name, stale) in [
        ("linear-reduce-comparison", false),
        ("linear-stale-comparison", true),
    ] {
        g.rule(Phase::Linear, name, |r| {
            let [a, b, x] = r.classes();
            let [op, f, i, d] = r.symbols();
            r.row(
                Table::Comparison,
                &[op.clone(), a.clone(), b.clone(), f.clone()],
            );
            r.row(Table::Atom, &[f.clone(), i.clone(), x.clone()]);
            if stale {
                r.check(p.is_stale, &[f.clone(), i, x]);
            } else {
                r.row(Table::Def, &[x, d]);
            }
            r.run(p.recompare, &[op, a, b, f]);
        });
    }
    for holds in [TRUE, FALSE] {
        g.rule(Phase::Linear, "linear-assume", |r| {
            let [a, b] = r.classes();
            let [op, f, d, i] = r.symbols();
            let t = r.the(holds);
            r.row(Table::Bin, &[op.clone(), a.clone(), b.clone(), t.clone()]);
            r.row(Table::Comparison, &[op.clone(), a, b, f.clone()]);
            r.check(p.is_lt, &[op]);
            r.row(Table::Direction, &[f.clone(), d.clone()]);
            r.prim(p.bound, &[f, t, i.clone()]);
            r.insert(Table::Range, &[d, i]);
        });
    }
    g.rule(Phase::Linear, "linear-range-of-sum", |r| {
        let [d, i, atom, range] = r.symbols();
        r.row(Table::Summand, &[d.clone(), i, atom.clone()]);
        r.row(Table::Range, &[atom, range]);
        r.run(p.range_of_sum, &[d]);
    });
    g.rule(Phase::Linear, "linear-decide", |r| {
        let [a, b, x, y] = r.classes();
        let [op, f, d, i] = r.symbols();
        r.row(Table::Bin, &[op.clone(), a.clone(), b.clone(), x.clone()]);
        r.row(Table::Comparison, &[op.clone(), a, b, f.clone()]);
        r.row(Table::Direction, &[f.clone(), d.clone()]);
        r.row(Table::Range, &[d, i.clone()]);
        r.prim(p.decide, &[op, f, i, y.clone()]);
        r.union(&x, &y);
    });
    g.rule(Phase::Linear, "linear-decide-constant", |r| {
        let [a, b, x, y] = r.classes();
        let [op, f] = r.symbols();
        r.row(Table::Bin, &[op.clone(), a.clone(), b.clone(), x.clone()]);
        r.row(Table::Comparison, &[op.clone(), a, b, f.clone()]);
        r.prim(p.decide_constant, &[op, f, y.clone()]);
        r.union(&x, &y);
    });
}
