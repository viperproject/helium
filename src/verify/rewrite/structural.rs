//! The structural rules: what a term equals because of its shape and of what is
//! known about its parts.
//!
//! Four groups, by [`Phase`]. Building a term already simplifies it
//! ([`Host`](crate::verify::egraph::Host)'s constructors), so these rules only
//! add what becomes derivable *later*, when a union or a new class value changes
//! what is known about a term's parts.
//!
//! A rule that merges classes existing already is a plain egglog rule. One that
//! needs a new term ends in an *action*, a callback building it.

use std::sync::Arc;

use egglog_bridge::EGraph as Db;
use egglog_core_relations::ExternalFunctionId;

use super::{applied, as_deep_as};
use crate::verify::egraph::generation::GenerationId;
use crate::verify::egraph::symbols::{HeadId, LitId, Role, Symbols, TysId, ValueId};
use crate::verify::egraph::{
    EGraph, FALSE, Id, Phase, Rows as _, Rule, TRUE, Table, Term, action, bin_identity,
    ite_identity, op_code, op_of, primitive, words,
};
use crate::vmir::BinOp;

/// Every rule `rewrite.drop_rules` can name.
const RULES: [&str; 36] = [
    "fold-binary",
    "fold-cast",
    "binary-identity",
    "ite-identity",
    "ite-value",
    "ite-arm-excluded-then",
    "ite-arm-excluded-else",
    "is",
    "variant-narrow-true",
    "variant-narrow-false",
    "accessor",
    "proj-ite-demand",
    "proj-ite-demand-arms",
    "proj-ite",
    "proj",
    "eq-false-is-not-l",
    "eq-false-is-not-r",
    "eq-true-union",
    "eq-mirror",
    "add-sub-cancel-r",
    "add-sub-cancel-l",
    "sub-add-cancel-r",
    "sub-add-cancel-l",
    "lt-asymmetry",
    "below-lt",
    "below-le",
    "below-then-lt",
    "below-then-le",
    "below-proves-lt",
    "below-refutes-gt",
    "le-antisymmetry",
    "eq-false-then",
    "eq-false-else",
    "contra-congruence",
    "distinguishing-observation",
    "address-injectivity",
];

/// The names `rewrite.drop_rules` may use.
pub(crate) fn static_rule_names() -> Vec<String> {
    let mut names: Vec<String> = RULES.iter().map(|r| r.to_string()).collect();
    names.sort();
    names
}

pub(crate) struct Prims {
    /// `(op, value, value) -> literal`.
    fold_binary: ExternalFunctionId,
    /// `(value) -> literal`.
    fold_cast: ExternalFunctionId,
    /// `(op, l, r) -> class`.
    bin_identity: ExternalFunctionId,
    /// `(c, t, e) -> class`.
    ite_identity: ExternalFunctionId,
    /// `(value, value) -> value`.
    join: ExternalFunctionId,
    /// Whether two values exclude each other.
    differ: ExternalFunctionId,
    /// `(head, value) -> true or false`, for a tester.
    test: ExternalFunctionId,
    /// `(head, types, true or false) -> value`, for a tester.
    narrowing: ExternalFunctionId,
    is_ctor: ExternalFunctionId,
    is_projection: ExternalFunctionId,
    is_func: ExternalFunctionId,
    is_lt: ExternalFunctionId,
    /// Whether two operators are the `+` and the `-` of one sort.
    add_sub: ExternalFunctionId,
    sub_add: ExternalFunctionId,

    /// `(x, literal)`: `x` equals the literal.
    become_literal: ExternalFunctionId,
    /// `(x, value)`.
    refine: ExternalFunctionId,
    /// `(head, types, arg.., x)`: state the fields of the construction `x`.
    accessors: ExternalFunctionId,
    /// `(projection, types, x, c, a, b)`: the field of `x` is `c ? a : b`.
    field_of_ite: ExternalFunctionId,
    /// `(b, x)`: `x` is `!b`.
    is_not: ExternalFunctionId,
    /// `(a, b)`: they differ.
    disequal: ExternalFunctionId,
    /// `(a.., b..)`: some `f(a..)` and `f(b..)` differ.
    args_differ: ExternalFunctionId,
    /// `(head, l, r, x, a.., b..)`: `x`, which is `l == r`, is also `a == b`.
    inject: ExternalFunctionId,
}

impl Prims {
    pub(crate) fn register(db: &mut Db, symbols: &Arc<Symbols>) -> Self {
        let holds = |b: bool| b.then_some(0);
        macro_rules! prim {
            (|$s:ident, [$($a:ident),*]| $body:expr) => {{
                let $s = Arc::clone(symbols);
                primitive(db, move |args| {
                    let [$($a),*] = words(args);
                    let _ = &$s;
                    $body
                })
            }};
        }
        Self {
            fold_binary: prim!(|s, [op, l, r]| s
                .fold_binary(op_of(op), ValueId(l), ValueId(r))
                .map(|l| l.0)),
            fold_cast: prim!(|s, [x]| s.fold_cast(ValueId(x)).map(|l| l.0)),
            bin_identity: prim!(|_s, [op, l, r]| bin_identity(op_of(op), Id(l), Id(r)).map(|x| x.0)),
            ite_identity: prim!(|_s, [c, t, e]| ite_identity(Id(c), Id(t), Id(e)).map(|x| x.0)),
            join: prim!(|s, [a, b]| s.join(ValueId(a), ValueId(b)).map(|v| v.0)),
            differ: prim!(|s, [a, b]| holds(s.differ(ValueId(a), ValueId(b)))),
            test: prim!(
                |s, [head, v]| s.test(HeadId(head), ValueId(v)).map(|h| if h {
                    TRUE.0
                } else {
                    FALSE.0
                })
            ),
            narrowing: prim!(|s, [head, tys, x]| s
                .narrowing(HeadId(head), TysId(tys), Id(x) == TRUE)
                .map(|v| v.0)),
            is_ctor: prim!(|s, [head]| holds(matches!(
                s.role(HeadId(head)),
                Some(Role::Ctor { .. })
            ))),
            is_projection: prim!(|s, [head]| holds(s.is_projection(HeadId(head)))),
            is_func: prim!(|s, [head]| holds(s.is_func(HeadId(head)))),
            is_lt: prim!(|_s, [op]| holds(matches!(op_of(op), BinOp::LtI | BinOp::LtR))),
            add_sub: prim!(|_s, [outer, inner]| holds(matches!(
                (op_of(outer), op_of(inner)),
                (BinOp::AddI, BinOp::SubI) | (BinOp::AddR, BinOp::SubR)
            ))),
            sub_add: prim!(|_s, [outer, inner]| holds(matches!(
                (op_of(outer), op_of(inner)),
                (BinOp::SubI, BinOp::AddI) | (BinOp::SubR, BinOp::AddR)
            ))),

            become_literal: action(db, |act, args| {
                let &[x, lit] = args else { unreachable!() };
                let b = act.builder();
                let lit = b.host.lit_of(&b.rows, LitId(lit.0), x);
                b.host.union(x, lit);
            }),
            refine: action(db, |act, args| {
                let &[x, value] = args else { unreachable!() };
                act.host.refine(x, ValueId(value.0));
            }),
            accessors: action(db, |act, args| {
                let [head, tys, generation, fields @ .., x] = args else {
                    unreachable!()
                };
                let symbols = Arc::clone(act.host.symbols());
                let Some(Role::Ctor { projections, .. }) = symbols.role(HeadId(head.0)) else {
                    unreachable!("the rule checks for constructors");
                };
                assert_eq!(
                    fields.len(),
                    projections.len(),
                    "a constructor applied to the wrong number of fields"
                );
                for (&projection, &field) in projections.iter().zip(fields) {
                    let projection = symbols.func(projection);
                    let mut b = act.builder();
                    as_deep_as(&mut b, GenerationId(generation.0), |b| {
                        let app = b.host.app(&b.rows, projection, TysId(tys.0), &[*x]);
                        b.host.union(app, field);
                    });
                    act.insert(Table::Field, &[Id(projection.0), *tys, *x, field]);
                }
            }),
            field_of_ite: action(db, |act, args| {
                let &[projection, tys, x, c, a, b] = args else {
                    unreachable!()
                };
                let build = act.builder();
                // One way to see the field is enough.
                if build
                    .rows
                    .get(Table::Field, &[projection, tys, x])
                    .is_some()
                {
                    return;
                }
                let field = build.host.ite(&build.rows, c, a, b);
                act.insert(Table::Field, &[projection, tys, x, field]);
            }),
            is_not: action(db, |act, args| {
                let &[x, class] = args else { unreachable!() };
                let b = act.builder();
                let not = b.host.not(&b.rows, x);
                b.host.union(class, not);
            }),
            disequal: action(db, |act, args| {
                let &[l, r] = args else { unreachable!() };
                let b = act.builder();
                let eq = b.host.bin(&b.rows, BinOp::Eq, l, r);
                b.host.union(eq, FALSE);
            }),
            args_differ: action(db, |act, args| {
                let (a, b) = args.split_at(args.len() / 2);
                let host = &*act.host;
                let mut open = a
                    .iter()
                    .zip(b)
                    .map(|(&a, &b)| (host.find(a), host.find(b)))
                    .filter(|(a, b)| a != b);
                let (Some((l, r)), None) = (open.next(), open.next()) else {
                    return;
                };
                let b = act.builder();
                let eq = b.host.bin(&b.rows, BinOp::Eq, l, r);
                b.host.union(eq, FALSE);
            }),
            inject: action(db, |act, args| {
                let [head, l, r, class, args @ ..] = args else {
                    unreachable!()
                };
                let (l, r) = (act.host.find(*l), act.host.find(*r));
                if l == r
                    || !act
                        .host
                        .first_time(&[Id(u32::MAX), *head, l.min(r), l.max(r)])
                {
                    return;
                }
                let (a, b) = args.split_at(args.len() / 2);
                let build = act.builder();
                let mut all = TRUE;
                for (&a, &b) in a.iter().zip(b).rev() {
                    let eq = build.host.bin(&build.rows, BinOp::Eq, a, b);
                    all = build.host.ite(&build.rows, eq, all, FALSE);
                }
                build.host.union(*class, all);
            }),
        }
    }
}

/// Two variables over the operands of an equality and the class of it, stating
/// the equality in one of its two orders. Equality is symmetric, its rows are
/// not: a rule about one particular operand is stated for both orders.
fn eq_row(r: &mut Rule<'_>, flip: bool, l: &Term, rhs: &Term, class: &Term) {
    let op = r.sym(op_code(BinOp::Eq));
    let (a, b) = if flip { (rhs, l) } else { (l, rhs) };
    r.row(Table::Bin, &[op, a.clone(), b.clone(), class.clone()]);
}

/// The rules over the fixed tables.
pub(crate) fn install_structural(g: &mut EGraph) {
    let prims = g.prims();
    let p = &prims.structural;

    // ---- Folding -------------------------------------------------------------

    // A binary operator on operands whose values are known, or exclude each
    // other.
    g.rule(Phase::Fold, "fold-binary", |r| {
        let [a, b, x] = r.classes();
        let [op, va, vb, lit] = r.symbols();
        r.row(Table::Bin, &[op.clone(), a.clone(), b.clone(), x.clone()]);
        r.row(Table::Value, &[a, va.clone()]);
        r.row(Table::Value, &[b, vb.clone()]);
        r.prim(p.fold_binary, &[op, va, vb, lit.clone()]);
        r.run(p.become_literal, &[x, lit]);
    });
    g.rule(Phase::Fold, "fold-cast", |r| {
        let [a, x] = r.classes();
        let [va, lit] = r.symbols();
        r.row(Table::Cast, &[a.clone(), x.clone()]);
        r.row(Table::Value, &[a, va.clone()]);
        r.prim(p.fold_cast, &[va, lit.clone()]);
        r.run(p.become_literal, &[x, lit]);
    });
    // `x + 0`, `x * 1`, `x - x`, `x == x`, ... See `bin_identity`.
    g.rule(Phase::Fold, "binary-identity", |r| {
        let [a, b, x, y] = r.classes();
        let op = r.symbol();
        r.row(Table::Bin, &[op.clone(), a.clone(), b.clone(), x.clone()]);
        r.prim(p.bin_identity, &[op, a, b, y.clone()]);
        r.union(&x, &y);
    });
    // `ite(true, x, y)`, `ite(c, x, x)`, `ite(c, true, false)`, ... See
    // `ite_identity`.
    g.rule(Phase::Fold, "ite-identity", |r| {
        let [c, t, e, x, y] = r.classes();
        r.row(Table::Ite, &[c.clone(), t.clone(), e.clone(), x.clone()]);
        r.prim(p.ite_identity, &[c, t, e, y.clone()]);
        r.union(&x, &y);
    });
    // An `ite` of constructions is one of their variants.
    g.rule(Phase::Fold, "ite-value", |r| {
        let [c, t, e, x] = r.classes();
        let [vt, ve, v] = r.symbols();
        r.row(Table::Ite, &[c, t.clone(), e.clone(), x.clone()]);
        r.row(Table::Value, &[t, vt.clone()]);
        r.row(Table::Value, &[e, ve.clone()]);
        r.prim(p.join, &[vt, ve, v.clone()]);
        r.run(p.refine, &[x, v]);
    });

    // ---- Conditionals ----------------------------------------------------------

    // An arm whose value excludes the value of the `ite` is not the one taken,
    // so the condition is decided. Over booleans this is how `a && b`, `a || b`
    // and `!a` decompose (they are `ite`s). When both arms are excluded the
    // condition is decided both ways, which is the contradiction: `ite(c, 1, 2)
    // == 0` is refuted without a split on `c`.
    //
    // On constructors this inverts a tower of `ite`s (an enum snapshot) equated
    // with one construction: each arm of another variant decides its guard, and
    // `ite-identity` exposes the next level.
    for (name, then) in [
        ("ite-arm-excluded-then", true),
        ("ite-arm-excluded-else", false),
    ] {
        g.rule(Phase::Reduce, name, |r| {
            let [c, t, e, x] = r.classes();
            let [va, vx] = r.symbols();
            r.row(Table::Ite, &[c.clone(), t.clone(), e.clone(), x.clone()]);
            r.row(Table::Value, &[if then { t } else { e }, va.clone()]);
            r.row(Table::Value, &[x, vx.clone()]);
            r.check(p.differ, &[va, vx]);
            let taken = r.the(if then { FALSE } else { TRUE });
            r.union(&c, &taken);
        });
    }

    // ---- Algebraic data types ----------------------------------------------------

    // A projection through `ite`s: `(c ? x : y).f` is `c ? x.f : y.f` where both
    // fields can be seen. Asked for from above, answered from below.
    g.rule(Phase::Reduce, "proj-ite-demand-arms", |r| {
        let [c, t, e, x] = r.classes();
        let [f, tys] = r.symbols();
        let no = r.sym(0);
        r.row(
            Table::Wanted,
            &[f.clone(), tys.clone(), x.clone(), no.clone()],
        );
        r.row(Table::Ite, &[c, t.clone(), e.clone(), x]);
        r.insert(Table::Wanted, &[f.clone(), tys.clone(), t, no.clone()]);
        r.insert(Table::Wanted, &[f, tys, e, no]);
    });
    g.rule(Phase::Reduce, "proj-ite", |r| {
        let [c, t, e, x, a, b] = r.classes();
        let [f, tys] = r.symbols();
        let no = r.sym(0);
        r.row(Table::Wanted, &[f.clone(), tys.clone(), x.clone(), no]);
        r.row(Table::Ite, &[c.clone(), t.clone(), e.clone(), x.clone()]);
        r.row(Table::Field, &[f.clone(), tys.clone(), t, a.clone()]);
        r.row(Table::Field, &[f.clone(), tys.clone(), e, b.clone()]);
        r.run(p.field_of_ite, &[f, tys, x, c, a, b]);
    });

    // ---- Equality ----------------------------------------------------------------

    // `b == false` is `!b`, i.e. `ite(b, false, true)`, the spelling the prover
    // decomposes.
    for (name, flip) in [("eq-false-is-not-l", false), ("eq-false-is-not-r", true)] {
        g.rule(Phase::Simplify, name, |r| {
            let [b, x] = r.classes();
            let f = r.the(FALSE);
            eq_row(r, flip, &f, &b, &x);
            r.run(p.is_not, &[b, x]);
        });
    }
    g.rule(Phase::Simplify, "eq-true-union", |r| {
        let [a, b] = r.classes();
        let t = r.the(TRUE);
        eq_row(r, false, &a, &b, &t);
        r.union(&a, &b);
    });
    // `a == b` and `b == a` are one class. New equalities are built in one
    // order; unions of operands can leave both.
    g.rule(Phase::Simplify, "eq-mirror", |r| {
        let [a, b, x, y] = r.classes();
        eq_row(r, false, &a, &b, &x);
        eq_row(r, true, &a, &b, &y);
        r.union(&x, &y);
    });

    // ---- Arithmetic --------------------------------------------------------------

    // `(x - p) + p`, `p + (x - p)`, `(x + p) - p` and `(p + x) - p` are `x`. A
    // consume/produce cycle at one location leaves the chunk's permission in
    // this shape. All orders are spelled out because there is no commutativity
    // rule (it blows the graph up).
    for (name, ops, inner_left, p_first) in [
        ("add-sub-cancel-r", p.add_sub, true, false),
        ("add-sub-cancel-l", p.add_sub, false, false),
        ("sub-add-cancel-r", p.sub_add, true, false),
        ("sub-add-cancel-l", p.sub_add, true, true),
    ] {
        g.rule(Phase::Simplify, name, |r| {
            let [x, q, inner, whole] = r.classes();
            let [outer_op, inner_op] = r.symbols();
            let (a, b) = if inner_left {
                (&inner, &q)
            } else {
                (&q, &inner)
            };
            r.row(
                Table::Bin,
                &[outer_op.clone(), a.clone(), b.clone(), whole.clone()],
            );
            let (a, b) = if p_first { (&q, &x) } else { (&x, &q) };
            r.row(
                Table::Bin,
                &[inner_op.clone(), a.clone(), b.clone(), inner.clone()],
            );
            r.check(ops, &[outer_op, inner_op]);
            r.union(&whole, &x);
        });
    }
    // `a < b` refutes `b < a`, where that is in the graph: the one order fact
    // that takes an assumed `none < p` to the `!(p < none)` a slot asks for.
    // `below-refutes-gt` finds it too, one iteration later.
    g.rule(Phase::Simplify, "lt-asymmetry", |r| {
        let [a, b, y] = r.classes();
        let op = r.symbol();
        let t = r.the(TRUE);
        r.row(Table::Bin, &[op.clone(), a.clone(), b.clone(), t]);
        r.row(Table::Bin, &[op.clone(), b, a, y.clone()]);
        r.check(p.is_lt, &[op]);
        let f = r.the(FALSE);
        r.union(&y, &f);
    });

    // `<` is a strict partial order, and `<=`, which is spelled `!(b < a)`, the
    // partial order that goes with it. Every decided comparison is a step up:
    // `a < b` from `a` to `b`, and a refuted `b < a` too, as `a <= b`.
    // `Table::Below` is the transitive closure of the steps, a chain being
    // strict if one of its steps is. It holds no terms: a chain decides the
    // comparisons the graph has, and builds none for the pairs in between.
    fn step(r: &mut Rule<'_>, op: &Term, a: &Term, b: &Term, strict: bool) {
        let (l, rhs, holds) = if strict { (a, b, TRUE) } else { (b, a, FALSE) };
        let holds = r.the(holds);
        r.row(Table::Bin, &[op.clone(), l.clone(), rhs.clone(), holds]);
    }
    for (name, strict) in [("below-lt", true), ("below-le", false)] {
        g.rule(Phase::Simplify, name, |r| {
            let [a, b] = r.classes();
            let op = r.symbol();
            step(r, &op, &a, &b, strict);
            r.check(p.is_lt, std::slice::from_ref(&op));
            let how = r.sym(strict as u32);
            r.insert(Table::Below, &[op, a, b, how]);
        });
    }
    for (name, strict) in [("below-then-lt", true), ("below-then-le", false)] {
        g.rule(Phase::Simplify, name, |r| {
            let [a, b, c] = r.classes();
            let [op, so_far] = r.symbols();
            r.row(
                Table::Below,
                &[op.clone(), a.clone(), b.clone(), so_far.clone()],
            );
            step(r, &op, &b, &c, strict);
            let how = if strict { r.sym(1) } else { so_far };
            r.insert(Table::Below, &[op, a, c, how]);
        });
    }
    g.rule(Phase::Simplify, "below-proves-lt", |r| {
        let [a, b, x] = r.classes();
        let op = r.symbol();
        let strict = r.sym(1);
        r.row(Table::Below, &[op.clone(), a.clone(), b.clone(), strict]);
        r.row(Table::Bin, &[op, a, b, x.clone()]);
        let t = r.the(TRUE);
        r.union(&x, &t);
    });
    g.rule(Phase::Simplify, "below-refutes-gt", |r| {
        let [a, b, x] = r.classes();
        let [op, how] = r.symbols();
        r.row(Table::Below, &[op.clone(), a.clone(), b.clone(), how]);
        r.row(Table::Bin, &[op, b, a, x.clone()]);
        let f = r.the(FALSE);
        r.union(&x, &f);
    });
    // `b <= a`, and a chain from `a` up to `b`: they are equal.
    g.rule(Phase::Simplify, "le-antisymmetry", |r| {
        let [a, b] = r.classes();
        let [op, how] = r.symbols();
        let f = r.the(FALSE);
        r.row(Table::Bin, &[op.clone(), a.clone(), b.clone(), f]);
        r.row(Table::Below, &[op, a.clone(), b.clone(), how]);
        r.union(&a, &b);
    });

    // ---- Disequality -------------------------------------------------------------

    // Unit propagation from a refuted equality through an `ite`: `(c ? x : y) ==
    // x` being false means the condition is false, and `y == x` is false too.
    // The second half walks down a tower of `ite`s, one level at a time; two
    // refuted equalities deciding one condition both ways are how an exhausted
    // enum match is refuted.
    //
    // Not distribution of `==` over `ite`, which multiplies the guard towers of
    // path conditions.
    for (name, then) in [("eq-false-then", true), ("eq-false-else", false)] {
        for flip in [false, true] {
            g.rule(Phase::Simplify, name, |r| {
                let [c, other, z, whole] = r.classes();
                let f = r.the(FALSE);
                eq_row(r, flip, &whole, &z, &f);
                let (a, b) = if then { (&z, &other) } else { (&other, &z) };
                r.row(Table::Ite, &[c.clone(), a.clone(), b.clone(), whole]);
                let taken = r.the(if then { FALSE } else { TRUE });
                r.union(&c, &taken);
                r.run(p.disequal, &[other, z]);
            });
        }
    }
}

/// The rules over applications to `n` arguments.
pub(crate) fn install_arity(g: &mut EGraph, n: usize) {
    let prims = g.prims();
    let p = &prims.structural;

    /// A row of applications to `args` with output `x`.
    fn app(r: &mut Rule<'_>, head: &Term, tys: &Term, args: &[Term], x: &Term) {
        let mut row = vec![head.clone(), tys.clone()];
        row.extend_from_slice(args);
        row.push(x.clone());
        r.row(Table::App(args.len()), &row);
    }

    if n == 1 {
        // A tester is decided by the variants its argument may still be.
        g.rule(Phase::Reduce, "is", |r| {
            let [a, x, holds] = r.classes();
            let [head, tys, va] = r.symbols();
            app(r, &head, &tys, std::slice::from_ref(&a), &x);
            r.row(Table::Value, &[a, va.clone()]);
            r.prim(p.test, &[head, va, holds.clone()]);
            r.union(&x, &holds);
        });
        // A decided tester narrows the variants of its argument. Exclusivity,
        // the last variant and "all testers false" all follow from the set.
        for (name, holds) in [
            ("variant-narrow-true", TRUE),
            ("variant-narrow-false", FALSE),
        ] {
            g.rule(Phase::Reduce, name, |r| {
                let a = r.class();
                let [head, tys, v] = r.symbols();
                let holds = r.the(holds);
                app(r, &head, &tys, std::slice::from_ref(&a), &holds);
                r.prim(p.narrowing, &[head, tys, holds, v.clone()]);
                r.run(p.refine, &[a, v]);
            });
        }
        g.rule(Phase::Reduce, "proj-ite-demand", |r| {
            let [a, x] = r.classes();
            let [head, tys] = r.symbols();
            app(r, &head, &tys, std::slice::from_ref(&a), &x);
            r.check(p.is_projection, std::slice::from_ref(&head));
            let no = r.sym(0);
            r.insert(Table::Wanted, &[head, tys, a, no]);
        });
        g.rule(Phase::Reduce, "proj", |r| {
            let [a, x, field] = r.classes();
            let [head, tys] = r.symbols();
            app(r, &head, &tys, std::slice::from_ref(&a), &x);
            r.row(Table::Field, &[head, tys, a, field.clone()]);
            r.union(&x, &field);
        });

        // Congruence, contrapositively at the application: if some `f(a)` and
        // `f(b)` have values that exclude each other, `a == b` is false. Sound
        // for any `f`. Prusti boxes a primitive in a domain with a `cons` and a
        // `value`, so `cons(1)` and `cons(4)` differ only because `value(cons(1))
        // == 1` and `value(cons(4)) == 4`.
        //
        // Unary observations only: further arguments would have to be equal
        // pairwise, and every observation this exists for is unary.
        g.rule(Phase::Simplify, "distinguishing-observation", |r| {
            let [a, b, x, fa, fb] = r.classes();
            let [head, tys, va, vb] = r.symbols();
            eq_row(r, false, &a, &b, &x);
            app(r, &head, &tys, &[a], &fa);
            app(r, &head, &tys, &[b], &fb);
            r.row(Table::Value, &[fa, va.clone()]);
            r.row(Table::Value, &[fb, vb.clone()]);
            r.check(p.is_func, &[head]);
            r.check(p.differ, &[va, vb]);
            let f = r.the(FALSE);
            r.union(&x, &f);
        });
    }

    super::function::install_arity(g, n);
    if n == 0 {
        return;
    }

    // A construction `x = C(a..)` gets its fields, `C.i(x) == a_i`. This is also
    // injectivity: two constructions in one class share the term `C.i(x)`.
    //
    // The fields are as deep as the construction itself, and not as its
    // class, which is of the input once the construction equals a term of the
    // program: a quantifier that builds a construction and matches one of its
    // fields would go on for ever (`as_deep_as`). The rule is found again when
    // the construction becomes shallower (`Host::built_again`), and building
    // the fields again makes them as shallow.
    g.rule(Phase::Reduce, "accessor", |r| {
        let args: Vec<Term> = (0..n).map(|_| r.class()).collect();
        let x = r.class();
        let [head, tys] = r.symbols();
        let mut key = vec![head.clone(), tys.clone()];
        key.extend_from_slice(&args);
        let generation = applied(r, key, Some(&x));
        r.check(p.is_ctor, std::slice::from_ref(&head));
        let mut row = vec![head, tys, generation];
        row.extend(args);
        row.push(x);
        r.run(p.accessors, &row);
    });

    // Congruence, contrapositively at the arguments: from `f(a..) != f(b..)`
    // where all argument pairs but one are equal, that one differs. Sound for
    // any `f`, injective or not. With two open pairs it would be a disjunction,
    // which an e-graph cannot hold.
    //
    // This connects an unboxed comparison with its boxed source: `value(v) !=
    // 0`, with `value(cons(0)) == 0`, refutes `v == cons(0)`.
    //
    // Which pair is open is for the action to find. When a union closes another
    // pair later, it changes one of the two rows, so the match is found again.
    g.rule(Phase::Simplify, "contra-congruence", |r| {
        let mut args: Vec<Term> = (0..n).map(|_| r.class()).collect();
        let others: Vec<Term> = (0..n).map(|_| r.class()).collect();
        let [l, rhs] = r.classes();
        let [head, tys] = r.symbols();
        let f = r.the(FALSE);
        eq_row(r, false, &l, &rhs, &f);
        app(r, &head, &tys, &args, &l);
        app(r, &head, &tys, &others, &rhs);
        r.check(p.is_func, &[head]);
        args.extend(others);
        r.run(p.args_differ, &args);
    });

    // Field and predicate addresses are equal exactly when their arguments are:
    // `g(a1, a2) == g(b1, b2)` is `a1 == b1 && a2 == b2`.
    g.rule(Phase::Simplify, "address-injectivity", |r| {
        let a: Vec<Term> = (0..n).map(|_| r.class()).collect();
        let b: Vec<Term> = (0..n).map(|_| r.class()).collect();
        let [l, rhs, x] = r.classes();
        let [head, tys] = r.symbols();
        let no = r.sym(0);
        r.row(Table::Address, &[head.clone(), no]);
        eq_row(r, false, &l, &rhs, &x);
        app(r, &head, &tys, &a, &l);
        app(r, &head, &tys, &b, &rhs);
        let mut row = vec![head, l, rhs, x];
        row.extend(a);
        row.extend(b);
        r.run(p.inject, &row);
    });
}
