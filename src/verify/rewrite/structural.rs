//! The structural rules: what a term equals because of its shape and of what is
//! known about its parts.
//!
//! Operators, casts and `ite`s are folded by the host, when they are built and when
//! an operand changes ([`Host`](crate::verify::egraph::Host)). These rules are the
//! rest: algebraic data types, and what follows from several terms together or from
//! what is known about a term itself.
//!
//! A rule that merges classes existing already is a plain egglog rule. One that
//! needs a new term ends in an *action*, a callback building it.

use std::sync::Arc;

use egglog_bridge::EGraph as Db;
use egglog_core_relations::ExternalFunctionId;

use super::{applied, as_deep_as};
use crate::verify::egraph::generation::GenerationId;
use crate::verify::egraph::symbols::{HeadId, Role, Symbols, TysId, ValueId};
use crate::verify::egraph::{
    EGraph, FALSE, Id, Phase, Rows as _, Rule, TRUE, Table, Term, action, op_code, op_of,
    primitive, words,
};
use crate::vmir::BinOp;

/// Every rule `rewrite.drop_rules` can name.
const RULES: [&str; 21] = [
    "is",
    "variant-narrow-true",
    "variant-narrow-false",
    "accessor",
    "proj-ite-demand",
    "proj-ite-demand-arms",
    "proj-ite",
    "proj",
    "eq-mirror",
    "add-sub-cancel-r",
    "add-sub-cancel-l",
    "sub-add-cancel-r",
    "sub-add-cancel-l",
    "lt-asymmetry",
    "eq-false-then",
    "eq-false-else",
    "eq-false-same-condition",
    "read-ite",
    "contra-congruence",
    "distinguishing-observation",
    "compare-arguments",
];

/// The names `rewrite.drop_rules` may use.
pub(crate) fn static_rule_names() -> Vec<String> {
    let mut names: Vec<String> = RULES.iter().map(|r| r.to_string()).collect();
    names.sort();
    names
}

#[derive(Clone, Copy)]
pub(crate) struct Prims {
    /// Whether two values exclude each other.
    differ: ExternalFunctionId,
    /// `(head, value) -> true or false`, for a tester.
    test: ExternalFunctionId,
    /// `(head, types, true or false) -> value`, for a tester.
    narrowing: ExternalFunctionId,
    /// Whether a head is a constructor or has injective parameters.
    has_injective_args: ExternalFunctionId,
    is_projection: ExternalFunctionId,
    is_func: ExternalFunctionId,
    is_lt: ExternalFunctionId,
    /// Whether a class is neither `true` nor `false`.
    undecided: ExternalFunctionId,
    /// Whether two operators are the `+` and the `-` of one sort.
    add_sub: ExternalFunctionId,
    sub_add: ExternalFunctionId,

    /// `(x, value)`.
    refine: ExternalFunctionId,
    /// `(head, types, generation, arg.., x)`: state the fields of the construction
    /// `x`, or the injective arguments of any other application `x`.
    accessors: ExternalFunctionId,
    /// `(projection, types, x, c, a, b)`: the field of `x` is `c ? a : b`.
    field_of_ite: ExternalFunctionId,
    /// `(projection, types, x, 0)`: ask for the field of `x`, unless it is known.
    demand: ExternalFunctionId,
    /// `(read, types, generation, x, c, m1, m2, at)`: the read `x` at `at` of the map
    /// `c ? m1 : m2` is `c ? read(m1, at) : read(m2, at)`.
    read_of_ite: ExternalFunctionId,
    /// `(a, b)`: they differ.
    disequal: ExternalFunctionId,
    /// `(c, a1, b1, a2, b2)`: `c ? a1 : b1` and `c ? a2 : b2` differ.
    arms_differ: ExternalFunctionId,
    /// `(a.., b..)`: some `f(a..)` and `f(b..)` differ.
    args_differ: ExternalFunctionId,
    /// `(function, types, x, y, eq)`: compare the injective arguments of which the
    /// function made `x` and `y`. `eq` is `x == y`.
    compare: ExternalFunctionId,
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
            has_injective_args: prim!(|s, [head]| holds(matches!(
                s.role(HeadId(head)),
                Some(Role::Ctor { .. } | Role::Injective { .. })
            ))),
            is_projection: prim!(|s, [head]| holds(s.is_projection(HeadId(head)))),
            is_func: prim!(|s, [head]| holds(s.is_func(HeadId(head)))),
            is_lt: prim!(|_s, [op]| holds(matches!(op_of(op), BinOp::LtI | BinOp::LtR))),
            undecided: prim!(|_s, [x]| holds(![TRUE, FALSE].contains(&Id(x)))),
            add_sub: prim!(|_s, [outer, inner]| holds(matches!(
                (op_of(outer), op_of(inner)),
                (BinOp::AddI, BinOp::SubI) | (BinOp::AddR, BinOp::SubR)
            ))),
            sub_add: prim!(|_s, [outer, inner]| holds(matches!(
                (op_of(outer), op_of(inner)),
                (BinOp::SubI, BinOp::AddI) | (BinOp::SubR, BinOp::AddR)
            ))),

            refine: action(db, |act, args| {
                let &[x, value] = args else { unreachable!() };
                act.host.refine(x, ValueId(value.0));
            }),
            accessors: action(db, |act, args| {
                let [head, tys, generation, args @ .., x] = args else {
                    unreachable!()
                };
                let symbols = Arc::clone(act.host.symbols());
                let projections = match symbols.role(HeadId(head.0)) {
                    Some(Role::Ctor { projections, .. }) => projections,
                    Some(Role::Injective { positions, .. }) => {
                        for (i, &position) in (0..).zip(positions.iter()) {
                            let row = [*head, Id(i), *tys, *x, args[position]];
                            act.insert(Table::InjectiveArg, &row);
                        }
                        return;
                    }
                    _ => unreachable!("the rule checks for injective functions"),
                };
                assert_eq!(
                    args.len(),
                    projections.len(),
                    "a constructor applied to the wrong number of fields"
                );
                for (&projection, &field) in projections.iter().zip(args) {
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
            demand: action(db, |act, args| {
                let field = &args[..3];
                if act.builder().rows.get(Table::Field, field).is_none() {
                    act.insert(Table::Wanted, args);
                }
            }),
            read_of_ite: action(db, |act, args| {
                let &[read, tys, generation, x, c, m1, m2, at] = args else {
                    unreachable!()
                };
                let mut b = act.builder();
                as_deep_as(&mut b, GenerationId(generation.0), |b| {
                    let [then, els] = [m1, m2]
                        .map(|m| b.host.app(&b.rows, HeadId(read.0), TysId(tys.0), &[m, at]));
                    let value = b.host.ite(&b.rows, c, then, els);
                    b.host.union(x, value);
                });
            }),
            arms_differ: action(db, |act, args| {
                let &[c, a1, b1, a2, b2] = args else {
                    unreachable!()
                };
                let b = act.builder();
                let [then, els] =
                    [(a1, a2), (b1, b2)].map(|(l, r)| b.host.bin(&b.rows, BinOp::Eq, l, r));
                let same = b.host.ite(&b.rows, c, then, els);
                b.host.union(same, FALSE);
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
            compare: action(db, |act, args| {
                let &[head, tys, x, y, eq] = args else {
                    unreachable!()
                };
                let mut build = act.builder();
                let symbols = Arc::clone(build.host.symbols());
                let Some(Role::Injective { positions, all }) = symbols.role(HeadId(head.0)) else {
                    unreachable!("only functions with injective parameters have rows");
                };
                let eq = build.host.find(eq);
                // If it is true, `x` and `y` are one class and share their rows. If it is
                // false, some argument differs, but it can be one without a mark.
                if eq == TRUE || (eq == FALSE && !all) {
                    return;
                }
                let mut same = TRUE;
                for i in (0..positions.len() as u32).rev() {
                    let [a, b] = [x, y].map(|x| {
                        let row = [head, Id(i), tys, x];
                        let arg = build.rows.get(Table::InjectiveArg, &row);
                        arg.expect("the rows of an application are written together")
                    });
                    let eq_arg = build.host.bin(&build.rows, BinOp::Eq, a, b);
                    same = build.host.ite(&build.rows, eq_arg, same, FALSE);
                }
                if *all {
                    build.host.union(eq, same);
                } else {
                    let fact = build.implies(eq, same);
                    build.assume(fact);
                }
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

    // ---- Disequality -------------------------------------------------------------

    // `f(a, x) == f(b, y)` gives `a == b` where the first parameter of `f` is
    // injective. So where somebody asks for the equality of the applications, build
    // `a == b`: if that is false, they differ. If every parameter is injective, the
    // applications are equal exactly if all their arguments are, by congruence.
    g.rule(Phase::Simplify, "compare-arguments", |r| {
        let [x, y, eq, a, b] = r.classes();
        let [head, tys] = r.symbols();
        let first = r.sym(0);
        for (x, a) in [(&x, a), (&y, b)] {
            r.row(
                Table::InjectiveArg,
                &[head.clone(), first.clone(), tys.clone(), x.clone(), a],
            );
        }
        eq_row(r, false, &x, &y, &eq);
        r.run(p.compare, &[head, tys, x, y, eq]);
    });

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
    // Two `ite`s on one condition differ if they do in the arm that is taken. So if they
    // agree in one arm, the other one is taken. The pairs are those of the two towers level
    // by level, and only below an equality that is refuted.
    //
    // Nothing follows from `true == false`: that conditions with these values differ is
    // known. And the rule would never end, since what it states is itself an `ite` that is
    // `false`. All others that it reads are over arms that were there before.
    g.rule(Phase::Simplify, "eq-false-same-condition", |r| {
        let [c, a1, b1, a2, b2, l, rhs] = r.classes();
        let f = r.the(FALSE);
        eq_row(r, false, &l, &rhs, &f);
        r.row(Table::Ite, &[c.clone(), a1.clone(), b1.clone(), l.clone()]);
        r.row(
            Table::Ite,
            &[c.clone(), a2.clone(), b2.clone(), rhs.clone()],
        );
        r.check(p.undecided, &[l]);
        r.check(p.undecided, &[rhs]);
        r.run(p.arms_differ, &[c, a1, b1, a2, b2]);
    });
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
        // Not for a field that is known: `proj-ite` would not state it again, and the
        // new row would cost another run of the rules for each construction, whose
        // fields `accessor` both builds and states.
        g.rule(Phase::Reduce, "proj-ite-demand", |r| {
            let [a, x] = r.classes();
            let [head, tys] = r.symbols();
            app(r, &head, &tys, std::slice::from_ref(&a), &x);
            r.check(p.is_projection, std::slice::from_ref(&head));
            let no = r.sym(0);
            r.run(p.demand, &[head, tys, a, no]);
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

    if n == 2 {
        // A read of a map that is `c ? m1 : m2`, as after a branch, is the reads of the two.
        // One read per address and map, however they are nested.
        g.rule(Phase::Instantiate, "read-ite", |r| {
            let [m, at, x, c, m1, m2] = r.classes();
            let [read, tys] = r.symbols();
            let no = r.sym(0);
            r.row(Table::MapRead, &[read.clone(), no]);
            r.row(Table::Ite, &[c.clone(), m1.clone(), m2.clone(), m.clone()]);
            let key = vec![read.clone(), tys.clone(), m, at.clone()];
            let generation = applied(r, key, Some(&x));
            r.run(p.read_of_ite, &[read, tys, generation, x, c, m1, m2, at]);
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
    //
    // An application of a function with injective parameters gets rows in
    // `InjectiveArg` instead: no expression of the program reads its arguments, so
    // they need no terms.
    g.rule(Phase::Reduce, "accessor", |r| {
        let args: Vec<Term> = (0..n).map(|_| r.class()).collect();
        let x = r.class();
        let [head, tys] = r.symbols();
        let mut key = vec![head.clone(), tys.clone()];
        key.extend_from_slice(&args);
        let generation = applied(r, key, Some(&x));
        r.check(p.has_injective_args, std::slice::from_ref(&head));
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
}
