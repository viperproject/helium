//! The arithmetic and equality identities. The one-level ones read only a
//! node's neighborhood, so they are [`queue_rule`]s; the two-level cancellations
//! stay plain `rw!` patterns.

use egg::{EGraph, Id, rewrite as rw};
use num::{BigInt, BigRational};

use crate::verify::analysis::ConstFold;
use crate::verify::lang::{Discriminant, Symbolic};
use crate::vmir::{BinOp, Literal};

use super::*;

fn int(n: i64) -> Literal {
    Literal::Int(BigInt::from(n))
}

fn real(n: i64) -> Literal {
    Literal::Real(BigRational::from_integer(BigInt::from(n)))
}

/// Which operand of a binary node a rule's literal sits in.
#[derive(Clone, Copy)]
enum Side {
    Left,
    Right,
}

/// The operands of `node` if it is an `op` node: `(x, other)`, `other` the one
/// on `side`.
fn operands(node: &Symbolic, op: BinOp, side: Side) -> Option<(Id, Id)> {
    match node {
        Symbolic::Binary(o, [l, r]) if *o == op => Some(match side {
            Side::Right => (*l, *r),
            Side::Left => (*r, *l),
        }),
        _ => None,
    }
}

/// `x op unit ⇒ x` (`unit` on `side`), e.g. `x + 0 ⇒ x`.
fn unit_rule(name: &str, op: BinOp, side: Side, unit: Literal) -> Rule {
    queue_rule(
        name,
        vec![Discriminant::Binary(op)],
        false,
        move |egraph: &mut EGraph<Symbolic, ConstFold>,
              class,
              node: &Symbolic,
              changed: &mut Vec<Id>| {
            if let Some((x, u)) = operands(node, op, side)
                && is_lit(egraph, u, &unit)
            {
                union_classes(egraph, class, x, changed);
            }
        },
    )
}

/// `x op zero ⇒ zero` (`zero` on `side`), e.g. `x * 0 ⇒ 0`.
fn absorb_rule(name: &str, op: BinOp, side: Side, zero: Literal) -> Rule {
    queue_rule(
        name,
        vec![Discriminant::Binary(op)],
        false,
        move |egraph: &mut EGraph<Symbolic, ConstFold>,
              class,
              node: &Symbolic,
              changed: &mut Vec<Id>| {
            if let Some((_, z)) = operands(node, op, side)
                && is_lit(egraph, z, &zero)
            {
                union_lit(egraph, class, zero.clone(), changed);
            }
        },
    )
}

/// `x op x ⇒ result`, e.g. `x - x ⇒ 0`. Fires once the operands share a class.
fn self_rule(name: &str, op: BinOp, result: Literal) -> Rule {
    queue_rule(
        name,
        vec![Discriminant::Binary(op)],
        false,
        move |egraph: &mut EGraph<Symbolic, ConstFold>,
              class,
              node: &Symbolic,
              changed: &mut Vec<Id>| {
            if let Some((l, r)) = operands(node, op, Side::Right)
                && l == r
            {
                union_lit(egraph, class, result.clone(), changed);
            }
        },
    )
}

/// The equality identities that read one `==` node.
fn eq_rule(
    name: &str,
    rule: impl Fn(&mut EGraph<Symbolic, ConstFold>, Id, Id, Id, &mut Vec<Id>) + Send + Sync + 'static,
) -> Rule {
    queue_rule(
        name,
        vec![Discriminant::Binary(BinOp::Eq)],
        false,
        move |egraph: &mut EGraph<Symbolic, ConstFold>,
              class,
              node: &Symbolic,
              changed: &mut Vec<Id>| {
            if let Symbolic::Binary(BinOp::Eq, [l, r]) = node {
                rule(egraph, class, *l, *r, changed);
            }
        },
    )
}

/// `b == false` is `!b`, i.e. `ite(b, false, true)`.
fn eq_false_is_not(
    egraph: &mut EGraph<Symbolic, ConstFold>,
    class: Id,
    b: Id,
    changed: &mut Vec<Id>,
) {
    let f = egraph.add(Symbolic::Lit(Literal::Bool(false)));
    let t = egraph.add(Symbolic::Lit(Literal::Bool(true)));
    let not = egraph.add(Symbolic::Ite([b, f, t]));
    union_classes(egraph, class, not, changed);
}

/// The static (ADT-independent) rule set run during saturation.
pub(super) fn static_rules() -> Vec<Rule> {
    let mut rules = terminating_ite_rules();
    rules.extend(vec![
        // Arithmetic identities, written once per operand sort (`+i` / `+r`) so
        // that a rule producing a literal produces the right one: an integer `0`
        // and a permission `0/1` are different literals, and merging them into
        // one e-class is a type error the analysis panics on.
        //
        // x + 0 => x
        unit_rule("add-zero-int-r", BinOp::AddI, Side::Right, int(0)),
        unit_rule("add-zero-int-l", BinOp::AddI, Side::Left, int(0)),
        unit_rule("add-zero-real-r", BinOp::AddR, Side::Right, real(0)),
        unit_rule("add-zero-real-l", BinOp::AddR, Side::Left, real(0)),
        // x - 0 => x
        unit_rule("sub-zero-int", BinOp::SubI, Side::Right, int(0)),
        unit_rule("sub-zero-real", BinOp::SubR, Side::Right, real(0)),
        // x * 1 => x
        unit_rule("mul-one-real-r", BinOp::MulR, Side::Right, real(1)),
        unit_rule("mul-one-real-l", BinOp::MulR, Side::Left, real(1)),
        unit_rule("mul-one-int-r", BinOp::MulI, Side::Right, int(1)),
        unit_rule("mul-one-int-l", BinOp::MulI, Side::Left, int(1)),
        // x * 0 => 0
        absorb_rule("mul-zero-real-r", BinOp::MulR, Side::Right, real(0)),
        absorb_rule("mul-zero-real-l", BinOp::MulR, Side::Left, real(0)),
        absorb_rule("mul-zero-int-r", BinOp::MulI, Side::Right, int(0)),
        absorb_rule("mul-zero-int-l", BinOp::MulI, Side::Left, int(0)),
        // x / 1 => x. No `x / x => 1` or `0 / x => 0`: division by zero is
        // unspecified (see `eval_binary`), so neither holds at `x = 0`.
        unit_rule("div-one-real", BinOp::DivR, Side::Right, real(1)),
        unit_rule("div-one-int", BinOp::DivI, Side::Right, int(1)),
        // (x - p) + p => x, and mirrors. A consume/produce cycle at one location
        // leaves the chunk's permission in this shape. Both operand orders are
        // spelled out because there is no commutativity rule (it blows the graph
        // up).
        rw!("add-sub-cancel-int-r"; "(+i (-i ?x ?p) ?p)" => "?x"),
        rw!("add-sub-cancel-int-l"; "(+i ?p (-i ?x ?p))" => "?x"),
        rw!("add-sub-cancel-real-r"; "(+r (-r ?x ?p) ?p)" => "?x"),
        rw!("add-sub-cancel-real-l"; "(+r ?p (-r ?x ?p))" => "?x"),
        rw!("sub-add-cancel-int-r"; "(-i (+i ?x ?p) ?p)" => "?x"),
        rw!("sub-add-cancel-int-l"; "(-i (+i ?p ?x) ?p)" => "?x"),
        rw!("sub-add-cancel-real-r"; "(-r (+r ?x ?p) ?p)" => "?x"),
        rw!("sub-add-cancel-real-l"; "(-r (+r ?p ?x) ?p)" => "?x"),
        // x - x => 0. The cancel rules above need nested `-`/`+` and so miss a
        // bare self-subtraction, which is what a give-back leaves when the
        // returned share is not the outer addend (`(p - p) + 1/1`).
        self_rule("sub-self-int", BinOp::SubI, int(0)),
        self_rule("sub-self-real", BinOp::SubR, real(0)),
        // x < x => false   (irreflexivity)
        self_rule("lt-irrefl-real", BinOp::LtR, Literal::Bool(false)),
        self_rule("lt-irrefl-int", BinOp::LtI, Literal::Bool(false)),
        // x == x => true   (reflexivity; also fires once congruence has merged
        // the two operands into one e-class)
        eq_rule("eq-refl", |egraph, class, l, r, changed| {
            if l == r {
                union_lit(egraph, class, Literal::Bool(true), changed);
            }
        }),
        // (a == b) proven true  =>  a ≡ b   (congruence). Only once the equality
        // is actually known true: `Assume` seeds this by unioning the `Eq`
        // e-class with `Lit(true)`, which `ConstFold` records as
        // `Data::Known(Bool(true))`.
        eq_rule("eq-true-union", |egraph, class, a, b, changed| {
            if known_bool(egraph, class) == Some(true) {
                union_classes(egraph, a, b, changed);
            }
        }),
        // `b == false` is `!b`, which lowers to `ite(b, false, true)`
        // (`translate/pure_exp.rs`, `UnOp::Not`). An equivalence, so no `Known`
        // gate. It also normalizes goals into the `Ite` spelling that
        // `Context::prove_by_ite_decomposition` decomposes — Prusti emits MIR asserts as `== false`,
        // which that tier would otherwise not recognize.
        eq_rule("eq-false-is-not-r", |egraph, class, b, f, changed| {
            if is_lit(egraph, f, &Literal::Bool(false)) {
                eq_false_is_not(egraph, class, b, changed);
            }
        }),
        eq_rule("eq-false-is-not-l", |egraph, class, f, b, changed| {
            if is_lit(egraph, f, &Literal::Bool(false)) {
                eq_false_is_not(egraph, class, b, changed);
            }
        }),
        // `b == true` is `b` itself — a pure union, minting no node.
        eq_rule("eq-true-is-self-r", |egraph, class, b, t, changed| {
            if is_lit(egraph, t, &Literal::Bool(true)) {
                union_classes(egraph, class, b, changed);
            }
        }),
        eq_rule("eq-true-is-self-l", |egraph, class, t, b, changed| {
            if is_lit(egraph, t, &Literal::Bool(true)) {
                union_classes(egraph, class, b, changed);
            }
        }),
        // The boolean decompositions (and-true, or-false, not-true) live in the
        // fused `ite-reduce` pass — they are `Ite`-bucket shapes conditioned on
        // the class's proven boolean, exactly what its applier already inspects.
    ]);
    // Disequality reasoning over disproven `==` classes — standalone rules that
    // share the `Eq` bucket + the `Known(false)` gate.
    rules.push(eq_rule("eq-false-mirror", eq_false_mirror));
    rules.push(bucket_rule(
        "contra-congruence",
        EqBucketSearcher,
        ContraCongruenceApplier { memo: Memo::new() },
    ));
    rules.push(bucket_rule(
        "distinguishing-observation",
        EqBucketSearcher,
        DistinguishingObsApplier { memo: Memo::new() },
    ));
    rules.extend(disequality_unit_prop_rules());
    rules.extend(lt_asymmetry_rules());
    rules
}

/// Asymmetry of the strict orders: `a < b` proven true refutes `b < a`.
///
/// This is the one order fact the rule set needs to take a *strict* inequality
/// to the *non-strict* one a side condition asks for. An assumed `p > none`
/// lowers to `0/1 <r p` (`translate::pure_exp`, `B::Gt` swaps the operands), and
/// the non-negativity obligation on a slot op is `not (p <r 0/1)`, i.e. the
/// mirror class pinned false — exactly what this supplies.
///
/// **Lookup-only**: the mirror node is *found*, never minted. Minting it would
/// add a node per `<` in the program whether or not anything asks about the
/// reverse direction; a lookup fires only when the goal (or another assumption)
/// has already put the mirror in the graph, which is the only case where the
/// derived `false` can be read back out.
fn lt_asymmetry_rules() -> Vec<Rule> {
    [BinOp::LtI, BinOp::LtR]
        .into_iter()
        .map(|op| {
            let name = match op {
                BinOp::LtI => "lt-asymmetry-int",
                _ => "lt-asymmetry-real",
            };
            queue_rule(
                name,
                vec![Discriminant::Binary(op)],
                false,
                move |egraph: &mut EGraph<Symbolic, ConstFold>,
                      class,
                      node: &Symbolic,
                      changed: &mut Vec<Id>| {
                    lt_asymmetry(egraph, op, class, node, changed)
                },
            )
        })
        .collect()
}

/// One `a < b` node of `class`. It is either side of the asymmetry, so both
/// directions are checked here: `a < b` proven true refutes its mirror if the
/// mirror is in the graph, and a mirror `b < a` proven true refutes `a < b`. The
/// second covers a mirror minted after the proven node was last looked at.
fn lt_asymmetry(
    egraph: &mut EGraph<Symbolic, ConstFold>,
    op: BinOp,
    class: Id,
    node: &Symbolic,
    changed: &mut Vec<Id>,
) {
    let Symbolic::Binary(o, [a, b]) = node else {
        return;
    };
    if *o != op {
        return;
    }
    let Some(mirror) = egraph.lookup(Symbolic::Binary(op, [*b, *a])) else {
        return;
    };
    if known_bool(egraph, class) == Some(true) {
        union_lit(egraph, mirror, Literal::Bool(false), changed);
    } else if known_bool(egraph, mirror) == Some(true) {
        union_lit(egraph, class, Literal::Bool(false), changed);
    }
}
