//! Permission amounts: arithmetic over [`ChunkPerm`] and the proofs about it (sufficient, positive, write).

use crate::verify::egraph::{Id, Node};
use crate::verify::heap::cond::{Lit, meet, negate_cube};
use crate::verify::{
    context::{Effort, VerifyContext},
    heap::{ChunkPerm, Shape},
    lang::Symbolic,
};
use crate::vmir::{BinOp, Bound, Literal, Polarity};

/// [`perm_add`], but a leaf whose sum mentions a `wildcard` becomes a **fresh
/// share carrying facts** instead of an `AddR` node.
///
/// The e-graph has no real-order arithmetic, so an `AddR` over a wildcard is an
/// opaque leaf: `0 < 1/2 + w` is underivable even though `0 < w` was assumed at
/// mint, and so is `1/2 < 1/2 + w`. Building the node and then bolting facts onto
/// it means restating those facts over a tree that keeps getting deeper. Building
/// a fresh `s` instead states the same thing once, at any depth:
///
/// - `0 < s` — free, from [`VerifyContext::fresh_wildcard`]'s mint-time assumption;
/// - `x < s` for each summand `x` whose **other** summand is positive.
///
/// That second fact is what the `AddR` never gave: it makes `perm(x.f) > 1/2`
/// provable after inhaling a wildcard onto `1/2`, and — meeting the bound axiom's
/// `not (b <r leaf)` in [`assume_location_axioms`] — makes `inhale write; inhale
/// wildcard` inconsistent, which is Silicon's verdict on that state.
///
/// Silicon materializes the same sums we do and leans on Z3's linear real
/// arithmetic (`PermPlus` → `mkAdd`); it has no wildcard case for `+` at all. What
/// it *does* do is throw a wildcard's magnitude away under `*`
/// (`WildcardSimplifyingPermTimes`: `w * q` with `q` a positive literal collapses
/// to `w`), which is the same observation from the other side — a wildcard carries
/// no magnitude, only a sign.
///
/// # Per leaf, not per tree
///
/// Both tests are made on the **leaf**, after [`perm_add`]'s distribution over the
/// operands' `Select`s has already split the guard arms apart:
///
/// - **`contains_wildcard`** — a concrete leaf keeps its `AddR`, which const-folds
///   (`1/2 + 0` is `1/2`, not an opaque symbol). Replacing those would *lose*
///   information, so the arm where a gated wildcard chunk is absent — a literal
///   `0` leaf — is untouched.
/// - **[`perm_known_positive`]** — a fresh share may only be minted where the sum
///   really is positive. A conditionally-present wildcard (`ite(g, w, 0)`) is not
///   positive, so a leaf with no positive summand keeps its `AddR` and states
///   nothing, which is the truth.
///
/// Both facts are **ungated**: [`perm_known_positive`] is a structural,
/// path-independent judgement, so `x < x + y` with `y` positive holds on every
/// path. The arm-dependence lives entirely in *which leaf* — which the per-leaf
/// positivity test already decides — not in whether the leaf's fact holds. This is
/// why no pc/guard cube is threaded here, unlike the bound axiom.
pub(in crate::verify::heap) fn perm_add_wildcard(
    ctx: &mut VerifyContext<'_>,
    a: &ChunkPerm,
    b: &ChunkPerm,
) -> ChunkPerm {
    match (a.shape(), b.shape()) {
        // Nothing to add: the other summand is the sum.
        (Shape::Zero, _) => b.clone(),
        (_, Shape::Zero) => a.clone(),
        (Shape::Leaf { id: x, wild: wx }, Shape::Leaf { id: y, wild: wy }) => {
            let wild = wx || wy;
            let (xpos, ypos) = (perm_known_positive(ctx, x), perm_known_positive(ctx, y));
            if !wild || !(xpos || ypos) {
                return ChunkPerm::Leaf {
                    id: ctx.add(Symbolic::Binary(BinOp::AddR, [x, y])),
                    wild,
                };
            }
            // `0 < s` comes with the mint.
            let s = ctx.fresh_wildcard();
            // `x < x + y` needs *y* strictly positive, and vice versa. The other
            // summand's non-negativity is the chunk-permission invariant, not a
            // proof: every permission reaching a chunk has passed `Combine`'s
            // `perm ≥ 0`, or — for the wildcard-bearing perms that skip it
            // (a [`crate::vmir::PermVal`]) — is non-negative by construction.
            let mut facts: Vec<Id> = Vec::new();
            if ypos {
                facts.push(expr!(ctx, { x } < r { s }));
            }
            if xpos {
                facts.push(expr!(ctx, { y } < r { s }));
            }
            ctx.assume_all_guarded(facts, &[]);
            ChunkPerm::wild_leaf(s)
        }
        // Descend on `a` (this arm also covers `Branch`/`Branch`).
        (Shape::Branch { cond, then, els }, _) => {
            let ot = ChunkPerm::restrict(ctx, cond, b.clone(), true);
            let oe = ChunkPerm::restrict(ctx, cond, b.clone(), false);
            let t = perm_add_wildcard(ctx, &then, &ot);
            let e = perm_add_wildcard(ctx, &els, &oe);
            ChunkPerm::select(ctx, cond, t, e)
        }
        (_, Shape::Branch { cond, then, els }) => {
            let ot = ChunkPerm::restrict(ctx, cond, a.clone(), true);
            let oe = ChunkPerm::restrict(ctx, cond, a.clone(), false);
            let t = perm_add_wildcard(ctx, &ot, &then);
            let e = perm_add_wildcard(ctx, &oe, &els);
            ChunkPerm::select(ctx, cond, t, e)
        }
    }
}

/// Syntactic `0 < t`, decided by structure alone — no prover call, no saturation.
///
/// A wildcard is positive by its mint-time assumption; a real literal by its
/// value; a sum by one positive and one non-negative summand; a product by two
/// positive factors; an `ite` when **both** arms are. `SubR` is deliberately
/// absent: a remainder `held − w` is positive only under the pc that assumed it,
/// which is a fact about a path, not about the term.
///
/// The visited set only breaks cycles — ids are removed on the way out, so a
/// shared subterm is not poisoned by an in-progress ancestor.
fn perm_known_positive(ctx: &VerifyContext<'_>, id: Id) -> bool {
    perm_sign(ctx, id, true, &mut crate::dhash::HashSet::default())
}

/// Whether `0 < id` is already a **proven** fact in the graph, by pure lookup: the
/// `<r` node must exist and its class be the `true` class. Both are true for a
/// freshly minted share, whose positivity is unioned into `true` at the mint.
///
/// Deliberately not a `prove_under_pc`: this runs inside [`perm_sign`], a structural
/// path-independent judgement on the *term*, and a probe there would put a prover
/// call under every leaf of every merge.
fn positivity_known(ctx: &VerifyContext<'_>, id: Id) -> bool {
    let zero = num::BigRational::from(num::BigInt::from(0));
    let Some(z) = ctx.egraph.lookup(&Symbolic::Lit(Literal::Real(zero))) else {
        return false;
    };
    let Some(lt) = ctx.egraph.lookup(&Symbolic::Binary(BinOp::LtR, [z, id])) else {
        return false;
    };
    ctx.egraph.truth(lt) == Some(true)
}

/// `strict`: `0 < t`. Otherwise `0 ≤ t`, which additionally admits `0` itself and
/// a sum/product/`ite` of non-negatives.
fn perm_sign(
    ctx: &VerifyContext<'_>,
    id: Id,
    strict: bool,
    seen: &mut crate::dhash::HashSet<(Id, bool)>,
) -> bool {
    let id = ctx.egraph.find(id);
    if !seen.insert((id, strict)) {
        return false;
    }
    // A known literal settles the class outright, whatever nodes it holds.
    let out = match ctx.egraph.known(id) {
        Some(Literal::Real(r)) => {
            let zero = num::BigRational::from(num::BigInt::from(0));
            if strict { r > zero } else { r >= zero }
        }
        // A standing positivity fact settles it too, without inspecting nodes: a
        // wildcard is minted with `0 < w` unioned into `true`, and so is every fresh
        // share `perm_add_wildcard` hands back. Reading the fact rather than
        // recognising the `Wildcard` node keeps this true of any leaf the graph
        // happens to know is positive, and is what lets the node itself go away.
        // A pure `lookup` — no node is added, so asking never grows the graph.
        _ if strict && positivity_known(ctx, id) => true,
        // Any node witnessing the sign settles it: all nodes of a class are equal.
        _ => ctx.egraph.members(id).any(|n| match n {
            Node::Ite([_, t, e]) => {
                perm_sign(ctx, t, strict, seen) && perm_sign(ctx, e, strict, seen)
            }
            Node::Bin(BinOp::AddR, [x, y]) => {
                if strict {
                    (perm_sign(ctx, x, true, seen) && perm_sign(ctx, y, false, seen))
                        || (perm_sign(ctx, y, true, seen) && perm_sign(ctx, x, false, seen))
                } else {
                    perm_sign(ctx, x, false, seen) && perm_sign(ctx, y, false, seen)
                }
            }
            Node::Bin(BinOp::MulR, [x, y]) => {
                perm_sign(ctx, x, strict, seen) && perm_sign(ctx, y, strict, seen)
            }
            _ => false,
        }),
    };
    seen.remove(&(id, strict));
    out
}

/// The permission **held** at a location, which every proof here is about: the
/// sum of the amounts of the chunks that may occupy it, one addend each. Not distributed into one tree with
/// [`perm_add`], whose leaves are the product of the addends' arms: n chunks
/// behind unrelated gates give 2^n. [`prove_perm_leaves`] walks the list instead.
#[derive(Debug)]
pub(in crate::verify::heap) struct PermSum(pub(in crate::verify::heap) Vec<ChunkPerm>);

impl PermSum {
    /// What a single holder holds: the sum of one addend.
    pub(in crate::verify::heap) fn of(perm: &ChunkPerm) -> Self {
        PermSum(vec![perm.clone()])
    }

    /// The sum as one term, linear in the size of the addends.
    pub(in crate::verify::heap) fn to_id(&self, ctx: &mut VerifyContext<'_>) -> Id {
        sum_id(ctx, None, &self.0)
    }
}

fn add_amount(ctx: &mut VerifyContext<'_>, sum: Option<Id>, amount: Id) -> Id {
    match sum {
        Some(x) => ctx.add(Symbolic::Binary(BinOp::AddR, [x, amount])),
        None => amount,
    }
}

fn sum_id(ctx: &mut VerifyContext<'_>, mut sum: Option<Id>, addends: &[ChunkPerm]) -> Id {
    for p in addends {
        let amount = p.to_id(ctx);
        sum = Some(add_amount(ctx, sum, amount));
    }
    sum.unwrap_or_else(|| expr!(ctx, 0 / 1))
}

/// What [`prove_perm_leaves`] asks of a path: `ok(ctx, amount, pc, complete)`.
type PathAsk<'a> = dyn Fn(&mut VerifyContext<'_>, Id, &[Lit], bool) -> bool + 'a;

/// Check the sum of the held permissions, closing paths early when a
/// prefix suffices. Keep the remaining sum symbolic if more than one
/// path would need it.
/// `ok` must be **monotone** in the amount. Every addend is non-negative, so a
/// path whose addends so far already satisfy it is closed there, whatever the
/// rest contribute. A partial sum uses `complete = false`. A full sum uses
/// `complete = true` and can cover several paths in one symbolic check.
fn prove_perm_leaves(
    ctx: &mut VerifyContext<'_>,
    held: &PermSum,
    pc: &[Lit],
    ok: &PathAsk<'_>,
) -> bool {
    walk_sum(ctx, &held.0, None, pc, ok)
}

/// [`prove_perm_leaves`] with the addends still to come, and `sum` what the path
/// holds so far (`None`: nothing).
fn walk_sum(
    ctx: &mut VerifyContext<'_>,
    addends: &[ChunkPerm],
    sum: Option<Id>,
    pc: &[Lit],
    ok: &PathAsk<'_>,
) -> bool {
    let Some((first, rest)) = addends.split_first() else {
        let sum = sum.unwrap_or_else(|| expr!(ctx, 0 / 1));
        return ok(ctx, sum, pc, true);
    };
    let last = rest.is_empty();
    let mut cases = Vec::new();
    addend_cases(ctx, first, pc, last, &mut cases);
    // A holder can often cover the demand by itself. Continue down the
    // one remaining path (usually the closed gate). If several paths need
    // the suffix, keep their choices symbolic instead of visiting that
    // suffix once per combination of guards.
    let mut pending = None;
    for (arm, amount) in cases {
        let added = amount.map(|a| add_amount(ctx, sum, a));
        let partial = added.or(sum);
        if last {
            let total = partial.unwrap_or_else(|| expr!(ctx, 0 / 1));
            if !ok(ctx, total, &arm, true) {
                return false;
            }
        } else if !added.is_some_and(|p| ok(ctx, p, &arm, false)) {
            if pending.is_some() {
                let total = sum_id(ctx, sum, addends);
                return ok(ctx, total, pc, true);
            }
            pending = Some((arm, partial));
        }
    }
    pending.is_none_or(|(arm, partial)| walk_sum(ctx, rest, partial, &arm, ok))
}

/// What one addend can contribute under `pc`: each amount (`None`: nothing) with
/// the pc it does so under. An arm whose literal the pc already refutes (same
/// e-class, opposite polarity, see `cond::meet`) is never reached and is no case.
///
/// Every way for a gate to be shut contributes the same nothing. Unless this is the
/// `last` addend they are one case, under the negated cube: one case per literal
/// would walk the addends to come once for each, the product again.
fn addend_cases(
    ctx: &mut VerifyContext<'_>,
    addend: &ChunkPerm,
    pc: &[Lit],
    last: bool,
    cases: &mut Vec<(Vec<Lit>, Option<Id>)>,
) {
    if let ChunkPerm::Gate { when, then } = addend
        && !last
    {
        let Some(open) = meet(ctx, pc, when) else {
            return cases.push((pc.to_vec(), None));
        };
        addend_cases(ctx, then, &open, last, cases);
        // Shut, unless the pc already says it is open.
        if !when.entailed_by(ctx, pc) {
            let shut = negate_cube(ctx, when);
            cases.extend(meet(ctx, pc, &[shut]).map(|pc| (pc, None)));
        }
        return;
    }
    match addend.shape() {
        Shape::Branch { cond, then, els } => {
            for (arm, pol) in [(then, Polarity::Positive), (els, Polarity::Negative)] {
                if let Some(pc) = meet(ctx, pc, &[(cond, pol)]) {
                    addend_cases(ctx, &arm, &pc, last, cases);
                }
            }
        }
        Shape::Leaf { id, .. } if !addend.is_zero(ctx) => cases.push((pc.to_vec(), Some(id))),
        Shape::Zero | Shape::Leaf { .. } => cases.push((pc.to_vec(), None)),
    }
}

/// How to ask about a path's amount that is not settled outright. A partial sum
/// that falls short is asked again once complete, so it is not worth the program's
/// quantifiers, and a literal one is not asked at all (`None`).
fn path_effort(
    ctx: &VerifyContext<'_>,
    amount: Id,
    complete: bool,
    effort: Effort,
) -> Option<Effort> {
    match effort {
        _ if !complete && known_real(ctx, amount).is_some() => None,
        Effort::Obligation if !complete => Some(Effort::QuantifierFree),
        _ => Some(effort),
    }
}

/// The folded rational value of an e-class, if known — used by the per-leaf
/// fast paths to decide a comparison against a literal WITHOUT a prove_under_pc.
pub(super) fn known_real(ctx: &VerifyContext<'_>, id: Id) -> Option<num::BigRational> {
    match ctx.egraph.known(id) {
        Some(Literal::Real(r)) => Some(r),
        _ => None,
    }
}

/// Prove `held ≥ needed` from a sufficient prefix when possible.
/// If several branches need the remaining sum, check it symbolically.
pub(in crate::verify::heap) fn prove_sufficient(
    ctx: &mut VerifyContext<'_>,
    held: &PermSum,
    needed: Id,
    pc_lits: &[(Id, Polarity)],
    effort: Effort,
) -> bool {
    prove_perm_leaves(ctx, held, pc_lits, &|ctx, h, pc, complete| {
        // Literals settle it outright, also for a partial sum.
        if let (Some(hr), Some(nr)) = (known_real(ctx, h), known_real(ctx, needed))
            && hr >= nr
        {
            return true;
        }
        path_effort(ctx, h, complete, effort)
            .is_some_and(|e| sufficient_leaf(ctx, h, needed, pc, &mut Vec::new(), e))
    })
}

/// What a `wildcard` in a demand asks for (see [`prove_sufficient_aligned`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in crate::verify::heap) enum WildcardAsks {
    /// The amount it stands for, like any other: what a take removes, or what a
    /// held set holds.
    ItsAmount,
    /// *Some* share, so what is held there must be positive: what a frame demands.
    /// Nothing is taken, so the amount itself needs no bound.
    AnyShare,
}

/// `held ≥ needed` descending the **demand's** branch structure as well as the
/// held one — the dual of [`prove_perm_leaves`], which splits only what the heap
/// holds.
///
/// A gated `acc` is why this exists. `predicate q(b, x) { b ==> acc(x.f) }` demands
/// `b ? 1/1 : 0` of a chunk holding a flat `1/1`, and proving
/// `not (1/1 < ite(b, 1/1, 0))` outright needs `b` decided up front.
/// [`sufficient_leaf`] has a case-split fallback for exactly that shape, but it
/// splits the *held* amount, and here the held side is the flat one. Splitting the
/// demand instead asks `1/1 ≥ 1/1` under `b` and `1/1 ≥ 0` under `¬b`, both trivial.
/// For an enum predicate — one gated slot per variant — each slot is discharged
/// under its own discriminant test.
///
/// Zero arms cost nothing: a demand leaf that const-folds to `0` is discharged
/// without a probe, so an N-variant enum pays for the one live arm rather than two
/// probes per dead one. That is what keeps pushing demand literals onto the pc from
/// multiplying with the arms it introduces.
pub(in crate::verify::heap) fn prove_sufficient_aligned(
    ctx: &mut VerifyContext<'_>,
    held: &PermSum,
    needed: &ChunkPerm,
    wildcard: WildcardAsks,
    pc_lits: &[(Id, Polarity)],
    effort: Effort,
) -> bool {
    match needed.shape() {
        // Nothing demanded on this arm: every held amount is ≥ 0.
        Shape::Zero => true,
        Shape::Leaf { wild: true, .. } if wildcard == WildcardAsks::AnyShare => {
            prove_perm_positive(
                ctx,
                held,
                pc_lits,
                effort,
                crate::verify::origin::Obligation::PermPositive,
            )
        }
        Shape::Leaf { id, .. } => {
            let zero = num::BigRational::from(num::BigInt::from(0));
            known_real(ctx, id).is_some_and(|n| n <= zero)
                || prove_sufficient(ctx, held, id, pc_lits, effort)
        }
        // The demand's own branch, taken both ways: `held ≥ needed` follows by case
        // analysis. The literal in the pc decides the held branches on the same
        // condition class ([`prove_perm_leaves`]).
        Shape::Branch { cond, then, els } => {
            [(then, Polarity::Positive), (els, Polarity::Negative)]
                .iter()
                .all(|(arm, pol)| {
                    meet(ctx, pc_lits, &[(cond, *pol)]).is_none_or(|pc| {
                        prove_sufficient_aligned(ctx, held, arm, wildcard, &pc, effort)
                    })
                })
        }
    }
}

/// `held ≥ needed` for one `ChunkPerm` leaf, falling back to a **case split on an
/// `ite`-shaped amount** when the flat prove fails.
///
/// [`prove_perm_leaves`] already splits the `Select` structure a *join* builds,
/// but an amount minted by unfolding a **conditional footprint** carries its
/// branch inside the graph instead: `p_Shape`'s body gives `p_Shape_1_owned`
/// the amount `ite(discr == cons(1), 1/1, 0)`. Asking `¬(that < 1/1)` outright
/// needs the condition decided up front. Splitting asks it per arm instead —
/// `1/1 ≥ 1/1` under the condition, and `0 ≥ 1/1` under its negation, the
/// second discharged exactly when assuming the negation **refutes itself**.
///
/// That is the same step [`VerifyContext::prove_by_ite_decomposition`] makes for
/// boolean goals, and the same one a branch-splitting verifier gets for free by
/// evaluating the ternary per branch. It is a fallback, not the first move: the
/// flat prove closes the overwhelming majority of leaves, and only the ones it
/// cannot are worth two extra probes.
///
/// Where a split is available the flat prove is only the first try, so it runs
/// as an [`Effort::Probe`]; Z3 gets the flat goal last, and only when the split
/// failed too. Without a split the flat prove is the whole question and runs at
/// the caller's `effort`.
///
/// `seen` is the classes already split on this path — an `ite` arm can be its own
/// class in a cyclic e-graph, and re-splitting it would not terminate.
fn sufficient_leaf(
    ctx: &mut VerifyContext<'_>,
    h: Id,
    needed: Id,
    pc: &[(Id, Polarity)],
    seen: &mut Vec<Id>,
    effort: Effort,
) -> bool {
    // Fast path: two known literals that already satisfy `h ≥ needed` need
    // no prove (the give-back `1/1 ≥ 1/1` case — the vast majority of leaves).
    // A literal that FAILS may still be a dead branch (`0 ≥ 1` on an
    // infeasible arm), so it falls through to the pc-aware prove.
    if let (Some(hr), Some(nr)) = (known_real(ctx, h), known_real(ctx, needed)) {
        if hr >= nr {
            return true;
        }
    }
    // `held >= needed`, i.e. not (held < needed).
    let goal = expr!(ctx, not({ h } < r { needed }));
    let cls = ctx.egraph.find(h);
    // Only a **gate** is worth splitting: an `ite` whose two arms are constant
    // amounts, which is the shape a conditional footprint mints (`c ? 1/1 : 0`).
    // Every other `ite` in an amount's class is give-back residue — a perm tower
    // over addresses and merge conditions — where the split has nothing to decide
    // and each arm drags in another two probes. Restricting to the gate is what
    // keeps this a fallback rather than a search.
    let ites: Vec<[Id; 3]> = ctx
        .egraph
        .ites(cls)
        .into_iter()
        .filter(|[_, t, e]| known_real(ctx, *t).is_some() && known_real(ctx, *e).is_some())
        .collect();
    if ites.is_empty() || seen.contains(&cls) {
        return ctx.prove_under_pc(
            goal,
            pc,
            effort,
            crate::verify::origin::Obligation::PermSufficient,
        );
    }
    if ctx.prove_under_pc(
        goal,
        pc,
        Effort::Probe,
        crate::verify::origin::Obligation::PermSufficient,
    ) {
        return true;
    }
    seen.push(cls);
    // A class routinely holds several `ite` nodes (every join that produced this
    // amount left one); any of them is a valid split, so try them in turn.
    let proved = ites.into_iter().any(|[c, t, e]| {
        let mut pc_t = pc.to_vec();
        pc_t.push((c, Polarity::Positive));
        let mut pc_e = pc.to_vec();
        pc_e.push((c, Polarity::Negative));
        sufficient_leaf(ctx, t, needed, &pc_t, seen, effort)
            && sufficient_leaf(ctx, e, needed, &pc_e, seen, effort)
    });
    seen.pop();
    proved
        || (effort == Effort::Obligation
            && ctx.prove_under_pc(
                goal,
                pc,
                effort,
                crate::verify::origin::Obligation::PermSufficient,
            ))
}

/// `0 < held` over a structured `held`, per leaf. Each leaf's query is
/// attributed to `obligation` (`verify::origin`).
pub(in crate::verify::heap) fn prove_perm_positive(
    ctx: &mut VerifyContext<'_>,
    held: &PermSum,
    pc_lits: &[(Id, Polarity)],
    effort: Effort,
    obligation: crate::verify::origin::Obligation,
) -> bool {
    prove_perm_leaves(ctx, held, pc_lits, &|ctx, h, pc, complete| {
        if let Some(hr) = known_real(ctx, h) {
            if hr > num::BigRational::from(num::BigInt::from(0)) {
                return true;
            }
        }
        // A leaf positive by its structure alone: a wildcard (or a share with a
        // standing `0 < s`) scaled by a positive literal, a sum with a positive
        // summand, ... The e-graph has no real-order arithmetic, so `0 < w * 1/2`
        // is underivable by saturation however long it runs; without this the
        // leaf fell through to Z3, whose first query in a unit pays for
        // translating the whole graph. Path-independent, so it holds under `pc`.
        if perm_known_positive(ctx, h) {
            crate::verify::stats::bump(|s| s.prove_perm_positive_structural += 1);
            return true;
        }
        let zero = expr!(ctx, 0 / 1);
        let goal = expr!(ctx, { zero } < r { h });
        path_effort(ctx, h, complete, effort)
            .is_some_and(|e| ctx.prove_under_pc(goal, pc, e, obligation))
    })
}

/// `¬(held < cap)` (full/write permission) over a structured `held`, per leaf.
/// The threshold is the location's own permission cap, not a hardcoded `1/1`:
/// writing needs *all* the permission a cell can carry. A field's cap is `1/1`,
/// so this is the usual obligation; an `Unbounded` location (a predicate) has no
/// full amount to hold, so the write is never provable.
pub(in crate::verify::heap) fn prove_perm_write(
    ctx: &mut VerifyContext<'_>,
    held: &PermSum,
    bound: &Bound,
    pc_lits: &[(Id, Polarity)],
    effort: Effort,
) -> bool {
    let Bound::Bounded(cap) = bound else {
        return false;
    };
    let cap = cap.clone();
    prove_perm_leaves(ctx, held, pc_lits, &|ctx, h, pc, complete| {
        if let Some(hr) = known_real(ctx, h) {
            if hr >= cap {
                return true;
            }
        }
        let write = ctx.add(Symbolic::Lit(Literal::Real(cap.clone())));
        // Write permission at this leaf: not (held < cap).
        let goal = expr!(ctx, not({ h } < r { write }));
        path_effort(ctx, h, complete, effort).is_some_and(|e| {
            ctx.prove_under_pc(goal, pc, e, crate::verify::origin::Obligation::PermWrite)
        })
    })
}

/// The structural **sum** of two permission trees, distributing `AddR` over
/// `Select` so the branch structure survives into the result instead of being
/// flattened into an `ite` in the graph.
///
/// That survival is the whole point: a merged chunk's amount is what
/// [`prove_sufficient`] then discharges **per leaf**, with each branch literal
/// pushed into the pc.
///
/// Descending into one side restricts the other to the same arm
/// ([`ChunkPerm::restrict`], `ite`-idempotence), so two trees branching on one
/// condition class yield a single `Select` layer rather than two. The result's
/// conditions are exactly the union of the operands' — no condition is invented,
/// so no split is either. The leaf count is the product of the operands' on
/// unrelated conditions, so a sum over many chunks stays a [`PermSum`].
pub(in crate::verify::heap) fn perm_add(
    ctx: &mut VerifyContext<'_>,
    a: &ChunkPerm,
    b: &ChunkPerm,
) -> ChunkPerm {
    match (a.shape(), b.shape()) {
        // Nothing to add: the other summand is the sum.
        (Shape::Zero, _) => b.clone(),
        (_, Shape::Zero) => a.clone(),
        (Shape::Leaf { id: x, wild: wx }, Shape::Leaf { id: y, wild: wy }) => ChunkPerm::Leaf {
            id: ctx.add(Symbolic::Binary(BinOp::AddR, [x, y])),
            wild: wx || wy,
        },
        // Descend on `a` (this arm also covers `Branch`/`Branch`).
        (Shape::Branch { cond, then, els }, _) => {
            let ot = ChunkPerm::restrict(ctx, cond, b.clone(), true);
            let oe = ChunkPerm::restrict(ctx, cond, b.clone(), false);
            let t = perm_add(ctx, &then, &ot);
            let e = perm_add(ctx, &els, &oe);
            ChunkPerm::select(ctx, cond, t, e)
        }
        (_, Shape::Branch { cond, then, els }) => {
            let ot = ChunkPerm::restrict(ctx, cond, a.clone(), true);
            let oe = ChunkPerm::restrict(ctx, cond, a.clone(), false);
            let t = perm_add(ctx, &ot, &then);
            let e = perm_add(ctx, &oe, &els);
            ChunkPerm::select(ctx, cond, t, e)
        }
    }
}

/// `held − needed`, kept structural (leaves get `SubR`, the tree stays a
/// `Select` via the smart constructor so it never materializes as an `ite`).
pub(in crate::verify::heap) fn perm_sub(
    ctx: &mut VerifyContext<'_>,
    held: &ChunkPerm,
    needed: Id,
) -> ChunkPerm {
    match held.shape() {
        // Taken from nothing: what is left is `0 - needed`, which is `0` exactly
        // where nothing was needed.
        Shape::Zero => {
            let zero = expr!(ctx, 0 / 1);
            ChunkPerm::leaf(ctx.add(Symbolic::Binary(BinOp::SubR, [zero, needed])))
        }
        // The demand is concrete on this path (a wildcard demand goes to
        // `debit_wildcard`), so the remainder's provenance is the held side's.
        Shape::Leaf { id, wild } => ChunkPerm::Leaf {
            id: ctx.add(Symbolic::Binary(BinOp::SubR, [id, needed])),
            wild,
        },
        Shape::Branch { cond, then, els } => {
            let t = perm_sub(ctx, &then, needed);
            let e = perm_sub(ctx, &els, needed);
            ChunkPerm::select(ctx, cond, t, e)
        }
    }
}

/// [`perm_sub`], but descending the **demand's** branch structure as well as the
/// held one, so arms that agree on a condition cancel per branch instead of leaving
/// the whole demand inside every leaf.
///
/// A guarded consume is the case that matters. [`perm_sub`] pushes the flat demand
/// into each held leaf, so exhaling `c ? 1/1 : 0` from `1/1` gives
/// `1/1 - (c ? 1/1 : 0/1)` — correct, but opaque: nothing const-folds, and
/// [`perm_all_zero`] cannot see that the chunk is emptied under `c`. Aligning the
/// arms gives `c ? (1/1 - 1/1) : (1/1 - 0/1)`, whose leaves fold to `c ? 0 : 1/1`.
///
/// Split a flat holding or align matching guards. With independent
/// guards, splitting again would duplicate the entire holding at each
/// debit. Keep the demand as one symbolic term in that case.
pub(in crate::verify::heap) fn perm_sub_aligned(
    ctx: &mut VerifyContext<'_>,
    held: &ChunkPerm,
    needed: &ChunkPerm,
) -> ChunkPerm {
    match needed.shape() {
        // Nothing demanded on this arm: the held amount is untouched.
        Shape::Zero => held.clone(),
        // Demand is flat: nothing to align against, so this is `perm_sub`.
        Shape::Leaf { id: n, .. } => perm_sub(ctx, held, n),
        Shape::Branch { cond, then, els } => {
            if let Shape::Branch { cond: other, .. } = held.shape()
                && ctx.egraph.find(cond) != ctx.egraph.find(other)
            {
                let amount = needed.to_id(ctx);
                return perm_sub(ctx, held, amount);
            }
            let ht = ChunkPerm::restrict(ctx, cond, held.clone(), true);
            let he = ChunkPerm::restrict(ctx, cond, held.clone(), false);
            let t = perm_sub_aligned(ctx, &ht, &then);
            let e = perm_sub_aligned(ctx, &he, &els);
            ChunkPerm::select(ctx, cond, t, e)
        }
    }
}

/// Whether every leaf of `perm` const-folds to `0` (the chunk is emptied on
/// every branch, so it can be dropped). Const-fold only, no `Select` in the graph.
pub(in crate::verify::heap) fn perm_all_zero(ctx: &VerifyContext<'_>, perm: &ChunkPerm) -> bool {
    match perm {
        ChunkPerm::Zero | ChunkPerm::Leaf { .. } => perm.is_zero(ctx),
        // A gate is zero off its cube, so it is all zero exactly when its body is.
        ChunkPerm::Gate { then, .. } => perm_all_zero(ctx, then),
        ChunkPerm::Select { then, els, .. } => perm_all_zero(ctx, then) && perm_all_zero(ctx, els),
    }
}

/// A permission held at some address (the caller's summary, see
/// `perm_total_at` in `declaration.rs`), as a term — what `perm(loc)` evaluates
/// to.
///
/// This is the one place the Σ-ite summary is materialized **eagerly**, because it
/// is the one place the user asked for the permission *value* rather than for a
/// consume to succeed. Heap operations reach for the summary only as a fallback
/// ([`heap_subtract`]), matching Silicon's split between greedy chunk
/// matching and `--exhaleMode=1`.
pub(in crate::verify::heap) fn perm_value(ctx: &mut VerifyContext<'_>, total: &PermSum) -> Id {
    // `perm(loc)` is asked for as a *value*, so the branch structure has to be
    // materialized here — the one place it is.
    let id = total.to_id(ctx);
    // Flattening loses what the tree made obvious. `perm(x.f)` after a gated
    // wildcard exhale is `ite(c, r, 1/1)`: positive on both arms, but deciding that
    // from the flat term needs a case split the prover will not make for a `<r`
    // goal. [`perm_known_positive`] reads it off each path, so state the fact here,
    // once, where the value is built. The fact is unconditional, so it may rest on no
    // path condition: the walk starts from none, and that every addend is non-negative
    // (which it stops early on) is read off the structure too.
    if perm_sign(ctx, id, false, &mut crate::dhash::HashSet::default())
        && prove_perm_leaves(ctx, total, &[], &|ctx, h, _, _| perm_known_positive(ctx, h))
    {
        let pos = expr!(ctx, (0 / 1) < r { id });
        let t = expr!(ctx, true);
        ctx.union(pos, t);
    }
    id
}
