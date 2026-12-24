//! Permission amounts: arithmetic over [`ChunkPerm`] and the proofs about it (sufficient, positive, write).

use crate::dhash::HashMap;
use crate::verify::egraph::{Id, Node};
use crate::verify::heap::cond::{Lit, contains, meet, negate_cube};
use crate::verify::{
    context::{Effort, VerifyContext},
    heap::{ChunkPerm, Shape},
    lang::Symbolic,
};
use crate::vmir::{BinOp, Bound, Literal, Polarity};
use num::Signed;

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
///
/// # Wildcards
///
/// A leaf whose sum mentions a `wildcard` becomes a **fresh share carrying
/// facts** instead of an `AddR` node.
///
/// The e-graph has no real-order arithmetic, so an `AddR` over a wildcard is an
/// opaque leaf: `0 < 1/2 + w` is underivable even though `0 < w` was assumed at
/// mint, and so is `1/2 < 1/2 + w`. Building the node and then bolting facts onto
/// it means restating those facts over a tree that keeps getting deeper. Building
/// a fresh `s` instead states them once, at any depth:
///
/// - `0 < s` — free, from [`VerifyContext::fresh_wildcard`]'s mint-time assumption;
/// - `x < s` for each summand `x` whose **other** summand is positive.
///
/// That second fact is what the `AddR` never gave: it makes `perm(x.f) > 1/2`
/// provable after inhaling a wildcard onto `1/2`, and — meeting the bound
/// `not (b <r leaf)` of `assume_room_for` — makes `inhale write; inhale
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
/// Both tests are made on the **leaf**, after the distribution over the operands'
/// `Select`s has already split the guard arms apart:
///
/// - **`wild`** — a concrete leaf keeps its `AddR`, which const-folds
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
pub(in crate::verify::heap) fn perm_add(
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
            // Only a sum with a wildcard asks for the signs.
            let xpos = wild && perm_known_positive(ctx, x);
            let ypos = wild && perm_known_positive(ctx, y);
            if !(xpos || ypos) {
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

/// Syntactic `0 < t`, decided by structure alone — no prover call, no saturation.
///
/// A wildcard is positive by its mint-time assumption; a real literal by its
/// value; a sum by one positive and one non-negative summand; a product by two
/// positive factors; an `ite` when **both** arms are. `SubR` is deliberately
/// absent: a remainder `held − w` is positive only under the pc that assumed it,
/// which is a fact about a path, not about the term.
fn perm_known_positive(ctx: &VerifyContext<'_>, id: Id) -> bool {
    perm_has_sign(ctx, id, true, &[])
}

/// Whether `0 < id` is already a **proven** fact in the graph or a condition of `pc`,
/// by pure lookup: the `<r` node must exist and its class be the `true` class or that
/// of the condition. A freshly minted share has its positivity unioned into `true` at
/// the mint, and `requires q > none` is a condition of what follows in the contract.
///
/// Deliberately not a `prove_under_pc`: this runs inside [`perm_sign`], a structural
/// judgement on the *term*, and a probe there would put a prover call under every leaf
/// of every merge.
fn positivity_known(ctx: &VerifyContext<'_>, id: Id, pc: &[Lit]) -> bool {
    let zero = num::BigRational::from(num::BigInt::from(0));
    let Some(z) = ctx.egraph.lookup(&Symbolic::Lit(Literal::Real(zero))) else {
        return false;
    };
    let Some(lt) = ctx.egraph.lookup(&Symbolic::Binary(BinOp::LtR, [z, id])) else {
        return false;
    };
    ctx.egraph.truth(lt) == Some(true) || contains(ctx, pc, (lt, Polarity::Positive))
}

/// Whether `id` is a positive literal, or stated to be positive ([`positivity_known`]).
fn stated_positive(ctx: &VerifyContext<'_>, id: Id) -> bool {
    known_real(ctx, id).map_or_else(|| positivity_known(ctx, id, &[]), |r| r.is_positive())
}

/// `strict`: `0 < t`. Otherwise `0 ≤ t`, which additionally admits `0` itself and
/// a sum/product/`ite` of non-negatives.
///
/// An e-class can be a subterm of itself. Where [`perm_sign`] meets a sign it is still
/// deciding it answers "not proven", and signs that depend on it may be left unproven
/// for that reason alone. So keep only what is proven and repeat until a pass proves
/// nothing new.
fn perm_has_sign(ctx: &VerifyContext<'_>, id: Id, strict: bool, pc: &[Lit]) -> bool {
    let mut seen = HashMap::default();
    loop {
        let before = seen.len();
        if perm_sign(ctx, id, strict, pc, &mut seen) {
            return true;
        }
        seen.retain(|_, proven| *proven);
        if seen.len() == before {
            return false;
        }
    }
}

/// One pass of [`perm_has_sign`]. `seen` holds its answers (`false` while a sign is
/// being decided), so each sign is decided once, however often the term is shared.
fn perm_sign(
    ctx: &VerifyContext<'_>,
    id: Id,
    strict: bool,
    pc: &[Lit],
    seen: &mut HashMap<(Id, bool), bool>,
) -> bool {
    let id = ctx.egraph.find(id);
    if let Some(&proven) = seen.get(&(id, strict)) {
        return proven;
    }
    seen.insert((id, strict), false);
    // A known literal settles the class outright, whatever nodes it holds.
    let out = match ctx.egraph.known(id) {
        Some(Literal::Real(r)) => {
            let zero = num::BigRational::from(num::BigInt::from(0));
            if strict { r > zero } else { r >= zero }
        }
        // A standing positivity fact settles it too, without inspecting nodes: a
        // wildcard is minted with `0 < w` unioned into `true`, and so is every fresh
        // share `perm_add` hands back. Reading the fact rather than
        // recognising the `Wildcard` node keeps this true of any leaf the graph
        // happens to know is positive, and is what lets the node itself go away.
        // A pure `lookup` — no node is added, so asking never grows the graph.
        _ if positivity_known(ctx, id, pc) => true,
        // Any node witnessing the sign settles it: all nodes of a class are equal.
        _ => ctx.egraph.members(id).any(|n| match n {
            // Only the arm that `pc` can reach. In a function, `q` stands for
            // `0 < q ? wildcard : none`.
            Node::Ite([c, t, e]) => {
                (contains(ctx, pc, (c, Polarity::Negative)) || perm_sign(ctx, t, strict, pc, seen))
                    && (contains(ctx, pc, (c, Polarity::Positive))
                        || perm_sign(ctx, e, strict, pc, seen))
            }
            Node::Bin(BinOp::AddR, [x, y]) => {
                if strict {
                    (perm_sign(ctx, x, true, pc, seen) && perm_sign(ctx, y, false, pc, seen))
                        || (perm_sign(ctx, y, true, pc, seen) && perm_sign(ctx, x, false, pc, seen))
                } else {
                    perm_sign(ctx, x, false, pc, seen) && perm_sign(ctx, y, false, pc, seen)
                }
            }
            Node::Bin(BinOp::MulR, [x, y]) => {
                perm_sign(ctx, x, strict, pc, seen) && perm_sign(ctx, y, strict, pc, seen)
            }
            _ => false,
        }),
    };
    seen.insert((id, strict), out);
    out
}

/// The permission **held** at a location, which every proof here is about: the
/// sum of the amounts of the chunks that may occupy it, one addend each. Not distributed into one tree with
/// [`perm_add`], whose leaves are the product of the addends' arms: n chunks
/// behind unrelated gates give 2^n. [`prove_sum`] goes through the list once instead.
#[derive(Debug)]
pub(in crate::verify::heap) struct PermSum(pub(in crate::verify::heap) Vec<ChunkPerm>);

impl PermSum {
    /// What a single holder holds: the sum of one addend.
    pub(in crate::verify::heap) fn of(perm: &ChunkPerm) -> Self {
        PermSum(vec![perm.clone()])
    }

    /// The sum as one term, linear in the size of the addends.
    pub(in crate::verify::heap) fn to_id(&self, ctx: &mut VerifyContext<'_>) -> Id {
        let ids: Vec<Id> = self.0.iter().map(|p| p.to_id(ctx)).collect();
        sum_of(ctx, &ids)
    }
}

/// A lower bound to prove of the permission held at a location.
///
/// It must be **monotone** in the amount: every addend is non-negative, so what one
/// addend settles alone, the sum settles too.
struct AmountGoal<'a> {
    /// Whether an amount meets the bound by its own terms, without a proof.
    settled: &'a dyn Fn(&VerifyContext<'_>, Id) -> bool,
    /// The bound on an amount, as a goal to prove.
    goal: &'a dyn Fn(&mut VerifyContext<'_>, Id) -> Id,
    obligation: crate::verify::origin::Obligation,
}

impl AmountGoal<'_> {
    fn prove(&self, ctx: &mut VerifyContext<'_>, amount: Id, pc: &[Lit], effort: Effort) -> bool {
        if (self.settled)(ctx, amount) {
            return true;
        }
        let goal = (self.goal)(ctx, amount);
        ctx.prove_under_pc(goal, pc, effort, self.obligation)
    }
}

/// Prove `ok(ctx, amount, pc)` on every arm of one permission tree, with the arm's
/// literals in the pc. This is the CFG case split done through the pc: no `ite`
/// node, no goal-directed split, and no perm-tower bloat in the live graph.
fn prove_perm_leaves(
    ctx: &mut VerifyContext<'_>,
    held: &ChunkPerm,
    pc: &[Lit],
    ok: &dyn Fn(&mut VerifyContext<'_>, Id, &[Lit]) -> bool,
) -> bool {
    perm_arms(ctx, held, pc).into_iter().all(|arm| {
        let amount = arm.amount.unwrap_or_else(|| expr!(ctx, 0 / 1));
        ok(ctx, amount, &arm.pc)
    })
}

/// Prove `ask` of the sum of several addends.
///
/// The arms of different addends are never combined: that would give a question for
/// every combination, exponential in the number of addends. [`unsettled`] goes
/// through the addends once, and what it leaves is one question. Reasoning about
/// combinations is left to Z3.
///
/// When that question is too hard, [`prove_by_first_holder`] asks simpler ones.
fn prove_sum(
    ctx: &mut VerifyContext<'_>,
    held: &PermSum,
    pc: &[Lit],
    ask: &AmountGoal<'_>,
    effort: Effort,
) -> bool {
    let Some(Unsettled { pc, addends }) = unsettled(ctx, held, pc, ask.settled) else {
        return true;
    };
    let sum = sum_of(ctx, &addends);
    ask.prove(ctx, sum, &pc, effort)
        || (effort == Effort::Obligation && prove_by_first_holder(ctx, &addends, pc, ask, effort))
}

/// Prove `ask` of what is held: per arm of a single addend, else by [`prove_sum`].
fn prove_bound(
    ctx: &mut VerifyContext<'_>,
    held: &PermSum,
    pc: &[Lit],
    ask: &AmountGoal<'_>,
    effort: Effort,
) -> bool {
    match &held.0[..] {
        [one] => prove_perm_leaves(ctx, one, pc, &|ctx, h, pc| ask.prove(ctx, h, pc, effort)),
        _ => prove_sum(ctx, held, pc, ask, effort),
    }
}

/// What [`unsettled`] leaves to prove: the bound on the sum of `addends`, under `pc`.
struct Unsettled {
    pc: Vec<Lit>,
    addends: Vec<Id>,
}

/// Go through the addends once and drop every arm that settles the bound alone: where
/// the arm is taken there is nothing left to prove, so its negation joins the pc.
/// An addend whose other arms are all zero contributes nothing there and is dropped.
/// `None`: the bound is settled on every path.
///
/// Linear in the size of the addends, and asks the prover nothing.
fn unsettled(
    ctx: &mut VerifyContext<'_>,
    held: &PermSum,
    pc: &[Lit],
    settled: &dyn Fn(&VerifyContext<'_>, Id) -> bool,
) -> Option<Unsettled> {
    let mut pc = pc.to_vec();
    let mut addends = Vec::new();
    for addend in &held.0 {
        let (mut contributes, mut all_settled) = (false, true);
        for Arm { taken, amount, .. } in perm_arms(ctx, addend, &pc) {
            if !amount.is_some_and(|a| settled(ctx, a)) {
                contributes |= amount.is_some();
                all_settled = false;
                continue;
            }
            if taken.is_empty() {
                return None;
            }
            let not_taken = negate_cube(ctx, &taken);
            pc = meet(ctx, &pc, &[not_taken])?;
        }
        if all_settled {
            return None;
        }
        if contributes {
            addends.push(addend.to_id(ctx));
        }
    }
    Some(Unsettled { pc, addends })
}

/// Prove `ask` of the sum of `addends` by cases on the **first** one that holds
/// anything: under "the addends before `i` are empty and `i` is not", the sum starts
/// at `i`. With the case where all are empty that is n + 1 cases of at most two
/// questions each. No case is split again.
fn prove_by_first_holder(
    ctx: &mut VerifyContext<'_>,
    addends: &[Id],
    mut pc: Vec<Lit>,
    ask: &AmountGoal<'_>,
    effort: Effort,
) -> bool {
    let zero = expr!(ctx, 0 / 1);
    for (i, &addend) in addends.iter().enumerate() {
        let empty = expr!(ctx, { addend } == { zero });
        if let Some(pc) = meet(ctx, &pc, &[(empty, Polarity::Negative)]) {
            // The addend alone first: often it covers the bound, and the sum with the
            // rest can be too large a term for Z3 to finish.
            if !ask.prove(ctx, addend, &pc, Effort::QuantifierFree) {
                let sum = sum_of(ctx, &addends[i..]);
                if !ask.prove(ctx, sum, &pc, effort) {
                    return false;
                }
            }
        }
        match meet(ctx, &pc, &[(empty, Polarity::Positive)]) {
            Some(rest) => pc = rest,
            // Never empty here, so the case above was the last.
            None => return true,
        }
    }
    ask.prove(ctx, zero, &pc, effort)
}

/// One arm of a permission tree, reached under some pc.
struct Arm {
    /// The pc the tree was entered with, and `taken`.
    pc: Vec<Lit>,
    /// The branch literals that lead to the arm and that the entry pc does not already
    /// say. Empty: the arm is taken wherever the tree is.
    taken: Vec<Lit>,
    /// What the tree holds there (`None`: nothing).
    amount: Option<Id>,
}

/// The arms of a permission tree that `pc` does not refute (same e-class, opposite
/// polarity, see `cond::meet`).
fn perm_arms(ctx: &VerifyContext<'_>, perm: &ChunkPerm, pc: &[Lit]) -> Vec<Arm> {
    fn walk(
        ctx: &VerifyContext<'_>,
        perm: &ChunkPerm,
        pc: Vec<Lit>,
        taken: Vec<Lit>,
        arms: &mut Vec<Arm>,
    ) {
        let amount = match perm.shape() {
            Shape::Branch { cond, then, els } => {
                for (arm, pol) in [(then, Polarity::Positive), (els, Polarity::Negative)] {
                    let lit = (cond, pol);
                    let Some(arm_pc) = meet(ctx, &pc, &[lit]) else {
                        continue;
                    };
                    let mut taken = taken.clone();
                    if !contains(ctx, &pc, lit) {
                        taken.push(lit);
                    }
                    walk(ctx, &arm, arm_pc, taken, arms);
                }
                return;
            }
            Shape::Leaf { id, .. } if !perm.is_zero(ctx) => Some(id),
            Shape::Zero | Shape::Leaf { .. } => None,
        };
        arms.push(Arm { pc, taken, amount });
    }
    let mut arms = Vec::new();
    walk(ctx, perm, pc.to_vec(), Vec::new(), &mut arms);
    arms
}

/// The sum of `amounts` as one term.
fn sum_of(ctx: &mut VerifyContext<'_>, amounts: &[Id]) -> Id {
    amounts
        .iter()
        .copied()
        .reduce(|a, b| ctx.add(Symbolic::Binary(BinOp::AddR, [a, b])))
        .unwrap_or_else(|| expr!(ctx, 0 / 1))
}

/// The folded rational value of an e-class, if known — used by the per-leaf
/// fast paths to decide a comparison against a literal WITHOUT a prove_under_pc.
pub(super) fn known_real(ctx: &VerifyContext<'_>, id: Id) -> Option<num::BigRational> {
    match ctx.egraph.known(id) {
        Some(Literal::Real(r)) => Some(r),
        _ => None,
    }
}

/// `held ≥ needed` over a structured `held`, per leaf (no `Select` in the graph).
pub(in crate::verify::heap) fn prove_sufficient(
    ctx: &mut VerifyContext<'_>,
    held: &PermSum,
    needed: Id,
    pc_lits: &[(Id, Polarity)],
    effort: Effort,
) -> bool {
    if let [one] = &held.0[..] {
        return prove_perm_leaves(ctx, one, pc_lits, &|ctx, h, pc| {
            sufficient_leaf(ctx, h, needed, pc, &mut Vec::new(), effort)
        });
    }
    let ask = AmountGoal {
        settled: &|ctx, h| {
            matches!(
                (known_real(ctx, h), known_real(ctx, needed)),
                (Some(h), Some(n)) if h >= n
            )
        },
        goal: &|ctx, h| expr!(ctx, not({ h } < r { needed })),
        obligation: crate::verify::origin::Obligation::PermSufficient,
    };
    prove_sum(ctx, held, pc_lits, &ask, effort)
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

/// Whether the demanded `amount` is zero under `pc_lits`: then nothing need be held.
/// A probe skips an amount that is stated to be positive: that is zero only on a dead
/// path, which `subtract_location` asks about last.
pub(in crate::verify::heap) fn demands_nothing(
    ctx: &mut VerifyContext<'_>,
    amount: Id,
    pc_lits: &[(Id, Polarity)],
    effort: Effort,
) -> bool {
    if effort == Effort::Probe && stated_positive(ctx, amount) {
        return false;
    }
    let nothing = expr!(ctx, not((0 / 1) < r { amount }));
    ctx.prove_under_pc(
        nothing,
        pc_lits,
        effort,
        crate::verify::origin::Obligation::PermEmpty,
    )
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
        // Also at a `wildcard`: a set `b ==> forall ..` in the precondition of a function
        // asks for `w * (b ? 1/1 : 0)`, and where `b` is false nothing has to be held.
        Shape::Leaf { id, .. } if known_real(ctx, id).is_some_and(|n| !n.is_positive()) => true,
        Shape::Leaf { wild: true, .. } if wildcard == WildcardAsks::AnyShare => {
            prove_perm_positive(
                ctx,
                held,
                pc_lits,
                effort,
                crate::verify::origin::Obligation::PermPositive,
            )
        }
        Shape::Leaf { id, .. } => prove_sufficient(ctx, held, id, pc_lits, effort),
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
/// A branch-splitting verifier gets that step for free by evaluating the ternary per
/// branch. It is a fallback, not the first move: the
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

/// Whether an amount is positive by its value or its structure alone: a wildcard (or
/// a share with a standing `0 < s`) scaled by a positive literal, a sum with a
/// positive summand, ... The e-graph has no real-order arithmetic, so `0 < w * 1/2`
/// is underivable by saturation however long it runs; without this the leaf fell
/// through to Z3, whose first query in a unit pays for translating the whole graph.
/// Of the path condition only a stated `0 < s` and the condition of an `Ite` are used.
pub(in crate::verify::heap) fn known_positive(ctx: &VerifyContext<'_>, h: Id, pc: &[Lit]) -> bool {
    if let Some(h) = known_real(ctx, h) {
        return h > num::BigRational::from(num::BigInt::from(0));
    }
    let positive = perm_has_sign(ctx, h, true, pc);
    if positive {
        crate::verify::stats::bump(|s| s.prove_perm_positive_structural += 1);
    }
    positive
}

/// What decides whether `amount` is positive: `p` for `w * p` with a `w` that is known
/// to be positive. The e-graph derives neither `0 < p` nor `0 < w * p` from the other.
pub(in crate::verify::heap) fn deciding_factor(
    ctx: &mut VerifyContext<'_>,
    amount: Id,
    pc: &[Lit],
) -> Id {
    let mut decides = ctx.egraph.find(amount);
    let mut seen = vec![decides];
    loop {
        let factors: Vec<[Id; 2]> = (ctx.egraph.members(decides))
            .filter_map(|n| match n {
                Node::Bin(BinOp::MulR, factors) => Some(factors),
                _ => None,
            })
            .collect();
        let other = factors.iter().find_map(|&[x, y]| {
            [(x, y), (y, x)].into_iter().find_map(|(x, y)| {
                let y = ctx.egraph.find(y);
                (!seen.contains(&y) && known_positive(ctx, x, pc)).then_some(y)
            })
        });
        let Some(other) = other else {
            let positive = expr!(ctx, (0 / 1) < r { decides });
            // The e-graph does not know the order of the numbers. So that it finds
            // `0 < p` where `p` is neither negative nor zero:
            let negative = expr!(ctx, { decides } < r(0 / 1));
            let zero = expr!(ctx, { decides } == (0 / 1));
            let not_one = |id| (id, Polarity::Negative);
            ctx.assume_all_guarded([positive], &[not_one(negative), not_one(zero)]);
            return decides;
        };
        decides = other;
        seen.push(decides);
    }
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
    let ask = AmountGoal {
        settled: &|ctx, h| known_positive(ctx, h, pc_lits),
        goal: &|ctx, h| expr!(ctx, (0 / 1) < r { h }),
        obligation,
    };
    prove_bound(ctx, held, pc_lits, &ask, effort)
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
    let ask = AmountGoal {
        settled: &|ctx, h| known_real(ctx, h).is_some_and(|h| h >= *cap),
        goal: &|ctx, h| {
            let write = ctx.add(Symbolic::Lit(Literal::Real(cap.clone())));
            expr!(ctx, not({ h } < r { write }))
        },
        obligation: crate::verify::origin::Obligation::PermWrite,
    };
    prove_bound(ctx, held, pc_lits, &ask, effort)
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
/// Alignment is [`ChunkPerm::restrict`]'s job, not ours: it takes the matching arm
/// when the held perm branches on the same condition and carries the whole term in
/// when it does not. So a held perm on an *unrelated* condition degrades to exactly
/// [`perm_sub`]'s behaviour rather than being mishandled — the encoding stays correct
/// and only the precision varies. This is the dual of [`perm_add`]'s
/// `Select` arms on the add side.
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
    // goal. [`perm_known_positive`] reads it off each arm, so state the fact here,
    // once, where the value is built. The fact is unconditional, so it may rest on no
    // path condition: the pass starts from none, and that every addend is non-negative
    // (which lets one addend settle the sum) is read off the structure too.
    if perm_has_sign(ctx, id, false, &[])
        && unsettled(ctx, total, &[], &perm_known_positive).is_none()
    {
        let pos = expr!(ctx, (0 / 1) < r { id });
        let t = expr!(ctx, true);
        ctx.union(pos, t);
    }
    id
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify::test_support::{fresh_ctx, real};
    use crate::vmir::Type;

    /// `a = b * 2`, `b = a * 1/2`, and also `a = cond ? 1 : 1/2`: both are positive.
    /// Deciding `a` asks for `b` while `a` is undecided. The "not proven" that `b` gets
    /// from this must not be kept.
    #[test]
    fn a_cycle_does_not_hide_a_sign() {
        let interner = lasso::Rodeo::new();
        let mut ctx = fresh_ctx(&interner);
        let cond = ctx.fresh_symbolic_value(Type::Bool);
        let b = ctx.fresh_symbolic_value(Type::Real);
        let (half, one, two) = (
            real(&mut ctx, 1, 2),
            real(&mut ctx, 1, 1),
            real(&mut ctx, 2, 1),
        );
        let a = ctx.add(Symbolic::Binary(BinOp::MulR, [b, two]));
        let halved = ctx.add(Symbolic::Binary(BinOp::MulR, [a, half]));
        ctx.union(b, halved);
        let positive = ctx.add(Symbolic::Ite([cond, one, half]));
        ctx.union(a, positive);
        ctx.egraph.rebuild();
        for [x, y] in [[a, b], [b, a]] {
            let product = ctx.add(Symbolic::Binary(BinOp::MulR, [x, y]));
            assert!(perm_known_positive(&ctx, product));
        }
    }
}
