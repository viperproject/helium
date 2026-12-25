//! A heap as seen from one state: [`View`] binds a heap to the path condition
//! of the instruction that reads it, and answers what is held at a location there
//! ([`Shares`]): how much, and with which value.
//!
//! # How much
//!
//! What was given at the location, less what was taken there ([`Shares::total`]). Every
//! term counts under a condition of its own (that it is held, that it is at this address), and
//! none inside of another. Before a take it is shown that so much is held, so the sum is never
//! negative, anywhere and at any time. That is why a take need not say from whom it is.
//!
//! # Which value
//!
//! A holder keeps the value that it came in with, also when it was given away since and the
//! location has come back with another one. So no value is read off a holder directly.
//! [`Shares::value`] rests on two facts.
//!
//! - *Where anything is held, the value that came in last is the current one.* Since then the
//!   location was only taken from. It is held now, so it was held all the time, and nobody
//!   else could change it.
//! - *A holder has the current value where its amount is more than all that was taken since it
//!   came* ([`Share::undrained`]): so much of it was held all the time. That holds without a
//!   look at the others, and is the usual case.
//!
//! A [`Shares`] also carries the pc of the [`View`] it came from, and every fact it states is
//! stated under that pc: the holders exist only on paths where it holds. Only what a holder
//! keeps of itself ([`Shares::left`]) is stated wherever that holder has something: it is about
//! no other one, and a fresh amount.

use crate::verify::context::{Effort, VerifyContext};
use crate::verify::egraph::Id;
use crate::verify::heap::agree::assume_agree;
use crate::verify::heap::algebra::{
    Demand, PermSum, WildcardAsks, amount_where, assume_within, chunk_under_pc, comparison, exceed,
    first_known_positive, is_nothing, is_positive, one_positive, perm_sub, prove_perm_positive,
    prove_sufficient, where_at,
};
use crate::verify::heap::cond::{Cube, Lit, gate_bool_by_cube};
use crate::verify::heap::holder::{Holder, SetBody};
use crate::verify::heap::interface::{ReadRecipe, Value};
use crate::verify::heap::quantified_permissions::{gate_at, qp_perm_at, set_perm_at};
use crate::verify::heap::value::Map;
use crate::verify::heap::{
    Chunk, ChunkPerm, Heap, LocationKind, QuantChunk, Since, Stamp, Take, Taken, Taking, Valued,
    amount,
};
use crate::verify::lang::Symbolic;
use crate::vmir::{BinOp, Polarity, Val};

/// A heap bound to the path condition of the state it is read in. Built by
/// [`Heap::view`]; every question about who holds a location is asked of one,
/// so the pc an answer is valid under travels with the heap it is about.
pub(super) struct View<'a> {
    heap: &'a Heap,
    pc: &'a [Lit],
}

impl Heap {
    /// This heap as read under `pc`.
    pub(super) fn view<'a>(&'a self, pc: &'a [Lit]) -> View<'a> {
        View { heap: self, pc }
    }
}

/// Where a [`Share`]'s holder sits in its heap: a single chunk by its address
/// (its identity in the group), a chunk set by its index in `qp_chunks_of(kind)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum HolderAt {
    Chunk(Id),
    Set(usize),
}

/// What one holder holds at an address (see [`View::shares`]).
#[derive(Clone)]
pub(super) struct Share {
    /// Its amount where it sits at the address, and where it is held.
    amount: Holder<ChunkPerm>,
    /// Where it sits at the address, being held: everywhere (on ground), where the pc
    /// holds (a known alias), or where an address equality does (a possible one).
    sits: Cube,
    /// The value it was given, not the location's (see [`Shares::value`]).
    pub(super) value: Id,
    source: ShareSource,
    since: Since,
    valued: Valued,
}

/// What was taken at one address: when, and how much of it was at that address.
#[derive(Clone, Default)]
pub(super) struct TakesAt(Vec<(Taking, Id)>);

impl TakesAt {
    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// All that was taken after `since`, or `None` if that is nothing.
    pub(super) fn after(&self, ctx: &mut VerifyContext<'_>, since: Since) -> Option<Id> {
        self.sum(ctx, |take| take.after(since))
    }

    fn all(&self, ctx: &mut VerifyContext<'_>) -> Option<Id> {
        self.sum(ctx, |_| true)
    }

    fn sum(&self, ctx: &mut VerifyContext<'_>, of: impl Fn(&Taking) -> bool) -> Option<Id> {
        let amounts = self.0.iter().filter(|(take, _)| of(take));
        let amounts = amounts.map(|&(_, amount)| amount);
        amounts.reduce(|a, b| ctx.add(Symbolic::Binary(BinOp::AddR, [a, b])))
    }
}

/// The holder behind a [`Share`].
#[derive(Clone)]
enum ShareSource {
    Chunk(Chunk),
    /// A chunk set and its index. Its value is `lookup(map, addr)`.
    Set(usize, QuantChunk),
}

/// The holders of one address in a heap, as seen under one pc.
#[derive(Clone)]
pub(super) struct Shares {
    kind: LocationKind,
    addr: Id,
    /// The pc of the [`View`] these came from: the paths on which these holders
    /// exist. Every fact stated about them together is guarded by it.
    pc: Vec<Lit>,
    /// Single chunks first, in heap order.
    list: Vec<Share>,
    takes: TakesAt,
}

impl<'a> View<'a> {
    fn listed(
        &self,
        ctx: &mut VerifyContext<'_>,
        kind: &LocationKind,
        addr: Id,
        list: Vec<Share>,
    ) -> Shares {
        Shares {
            kind: kind.clone(),
            addr,
            pc: self.pc.to_vec(),
            list,
            takes: self.takes_at(ctx, kind, addr),
        }
    }

    /// What was taken at `addr`, and that each `wildcard` left something. Whether an address is
    /// this one is left to the term, unless the graph has decided it.
    pub(super) fn takes_at(
        &self,
        ctx: &mut VerifyContext<'_>,
        kind: &LocationKind,
        addr: Id,
    ) -> TakesAt {
        for take in self.heap.takes_of(kind) {
            if let Taken::Set { before, .. } = &take.what
                && let Some(before) = before
                && let Some(amount) = taken_at(ctx, take, addr)
            {
                // Each take before it says this for itself.
                let before = before.view(self.pc);
                let had = Account {
                    given: before.given_at(ctx, kind, addr),
                    takes: before.amounts_taken_at(ctx, kind, addr),
                    pc: self.pc.to_vec(),
                };
                bound_wildcard_take(ctx, amount, &had, take);
            }
        }
        self.amounts_taken_at(ctx, kind, addr)
    }

    fn amounts_taken_at(
        &self,
        ctx: &mut VerifyContext<'_>,
        kind: &LocationKind,
        addr: Id,
    ) -> TakesAt {
        let takes = self.heap.takes_of(kind).iter();
        let at = takes.filter_map(|t| Some((Taking::clone(t), taken_at(ctx, t, addr)?)));
        TakesAt(at.collect())
    }

    /// What all holders were given at `addr`, and what was taken there. It is used to state
    /// facts, so the prover is not asked: whether an address is `addr` stays in the terms.
    pub(super) fn account_at(
        &self,
        ctx: &mut VerifyContext<'_>,
        kind: &LocationKind,
        addr: Id,
    ) -> Account {
        let given = self.given_at(ctx, kind, addr);
        let takes = self.takes_at(ctx, kind, addr);
        let pc = self.pc.to_vec();
        Account { given, takes, pc }
    }

    /// What the single chunk `c` was given at its own location.
    pub(super) fn amount_of(&self, ctx: &mut VerifyContext<'_>, c: &Chunk) -> Id {
        counted(ctx, &c.amount_held(), &[], self.pc).to_id()
    }

    fn given_at(
        &self,
        ctx: &mut VerifyContext<'_>,
        kind: &LocationKind,
        addr: Id,
    ) -> Vec<(Since, ChunkPerm)> {
        let mut given = Vec::new();
        for c in self.heap.chunks_of(kind) {
            if let Some(sits) = where_at(ctx, c, addr, self.pc) {
                given.push((c.since(), counted(ctx, &c.amount_held(), &sits, self.pc)));
            }
        }
        for set in self.heap.qp_chunks_of(kind) {
            let amount = set.with_body(set_perm_at(ctx, set, addr));
            given.push((set.since(), counted(ctx, &amount, &[], self.pc)));
        }
        given
    }

    /// The single chunks `there`, each the location itself. If there are none, nobody holds
    /// anything, and only a take of nothing succeeds.
    pub(super) fn outright<'c>(
        &self,
        ctx: &mut VerifyContext<'_>,
        kind: &LocationKind,
        addr: Id,
        there: impl IntoIterator<Item = &'c Chunk>,
    ) -> Shares {
        let list = there.into_iter().map(|c| Share::of(c, Cube::empty()));
        let list = list.collect();
        self.listed(ctx, kind, addr, list)
    }

    /// The single chunks that may sit at `addr`, in group order: one share for each,
    /// with where it does ([`where_at`]). What they hold there together is
    ///
    /// ```text
    /// Σ_c  c.addr == addr ? (presence(c) ? c.perm : 0) : 0
    /// ```
    ///
    /// The address condition stays in the term as long as the graph has not decided it: an
    /// inhaled `a == b` merges the two addresses only in a saturation, so comparing classes
    /// here would miss a chunk that the proof about the sum still finds. A chunk that is
    /// known to be elsewhere is left out, else the sum grows with every chunk of the group.
    fn point_shares(
        &self,
        ctx: &mut VerifyContext<'_>,
        kind: &LocationKind,
        addr: Id,
    ) -> Vec<Share> {
        let chunks = self.heap.chunks_of(kind).iter();
        let list = chunks.filter_map(|c| Some(Share::of(c, where_at(ctx, c, addr, self.pc)?)));
        list.collect()
    }

    /// Who may hold `addr` (of `kind`) here, for a read.
    ///
    /// When the kind has no chunk sets and one single chunk sits at the address
    /// under the pc ([`chunk_under_pc`]: on ground, else in a probe that assumes
    /// the pc) **and holds a positive share there**, that chunk alone: it is the
    /// location. Otherwise everybody ([`View::all_shares`]). A chunk that sits there but
    /// may hold nothing is not the location: its value is stale wherever it is empty, and
    /// another holder (a pc alias) may hold the location there.
    pub(super) fn shares(
        &self,
        ctx: &mut VerifyContext<'_>,
        kind: &LocationKind,
        addr: Id,
    ) -> Shares {
        let chunks = self.heap.chunks_of(kind);
        if self.heap.qp_chunks_of(kind).is_empty()
            && let Some(c) = chunk_under_pc(ctx, chunks, addr, self.pc)
        {
            let sole = self.outright(ctx, kind, addr, [c]);
            if sole.list[0].known_undrained(ctx, &sole.takes, self.pc) {
                return sole;
            }
            let all = self.all_shares(ctx, kind, addr);
            // A probe: on `false` every holder is asked instead, and the ones that need Z3
            // get it there (`Shares::frames`). Most misses here are a drained chunk whose
            // remainder really is `0` on this path, which Z3 can only answer `unknown` once
            // the program's quantifiers are in.
            let alone = matches!(&all.list[..], [only] if only.at() == sole.list[0].at())
                || sole.list[0].is_undrained(ctx, &sole.takes, self.pc, Effort::Probe);
            return if alone { sole } else { all };
        }
        self.all_shares(ctx, kind, addr)
    }

    /// Everybody who may hold `addr` (of `kind`): every single chunk that may sit there
    /// ([`where_at`]) and every chunk set.
    pub(super) fn all_shares(
        &self,
        ctx: &mut VerifyContext<'_>,
        kind: &LocationKind,
        addr: Id,
    ) -> Shares {
        let mut list = self.point_shares(ctx, kind, addr);
        for (i, set) in self.heap.qp_chunks_of(kind).iter().enumerate() {
            list.push(self.set_share(ctx, kind, i, set, addr));
        }
        self.listed(ctx, kind, addr, list)
    }

    /// The value that the location `addr` has now, if the chunks `beside` are held, too, and when
    /// that came in: with the newest of the holders it is read from. It means something where the
    /// location is held, and one of the holders has to be a chunk at `addr`.
    pub(super) fn current(
        &self,
        ctx: &mut VerifyContext<'_>,
        kind: &LocationKind,
        addr: Id,
        beside: &[&Chunk],
    ) -> (Value, Valued) {
        let mut shares = self.all_shares(ctx, kind, addr);
        for chunk in beside {
            let at = where_at(ctx, chunk, addr, self.pc);
            shares.list.extend(at.map(|at| Share::of(chunk, at)));
        }
        let newest = shares.list.iter().map(|h| h.valued).max();
        let newest = newest.expect("the chunk whose value is asked for sits at its own address");
        // Nobody is asked who has something: it is for one chunk in place of two, not for a proof.
        let value = match ctx.recipe {
            Some(_) => shares.resolve(ctx),
            None => Value::plain(shares.newest_value(ctx)),
        };
        (value, newest)
    }

    /// The chunk set `i` of `kind` alone, as a holder of `addr`.
    pub(super) fn set_alone(
        &self,
        ctx: &mut VerifyContext<'_>,
        kind: &LocationKind,
        i: usize,
        addr: Id,
    ) -> Shares {
        let set = &self.heap.qp_chunks_of(kind)[i];
        let list = vec![self.set_share(ctx, kind, i, set, addr)];
        self.listed(ctx, kind, addr, list)
    }

    /// What the chunk set `i` was given at `addr`, and its value there. What its map is tied to
    /// (the sets it agrees with) is stated once, quantified, where it arises
    /// (`heap::amount`), not per address here.
    fn set_share(
        &self,
        ctx: &mut VerifyContext<'_>,
        kind: &LocationKind,
        i: usize,
        set: &QuantChunk,
        addr: Id,
    ) -> Share {
        let value = Map(kind).read_at(ctx, set.value_map.id, addr);
        let amount = set.with_body(set_perm_at(ctx, set, addr));
        amount::check(ctx, kind, set, addr, *amount);
        Share {
            amount,
            sits: Cube::empty(),
            value,
            source: ShareSource::Set(i, set.clone()),
            since: set.since(),
            valued: set.valued(),
        }
    }
}

/// What was given at one address, each since when, and what was taken there.
pub(super) struct Account {
    given: Vec<(Since, ChunkPerm)>,
    takes: TakesAt,
    /// The pc of the [`View`] this came from. The amounts are those only where it holds: a
    /// holder that is not there under it is left out.
    pc: Vec<Lit>,
}

impl Account {
    /// What is held of it. Of one holder what was not taken since it came: so much is held at
    /// least, whoever else there is. Of nobody nothing.
    pub(super) fn held(&self, ctx: &mut VerifyContext<'_>) -> PermSum {
        let taken = match self.given[..] {
            [] => None,
            [(since, _)] => self.takes.after(ctx, since),
            _ => self.takes.all(ctx),
        };
        let given = self.given.iter().map(|&(_, amount)| amount).collect();
        PermSum { given, taken }
    }

    /// State `fact` where `guard` holds, on the paths of these amounts. Whatever is said about
    /// them goes through here or through [`Account::assume_room`].
    fn assume(&self, ctx: &mut VerifyContext<'_>, fact: Id, guard: &[Lit]) {
        ctx.assume_all_guarded([fact], &[guard, &self.pc[..]].concat());
    }

    /// State that no more than `limit` is held, and what follows of it: `acc(x.f)` beside
    /// `acc(y.f)` is `x != y`. The chunk that sits here has `own`.
    ///
    /// What was given after all that was taken is by itself no more than the limit, since what
    /// was there before is not less than nothing. Of pairs, only the chunk that sits here with
    /// each other holder is stated: all pairs would be too many, and the other ones were stated
    /// when their holders came in.
    pub(super) fn assume_room(&self, ctx: &mut VerifyContext<'_>, limit: Id, own: Option<Id>) {
        let takes = &self.takes.0;
        let newest = self.given.iter();
        let newest = newest.filter(|(since, _)| !takes.iter().any(|(take, _)| take.after(*since)));
        let newest: Vec<Id> = newest.map(|(_, amount)| amount.to_id()).collect();
        let own = own.filter(|own| newest.contains(own));
        // One term, which all facts share: in `b1 && acc(x1.f, p1) && b2 && ..` the
        // condition is as long as there are permissions.
        let when = expr!(ctx, true);
        let when = gate_bool_by_cube(ctx, when, &self.pc);
        let when = [(when, Polarity::Positive)];
        let beside = |&other: &Id| Some(vec![own.filter(|&own| own != other)?, other]);
        let pairs = newest.iter().filter_map(beside);
        let mut sums: Vec<(Vec<Id>, bool)> = pairs.map(|pair| (pair, true)).collect();
        sums.push((newest.clone(), false));
        let total = self.held(ctx);
        if let Some(taken) = total.taken {
            let zero = expr!(ctx, 0 / 1);
            let taken = ctx.add(Symbolic::Binary(BinOp::SubR, [zero, taken]));
            let given = total.given.iter().map(|held| held.to_id());
            sums.push((given.chain([taken]).collect(), false));
        }
        for (sum, two) in sums {
            assume_within(ctx, sum, limit, (&self.pc, &when), two);
        }
    }

    /// State that `some`, a `wildcard` of what is held, is less than that where `guard` holds,
    /// and less than what each holder has by itself where that is something: `acc(y.f, 1/2)`
    /// can still be taken after a `wildcard` of `x.f`, also if the two are one location. It was
    /// shown that something is held there.
    fn assume_part_of_each(&self, ctx: &mut VerifyContext<'_>, some: Id, guard: &[Lit]) {
        let all = self.held(ctx).to_id(ctx);
        let less = comparison(ctx, BinOp::LtR, some, all);
        self.assume(ctx, less, guard);
        if self.given.len() == 1 {
            return;
        }
        let each = self.given.iter();
        let each = each.map(|&(since, has)| (has, self.takes.after(ctx, since)));
        let each: Vec<_> = each.collect();
        let has_some = exceed(ctx, each.clone());
        for ((has, gone), has_some) in each.into_iter().zip(has_some) {
            let left = gone.map_or(has, |gone| perm_sub(ctx, has, gone));
            let less = comparison(ctx, BinOp::LtR, some, left.to_id());
            let guard = [guard, &[(has_some, Polarity::Positive)]].concat();
            self.assume(ctx, less, &guard);
        }
    }
}

/// `amount` where it is held and where its holder `sits` at the address, of which `pc` says a
/// part already.
fn counted(
    ctx: &mut VerifyContext<'_>,
    amount: &Holder<ChunkPerm>,
    sits: &[Lit],
    pc: &[Lit],
) -> ChunkPerm {
    let held = amount.presence().without(ctx, pc);
    let held = ChunkPerm::gate(ctx, &held, **amount);
    let sits = Cube::from(sits).without(ctx, pc);
    ChunkPerm::gate(ctx, &sits, held)
}

/// How much of `take` was at `addr`. `None` if it is known to be nothing.
fn taken_at(ctx: &mut VerifyContext<'_>, take: &Take, addr: Id) -> Option<Id> {
    let amount = match &take.what {
        Taken::Single { addr: at, perm } => {
            let same = expr!(ctx, { *at } == { addr });
            if ctx.egraph.truth(same) == Some(false) {
                return None;
            }
            gate_at(ctx, *perm, *at, addr)
        }
        Taken::Set { body, .. } => {
            let set = take.with_body(SetBody::clone(body));
            return Some(qp_perm_at(ctx, &set, addr).to_id());
        }
    };
    Some(take.gate(ctx, amount).to_id())
}

/// The bound on a `wildcard` that was taken for a set, at one address
/// ([`Account::assume_part_of_each`]): where it took something, something was left,
/// `0 < taken ==> taken < had`. `taken` is `w · p(addr)` for the one `w` of the take, and the
/// exhale has shown `0 < had` wherever it took, so each of these bounds can be met by itself.
/// That one `w` meets all of them is an assumption: true for finitely many addresses, but
/// possibly false for infinitely many (`passing/qp/wildcard_assumes_one_amount.vpr`).
///
/// Only under the exhale's path condition, since that was shown only there. `taken` alone does
/// not confine it: the exhaled set may share inverses with a set held on every path
/// (`failing/qp/wildcard_exhale_bound_off_path.vpr`).
fn bound_wildcard_take(ctx: &mut VerifyContext<'_>, taken: Id, had: &Account, take: &Take) {
    if let Taken::Set { body, .. } = &take.what {
        let took = (is_positive(ctx, taken), Polarity::Positive);
        let pc = take.presence().iter().rev().chain(body.pc.iter().rev());
        let guard: Vec<Lit> = std::iter::once(took).chain(pc.copied()).collect();
        had.assume_part_of_each(ctx, taken, &guard);
    }
}

impl Shares {
    pub(super) fn is_empty(&self) -> bool {
        self.list.is_empty()
    }

    /// The first of these holders that has the current value by itself under the
    /// pc, with that value. A probe per share: all but that one are expected to
    /// fail.
    pub(super) fn holder_alone(&self, ctx: &mut VerifyContext<'_>) -> Option<(HolderAt, Id)> {
        let mut alone = self.list.iter();
        let alone = alone.find(|s| s.is_undrained(ctx, &self.takes, &self.pc, Effort::Probe));
        alone.map(|s| (s.at(), s.value))
    }

    pub(super) fn iter(&self) -> std::slice::Iter<'_, Share> {
        self.list.iter()
    }

    /// Whether these holders are shown to have `needed` together, under the pc.
    pub(super) fn have(
        &self,
        ctx: &mut VerifyContext<'_>,
        needed: ChunkPerm,
        effort: Effort,
    ) -> bool {
        let (total, asks) = (self.total(ctx), WildcardAsks::AnyShare);
        prove_sufficient(ctx, &total, needed, asks, &self.pc, effort)
    }

    /// Take a [`Demand`] from these holders in `heap`: the heap after, and the value of what
    /// was taken. `None` when they are not shown to hold enough under the pc, with
    /// `effort`, and then nothing has been changed.
    ///
    /// They have to hold it **together**, on every path. From nobody only nothing can be
    /// taken. A `wildcard` stands for an amount that is positive and less than what is held.
    ///
    /// The value is [`Shares::value`] of these holders, resolved *before* anything is taken,
    /// or `value` if the location's is known already.
    pub(super) fn take(
        &self,
        ctx: &mut VerifyContext<'_>,
        heap: &Heap,
        Demand { needed, taken }: Demand,
        value: Option<Value>,
        effort: Effort,
    ) -> Option<(Heap, Value)> {
        if !self.have(ctx, needed, effort) {
            return None;
        }
        // One that has the amount by itself has something, and so the value, where anything is
        // taken. Elsewhere the value of a take says nothing (`Heap::consume`). A recipe has no
        // place for that condition, so in a certificate walk it has to be shown.
        let value = match &self.list[..] {
            [holder] if ctx.recipe.is_none() => self.value_of(ctx, holder, None),
            _ => value.unwrap_or_else(|| self.resolve(ctx)),
        };
        if is_nothing(ctx, needed.to_id(), &self.pc) {
            return Some((heap.clone(), value));
        }
        let after = match &self.list[..] {
            // A chunk that covers it at its own location: the same sum with a term less.
            [
                Share {
                    source: ShareSource::Chunk(c),
                    sits,
                    ..
                },
            ] if sits.is_empty() => {
                let left = self.left(ctx, taken);
                let rest = c.map_perm(|_| ChunkPerm::leaf(left));
                with_remainder(ctx, heap.clone(), &self.kind, rest)
            }
            _ => {
                let perm = match taken.wild() {
                    None => taken,
                    Some(wild) => self.some_of(ctx, wild),
                };
                let (time, what) = (
                    Stamp::now(ctx),
                    Taken::Single {
                        addr: self.addr,
                        perm,
                    },
                );
                heap.with_take(&self.kind, Take::unconditional(Taking { time, what }))
            }
        };
        Some((after, value))
    }

    /// What is left of the one holder when it gives `taken`.
    fn left(&self, ctx: &mut VerifyContext<'_>, taken: ChunkPerm) -> Id {
        let holder = &self.list[0];
        let has = holder.amount.to_id();
        let Some(wild) = taken.wild() else {
            return perm_sub(ctx, *holder.amount, taken.to_id()).to_id();
        };
        // A part of it that is not all: a fresh amount, which stays one term, whatever was
        // taken before.
        let shown = [&self.pc[..], &[(wild, Polarity::Positive)]].concat();
        let has_some = undrained(ctx, [holder], &self.takes, &[])[0];
        ctx.assume_all_guarded([has_some], &shown);
        let some = ctx.fresh_wildcard();
        let mut keeps = vec![expr!(ctx, { some } < r { has })];
        if let Some(gone) = self.takes.after(ctx, holder.since) {
            keeps.push(comparison(ctx, BinOp::LtR, gone, some));
        }
        ctx.assume_all_guarded(keeps, &[(has_some, Polarity::Positive)]);
        let left = amount_where(ctx, &[(wild, Polarity::Positive)], some, has);
        // Whether or not it gives something, it keeps something if it had any. Said here,
        // since the next `wildcard` asks for it, and would find it only by going through all
        // that was taken before.
        let keeps = expr!(ctx, (0 / 1) < r { left });
        ctx.assume_all_guarded([keeps], &[(has_some, Polarity::Positive)]);
        left
    }

    /// A `wildcard` of what these hold together, where `wild` holds
    /// ([`Account::assume_part_of_each`]).
    fn some_of(&self, ctx: &mut VerifyContext<'_>, wild: Id) -> ChunkPerm {
        let some = ctx.fresh_wildcard();
        let wild = [(wild, Polarity::Positive)];
        self.account(ctx).assume_part_of_each(ctx, some, &wild);
        let nothing = expr!(ctx, 0 / 1);
        ChunkPerm::leaf(amount_where(ctx, &wild, some, nothing))
    }

    /// [`Shares::value`] for a consume: a fresh value when nothing is known to
    /// hold the location (it states nothing).
    pub(super) fn resolve(&self, ctx: &mut VerifyContext<'_>) -> Value {
        self.value(ctx, None)
            .unwrap_or_else(|| Value::plain(ctx.fresh_symbolic_value(self.kind.value.clone())))
    }

    /// Whether the shares together hold a positive amount under their pc.
    pub(super) fn frames(&self, ctx: &mut VerifyContext<'_>) -> bool {
        !self.is_empty() && self.positive(ctx, Effort::Obligation)
    }

    fn positive(&self, ctx: &mut VerifyContext<'_>, effort: Effort) -> bool {
        let obligation = crate::verify::origin::Obligation::PermPositive;
        let total = self.total(ctx);
        prove_perm_positive(ctx, &total, &self.pc, effort, obligation)
    }

    /// Everything held at the address, if these are all holders ([`Account::held`]).
    pub(super) fn total(&self, ctx: &mut VerifyContext<'_>) -> PermSum {
        self.account(ctx).held(ctx)
    }

    fn account(&self, ctx: &mut VerifyContext<'_>) -> Account {
        let given = self.list.iter();
        let given = given.map(|s| (s.since, s.perm(ctx, &self.pc)));
        Account {
            given: given.collect(),
            takes: self.takes.clone(),
            pc: self.pc.clone(),
        }
    }

    /// The value at the address, `None` when nothing holds it. A single holder names it by
    /// itself if its amount is known to be positive. Not otherwise: it can be empty and still
    /// have its old value, while the location has come back with another one. In all other
    /// cases it is [`Shares::value_here`], outside of a certificate walk. A certificate names one of the
    /// holders instead: the first known to hold a positive share, with its recipe (see
    /// [`Share::recipe`]), and `None` too when no holder is known positive there.
    ///
    /// Naming one holder drops what the others hold there; their agreement is
    /// assumed in the walk ([`Shares::agree_with`]). A graft site re-derives it in
    /// its own heap.
    pub(super) fn value(
        &self,
        ctx: &mut VerifyContext<'_>,
        read_recipe: Option<&ReadRecipe>,
    ) -> Option<Value> {
        let named = match &self.list[..] {
            [] => return None,
            [holder] if holder.known_undrained(ctx, &self.takes, &self.pc) => 0,
            _ if ctx.recipe.is_none() => {
                return Some(Value::plain(self.value_here(ctx)));
            }
            holders => {
                let known =
                    |h: &Share| h.is_undrained(ctx, &self.takes, &self.pc, Effort::Obligation);
                let named = holders.iter().position(known)?;
                self.agree_with(ctx, named);
                named
            }
        };
        Some(self.value_of(ctx, &self.list[named], read_recipe))
    }

    /// What `holder` has as the value. It is the location's only where that holds a share.
    fn value_of(
        &self,
        ctx: &mut VerifyContext<'_>,
        holder: &Share,
        read_recipe: Option<&ReadRecipe>,
    ) -> Value {
        let addr_r = read_recipe.and_then(|r| r.addr.as_ref());
        Value {
            id: holder.value,
            recipe: holder.recipe(ctx, &self.kind, addr_r),
        }
    }

    /// Assume that these holders agree on the
    /// value where they have it, under the pc: a location has one value. What an exhale states
    /// before it takes from one of them, so the value survives in the others
    /// (see `amount::assume_sets_agree` for the quantified counterpart).
    ///
    /// Returns the location's value, if it was worked out for that.
    pub(super) fn assume_agreement(&self, ctx: &mut VerifyContext<'_>) -> Option<Value> {
        if self.takes.is_empty() {
            self.agree_pairwise(ctx);
            return None;
        }
        if self.list.is_empty() {
            return None;
        }
        let value = self.newest_value(ctx);
        ctx.recipe.is_none().then(|| Value::plain(value))
    }

    /// State that `a` and `b` are one value where all of `held` holds, on the paths of these
    /// holders. Whatever is said about their values goes through here.
    fn agree(&self, ctx: &mut VerifyContext<'_>, [a, b]: [Id; 2], held: &[Id]) {
        assume_agree(ctx, a, b, held, &self.pc);
    }

    /// The value at the location, outside of a certificate walk.
    fn value_here(&self, ctx: &mut VerifyContext<'_>) -> Id {
        if !self.takes.is_empty() {
            return self.newest_value(ctx);
        }
        self.agree_pairwise(ctx);
        let left = self.list.iter();
        let left = left.map(|h| h.left_of(ctx, &self.takes, &self.pc));
        let left: Vec<PermSum> = left.collect();
        // Without a named holder the value is an `ite` chain, and later obligations on it can fail
        // (`functions.rs_m_test04_get_t`, a predicate exhale 70 instructions on).
        if let Some(named) = one_positive(ctx, &left, &self.pc) {
            return self.list[named].value;
        }
        let nobody = ctx.fresh_symbolic_value(self.kind.value.clone());
        self.first_given(ctx, &self.list, nobody)
    }

    /// The value of the first of `holders` that was given something, or else `nobody`.
    fn first_given<'a>(
        &self,
        ctx: &mut VerifyContext<'_>,
        holders: impl IntoIterator<Item = &'a Share, IntoIter: DoubleEndedIterator>,
        nobody: Id,
    ) -> Id {
        holders.into_iter().rev().fold(nobody, |before, h| {
            let has = h.perm(ctx, &self.pc).to_id();
            let came = is_positive(ctx, has);
            ctx.add(Symbolic::Ite([came, h.value, before]))
        })
    }

    /// The value at a location that something may have been taken from: the one that came in last
    /// of those who were given something there. Each holder that still has something by itself has
    /// it, too.
    ///
    /// Who has something by itself is stated, not asked: the answer is not needed, and asking each
    /// holder goes through all takes for each condition in them. Only if the terms name one, its
    /// value stands for itself.
    fn newest_value(&self, ctx: &mut VerifyContext<'_>) -> Id {
        let mut newest: Vec<&Share> = self.list.iter().collect();
        newest.sort_by_key(|h| std::cmp::Reverse(h.valued));
        // Of several the oldest, so that a location which lends a share has the same value after
        // as before, also where that was only on one side of a branch.
        let oldest = newest.iter().rev();
        let left = oldest.map(|h| h.left_of(ctx, &self.takes, &self.pc));
        let left: Vec<PermSum> = left.collect();
        let named = first_known_positive(ctx, &left, &self.pc);
        let value = match (named, &newest[..]) {
            (Some(i), _) => newest[newest.len() - 1 - i].value,
            // Where nobody was given anything the value is never read: the oldest one.
            (None, [others @ .., oldest]) => {
                self.first_given(ctx, others.iter().copied(), oldest.value)
            }
            (None, []) => unreachable!("a location that nobody holds has no value"),
        };
        newest.retain(|h| ctx.egraph.find(h.value) != ctx.egraph.find(value));
        let have_it = undrained(ctx, newest.iter().copied(), &self.takes, &self.pc);
        for (h, has_it) in newest.iter().zip(have_it) {
            self.agree(ctx, [value, h.value], &[has_it]);
        }
        value
    }

    /// Any two of these agree where both hold something, if nothing was ever taken there.
    fn agree_pairwise(&self, ctx: &mut VerifyContext<'_>) {
        let held = undrained(ctx, &self.list, &TakesAt::default(), &self.pc);
        for (i, first) in self.list.iter().enumerate() {
            for (j, second) in self.list.iter().enumerate().skip(i + 1) {
                self.agree(ctx, [first.value, second.value], &[held[j], held[i]]);
            }
        }
    }

    /// In a certificate walk, the agreement between the holder `named` and every later one also
    /// known to have the current value. Assumed here, in the walk's graph.
    ///
    /// It is not recorded in the certificate: a graft site holds the same slots in
    /// its own heap, which ties their values itself (at a read that meets both, or
    /// at an exhale that takes from one, see `Heap::consume`).
    fn agree_with(&self, ctx: &mut VerifyContext<'_>, named: usize) {
        let value = self.list[named].value;
        for h in &self.list[named + 1..] {
            if ctx.egraph.find(value) != ctx.egraph.find(h.value)
                && h.is_undrained(ctx, &self.takes, &self.pc, Effort::Obligation)
            {
                self.agree(ctx, [value, h.value], &[]);
            }
        }
    }

    pub(super) fn kind(&self) -> &LocationKind {
        &self.kind
    }

    pub(super) fn pc(&self) -> &[Lit] {
        &self.pc
    }
}

/// Of each of these that it holds more at the address than all that was taken there since it came.
/// Then it has the current value.
fn undrained<'a>(
    ctx: &mut VerifyContext<'_>,
    holders: impl IntoIterator<Item = &'a Share>,
    takes: &TakesAt,
    pc: &[Lit],
) -> Vec<Id> {
    let each = holders.into_iter();
    let each = each.map(|h| (h.perm(ctx, pc), takes.after(ctx, h.since)));
    let each: Vec<_> = each.collect();
    exceed(ctx, each)
}

impl Share {
    /// The single chunk `c`, which sits at the address where `sits` holds.
    fn of(c: &Chunk, sits: Cube) -> Share {
        Share {
            amount: c.amount_held(),
            sits,
            value: c.stored_value(),
            source: ShareSource::Chunk(c.clone()),
            since: c.since(),
            valued: c.valued(),
        }
    }

    pub(super) fn at(&self) -> HolderAt {
        match &self.source {
            ShareSource::Chunk(c) => HolderAt::Chunk(c.addr),
            ShareSource::Set(i, _) => HolderAt::Set(*i),
        }
    }

    /// What it contributes to the location's total in a state under `pc`, gated by
    /// everything that conditions it and that `pc` does not say.
    pub(super) fn perm(&self, ctx: &mut VerifyContext<'_>, pc: &[Lit]) -> ChunkPerm {
        counted(ctx, &self.amount, &self.sits, pc)
    }

    fn left_of(&self, ctx: &mut VerifyContext<'_>, takes: &TakesAt, pc: &[Lit]) -> PermSum {
        PermSum {
            given: vec![self.perm(ctx, pc)],
            taken: takes.after(ctx, self.since),
        }
    }

    /// Whether [`undrained`] is known by the terms.
    fn known_undrained(&self, ctx: &mut VerifyContext<'_>, takes: &TakesAt, pc: &[Lit]) -> bool {
        self.left_of(ctx, takes, pc).known_positive(ctx, pc)
    }

    /// Whether [`undrained`] is shown under `pc`.
    fn is_undrained(
        &self,
        ctx: &mut VerifyContext<'_>,
        takes: &TakesAt,
        pc: &[Lit],
        effort: Effort,
    ) -> bool {
        let left = self.left_of(ctx, takes, pc);
        let obligation = crate::verify::origin::Obligation::PermPositive;
        prove_perm_positive(ctx, &left, pc, effort, obligation)
    }

    /// The recipe naming what it holds at the address in a certificate walk: a
    /// single chunk's own recipe, `lookup(map, addr)` for a chunk set (from its
    /// map's recipe and the address recipe `addr_r`). `None` when a part is
    /// missing.
    fn recipe(
        &self,
        ctx: &mut VerifyContext<'_>,
        kind: &LocationKind,
        addr_r: Option<&Val>,
    ) -> Option<Val> {
        match &self.source {
            ShareSource::Chunk(c) => c.recipe().cloned(),
            ShareSource::Set(_, set) => {
                let map_r = set.value_map.recipe.as_ref()?;
                Some(Map(kind).read_recipe(ctx, map_r, addr_r?))
            }
        }
    }
}

/// `heap` with `rest` in place of the single chunk at its address, or without that one
/// when nothing is left where it is held.
fn with_remainder(ctx: &VerifyContext<'_>, heap: Heap, kind: &LocationKind, rest: Chunk) -> Heap {
    let held = rest.amount_held();
    match is_nothing(ctx, held.to_id(), held.presence()) {
        true => heap.without_chunk(kind, rest.addr),
        false => heap.with_chunk(kind, rest),
    }
}
