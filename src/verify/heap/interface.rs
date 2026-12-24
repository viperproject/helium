//! The heap as the body walks (`declaration`, `eval`) see it.
//!
//! Everything a walk does to a heap goes through the methods here:
//!
//! | operation                 | method                 |
//! |---------------------------|------------------------|
//! | read a location           | [`Heap::read`], [`Heap::framing`], [`Heap::covering_holder`] |
//! | `perm(loc)`               | [`Heap::perm`]         |
//! | add permission            | [`Heap::produce`]      |
//! | take permission / frame   | [`Heap::consume`]      |
//! | field write               | [`Heap::write`]        |
//! | branch join, heap sum     | [`Heap::merge`], [`Heap::union`] |
//!
//! Every method here takes the `pc` of the instruction that uses the heap, which
//! inside a block is only the delta past the block's cube. Each one first makes
//! it the **effective** pc, the heap's region and `pc` ([`Heap::effective_pc`]),
//! and everything below works under that, or under the region alone for what the
//! heap holds anywhere in it ([`Heap`]). A fact that is stated under the delta
//! alone would hold in every block, also where this heap does not exist
//! (`failing/value_from_chunk_without_permission/summary_cross_branch_leak.vpr`).
//!
//! [`Heap::produce`] and [`Heap::consume`] take an [`Access`]: one location
//! (`acc(e.f, p)`) or a quantified chunk set (`forall xs :: c ==> acc(e.f, p)`).
//! A read's value ([`Heap::read`]) and the permission that frames it
//! ([`Heap::framing`]) are decided by the same holders, and a consume hands
//! back the value it took, so a value always comes from the holders whose
//! permission was checked.
//!
//! How a location is held is the business of the modules behind this one:
//!
//! | module                   | what                                              |
//! |--------------------------|---------------------------------------------------|
//! | `cond`                   | conditions: [`Cube`](super::cond::Cube)s of literals |
//! | `holder`                 | what a heap holds: a body under a presence cube (single chunks, chunk sets, what was taken from a set) |
//! | `view`                   | a heap under a pc: who holds a location (`Shares`), the total, the value, taking from them |
//! | `agree`                  | a location has one value: the agreement between holders (at merge, read, and exhale) |
//! | `value`                  | a new [`Value`] from held ones (join, sum, write), its recipe mirrored once |
//! | `algebra`                | amounts (`perm`), the consume ladder, produce, join and sum of heaps, location axioms |
//! | `quantified_permissions` | chunk sets: injectivity, inverses, a set's amount at an address, containment |

use crate::verify::egraph::Id;
use std::rc::Rc;

use crate::verify::context::{Effort, VerifyContext};
use crate::verify::error::VerifyError;
use crate::verify::heap::algebra::{
    Demand, PermSum, find_chunk_consolidated, heap_union, known_positive, merge_heaps, perm_value,
    prove_perm_positive, prove_perm_write, settle, subtract_location, union_heaps,
    with_room_for_set,
};
use crate::verify::heap::amount;
use crate::verify::heap::quantified_permissions::{
    covered_by_sum, find_covering_qp, lies_within, mint_wildcard, quant_chunk_from_caps,
    take_from_qp, take_spread,
};
use crate::verify::heap::value::{Map, Scalar};
use crate::verify::heap::view::{HolderAt, Shares};
use crate::verify::heap::{Chunk, ChunkPerm, Heap, LocationKind, Scale};
use crate::verify::lang::FuncId;
use crate::verify::origin::Obligation;
use crate::verify::quant::Resolved;
use crate::vmir::{self, Polarity, Type, Val};

/// One location: its kind and its address.
#[derive(Clone, Debug)]
pub(crate) struct Loc {
    pub(crate) kind: LocationKind,
    pub(crate) addr: Id,
}

/// A value in the heap together with its certificate provenance: the recipe
/// a resource or function body walk names it by (`None` outside one).
#[derive(Clone, Debug)]
pub(crate) struct Value {
    pub(crate) id: Id,
    pub(crate) recipe: Option<Val>,
}

impl Value {
    /// A value without provenance (a method body, or a fresh value).
    pub(crate) fn plain(id: Id) -> Self {
        Value { id, recipe: None }
    }
}

/// A read's recipe-space context in a certificate walk (see [`Heap::read`]).
#[derive(Clone, Debug, Default)]
pub(crate) struct ReadRecipe {
    /// The address's recipe: a value read from a chunk set is named
    /// `lookup(map, addr)` by it. `None` when the address has none.
    pub(crate) addr: Option<Val>,
}

/// In a certificate walk, where a single chunk is held, as recipes: a value picked among
/// it and other holders is named by them (`heap::value`, `heap::spread`). A chunk has none
/// outside such a walk, or where the walk has no recipe for one of them.
#[derive(Debug, Clone)]
pub(crate) struct HeldRecipe {
    /// The chunk's address.
    pub(crate) addr: Val,
    /// That its amount is positive.
    pub(crate) positive: Val,
}

/// What [`Heap::produce`] adds and [`Heap::consume`] takes.
pub(crate) enum Access {
    /// `acc(loc, perm)`. A produce keeps `held` with the chunk, a consume ignores it.
    Single {
        loc: Loc,
        perm: ChunkPerm,
        held: Option<Box<HeldRecipe>>,
    },
    /// A quantified permission, its captured temps resolved.
    Set(QuantSpec),
}

/// What a chunk set's body captures from where it was stated: the values of
/// the enclosing temps it mentions (`QuantChunks::free_temps`), and what
/// stands for each enclosing heap read and heap-dependent call ([`Resolved`]). Fixed when
/// the set is stated, so a later lookup re-evaluates the body exactly as then.
#[derive(Debug, Clone)]
pub(crate) struct Captures {
    pub(crate) temps: Rc<[(usize, Id)]>,
    /// In a certificate walk, the recipe of each of `temps`, in order: what
    /// names the set's captures in the certificate, so a term built over them
    /// can be stated there too ([`Self::cap_recipes`]). `None` outside a
    /// certificate walk and when a temp has none.
    pub(crate) temp_recipes: Option<Rc<[Val]>>,
    pub(crate) reads: Resolved,
    /// What the calls of the body were checked under besides the path condition
    /// of the set: the conditions in front of it in its contract. Empty for a set
    /// stated directly in the body being verified: its conditions are in the path
    /// condition.
    pub(crate) guards: Rc<[(Id, Polarity)]>,
    /// A held set whose amount is a `wildcard`: the fresh function `W` over
    /// its locations, minted when it is produced. Its amount at location `l`
    /// is `W(l)`, positive, and the same at every lookup: one unknown amount
    /// per location, not one shared by all. `None` for a set without a
    /// wildcard, and for a demand.
    pub(crate) wildcard: Option<FuncId>,
    /// A set produced by an `unfold` (or an `unfolding`), or demanded by a
    /// `fold`, at an amount `s` other than `1` of a predicate whose body holds
    /// it: its amount at a binding is `s · p(xs)`. `None` is `1`. A demand at
    /// a `wildcard` scale is a wildcard take ([`Self::wildcard`]).
    pub(crate) scale: Option<Scale>,
    /// A set that is a slot of a predicate or of a function's precondition: the term that
    /// names its locations (`heap::restrict`), if it names them wherever the captures have
    /// their values, and not only under the set's path condition.
    pub(crate) locs: Option<Value>,
}

impl FromIterator<(usize, Id)> for Captures {
    /// The captured temps of a body whose heap reads are not resolved (yet).
    fn from_iter<I: IntoIterator<Item = (usize, Id)>>(temps: I) -> Self {
        Captures {
            temps: temps.into_iter().collect(),
            temp_recipes: None,
            reads: Resolved::default(),
            guards: Rc::default(),
            wildcard: None,
            scale: None,
            locs: None,
        }
    }
}

impl Captures {
    /// Every captured e-class, in [`crate::verify::quant::Canonical`]'s slot
    /// order: the temps, then the read and call stand-ins.
    pub(crate) fn cap_ids(&self) -> Vec<Id> {
        let temps = self.temps.iter().map(|&(_, id)| id);
        temps.chain(self.reads.cap_ids()).collect()
    }

    /// The recipe of every capture, in [`Self::cap_ids`] order; `None` unless
    /// each has one.
    pub(crate) fn cap_recipes(&self) -> Option<Vec<Val>> {
        let temps = self.temp_recipes.as_ref()?.iter().cloned().map(Some);
        temps.chain(self.reads.cap_recipes()).collect()
    }
}

/// A quantified permission `forall xs :: c(xs) ==> acc(e(xs).f, p(xs))` ready
/// to be added or taken: the body plus what it captures.
#[derive(Clone)]
pub(crate) struct QuantSpec {
    pub(crate) q: Rc<vmir::QuantChunks>,
    pub(crate) caps: Captures,
    /// What is still to be proven of it before it is added or taken.
    pub(crate) check: QpCheck,
}

impl QuantSpec {
    pub(crate) fn kind(&self) -> LocationKind {
        LocationKind::from_addr_type(&self.q.loc_ty).expect("QP loc_ty must be Addr")
    }
}

/// What is still to be proven of a chunk set's well-formedness before it is
/// added or taken (see `quantified_permissions`: well-definedness of the body,
/// a non-negative amount, receiver injectivity).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum QpCheck {
    /// All of it, under the operation's path condition: a set stated in the
    /// program here (an inhale, an exhale, a contract or resource body walked
    /// as code).
    Body,
    /// Check definedness and non-negativity. The encoding guarantees
    /// injectivity on this inhale, even when there is no inverse trigger.
    InhaleAssumingInjectivity,
    /// Injectivity only: a footprint slot *consumed* at a call site. Its
    /// well-definedness and amount were proven for arbitrary arguments when
    /// the resource was checked, under its earlier conjuncts, which the consume
    /// asserts after the slots. Injectivity must still be proven here: an
    /// inverse axiom for a non-injective receiver would make that assertion
    /// vacuous.
    Injectivity,
    /// A slot produced from a resource inherits its certificate under the
    /// body's earlier conjuncts. The certificate can rely on the encoding's
    /// injectivity premise. Never valid for a consume (see [`QpCheck::Injectivity`]).
    Established,
}

/// How [`Heap::consume`] treats what it finds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum ConsumeMode {
    /// Take the permission away.
    Take,
    /// Only check that it is held (a heap-dependent function's precondition):
    /// the heap is returned unchanged. For a single location the demanded
    /// permission is a presence indicator: wherever it is positive, the heap
    /// must hold a positive share.
    Frame,
}

/// Which holders of a heap frame a demanded chunk set (see
/// [`Heap::frame_set`]): one held set by itself (its index), or `None` when
/// only all holders together do (a spread map then stands for its values).
#[derive(Clone, Copy, Debug)]
pub(crate) struct SetCover(pub(super) Option<usize>);

/// A demanded chunk set, ready to be framed or taken (see `Heap::demand`).
struct SetDemand {
    kind: LocationKind,
    exhaled: super::QuantChunk,
    wild: bool,
    cover: Option<usize>,
}

/// The holders of one read's location, decided once under its pc: whether
/// they frame the read and the value it reads come from the same decision, so
/// the framing check and the read do not each prove positivity again.
pub(crate) struct Framing(Shares, Heap, Id);

impl Framing {
    /// Whether the holders together hold a positive share (the read is framed).
    pub(crate) fn frames(&self, ctx: &mut VerifyContext<'_>) -> bool {
        self.0.frames(ctx)
    }

    /// The value read, as [`Heap::read`] resolves it.
    pub(crate) fn value(
        &self,
        ctx: &mut VerifyContext<'_>,
        read_recipe: Option<&ReadRecipe>,
    ) -> Result<Option<Value>, VerifyError> {
        self.1.value_of(ctx, &self.0, self.2, read_recipe)
    }
}

impl Heap {
    /// The holders that frame `loc` ([`View::shares`]), as a [`Framing`]: it
    /// decides the read's framing and gives its value, the same as
    /// [`Heap::read`]. For the exact amount see [`Heap::perm`].
    pub(crate) fn framing(
        &self,
        ctx: &mut VerifyContext<'_>,
        loc: &Loc,
        pc: &[(Id, Polarity)],
    ) -> Result<Framing, VerifyError> {
        let pc = &self.effective_pc(ctx, pc)[..];
        let shares = self.view(pc).shares(ctx, &loc.kind, loc.addr)?;
        Ok(Framing(shares, self.clone(), loc.addr))
    }

    /// The value at `loc`, `None` when nothing is known to hold it. Decided by
    /// the same holders as [`Heap::framing_perm`]. `read_recipe` is the read's
    /// recipe-space context in a certificate walk (see [`ReadRecipe`]): it names
    /// a value read from a chunk set, and guards the agreement between holders
    /// that the walk records for its certificate.
    pub(crate) fn read(
        &self,
        ctx: &mut VerifyContext<'_>,
        loc: &Loc,
        pc: &[(Id, Polarity)],
        read_recipe: Option<&ReadRecipe>,
    ) -> Result<Option<Value>, VerifyError> {
        let pc = &self.effective_pc(ctx, pc)[..];
        let shares = self.view(pc).shares(ctx, &loc.kind, loc.addr)?;
        self.value_of(ctx, &shares, loc.addr, read_recipe)
    }

    /// The value `shares`, this heap's holders at `addr`, give a read. In a
    /// certificate walk a location no single holder is known to frame, only
    /// several together, reads `lookup(F, addr)` with `F` their spread map
    /// ([`Heap::spread_map`]), when that map has a recipe.
    fn value_of(
        &self,
        ctx: &mut VerifyContext<'_>,
        shares: &Shares,
        addr: Id,
        read_recipe: Option<&ReadRecipe>,
    ) -> Result<Option<Value>, VerifyError> {
        if let Some(v) = shares.value(ctx, read_recipe) {
            return Ok(Some(v));
        }
        let Some(addr_r) = read_recipe.and_then(|r| r.addr.as_ref()) else {
            return Ok(None);
        };
        let kind = shares.kind();
        let Value {
            id,
            recipe: Some(map_r),
        } = self.spread_map(ctx, kind, shares.pc())?
        else {
            return Ok(None);
        };
        let map = Map(kind);
        let recipe = Some(map.read_recipe(ctx, &map_r, addr_r));
        Ok(Some(Value {
            id: map.read_at(ctx, id, addr),
            recipe,
        }))
    }

    /// The one holder that frames a read of `loc` on its own: the first of the
    /// [`Heap::read`] holders whose share is positive under `pc`, with its value
    /// there. `Ok(None)` when only several holders together frame it;
    /// `InsufficientPermission` when they do not.
    pub(super) fn covering_holder(
        &self,
        ctx: &mut VerifyContext<'_>,
        loc: &Loc,
        pc: &[(Id, Polarity)],
    ) -> Result<Option<(HolderAt, Id)>, VerifyError> {
        let pc = &self.effective_pc(ctx, pc)[..];
        let shares = self.view(pc).all_shares(ctx, &loc.kind, loc.addr)?;
        // A probe per share: all but the covering one are expected to fail,
        // and with none the spread map stands for the value.
        if let Some(s) = shares.iter().find(|s| {
            prove_perm_positive(
                ctx,
                &PermSum::of(&s.perm),
                pc,
                Effort::Probe,
                crate::verify::origin::Obligation::PermPositive,
            )
        }) {
            return Ok(Some((s.at, s.value)));
        }
        match prove_perm_positive(
            ctx,
            &shares.total(),
            pc,
            Effort::Obligation,
            crate::verify::origin::Obligation::PermPositive,
        ) {
            true => Ok(None),
            false => Err(VerifyError::InsufficientPermission),
        }
    }

    /// `perm(loc)`: exactly the permission this heap holds at `loc`, the sum
    /// over every single chunk and chunk set that may hold it, as a term.
    pub(crate) fn perm(
        &self,
        ctx: &mut VerifyContext<'_>,
        loc: &Loc,
        pc: &[(Id, Polarity)],
    ) -> Result<Id, VerifyError> {
        let pc = &self.effective_pc(ctx, pc)[..];
        let total = self.view(pc).all_shares(ctx, &loc.kind, loc.addr)?.total();
        Ok(perm_value(ctx, &total))
    }

    /// Add `access` holding `value` (a location's value, or a chunk set's value
    /// map). Its amount says itself when it is held, relative to this heap's region (see
    /// [`Heap`]); `pc` is for the checks of a quantified permission.
    pub(crate) fn produce(
        &self,
        ctx: &mut VerifyContext<'_>,
        access: Access,
        value: Value,
        pc: &[(Id, Polarity)],
    ) -> Result<Heap, VerifyError> {
        let pc = &self.effective_pc(ctx, pc)[..];
        match access {
            Access::Single { loc, perm, held } => {
                let chunk = Chunk::new_perm(loc.addr, perm, held, value);
                Ok(heap_union(ctx, self, &loc.kind, chunk))
            }
            Access::Set(mut spec) => {
                let kind = spec.kind();
                if spec.q.body.contains_wc_permission() {
                    spec.caps.wildcard = Some(mint_wildcard(ctx, &spec.q));
                }
                if spec.check == QpCheck::Body && ctx.config.prover.assume_injectivity_on_inhale {
                    spec.check = QpCheck::InhaleAssumingInjectivity;
                }
                crate::verify::qp_trace::qp_set(ctx, "produce", &spec.q, &spec.caps, spec.check);
                let set = quant_chunk_from_caps(ctx, &spec.q, spec.caps, pc, value, spec.check)?;
                let heap = with_room_for_set(ctx, self, &kind, set);
                crate::verify::qp_trace::note(|| {
                    format!(
                        "produced: now {} set(s) of this kind",
                        heap.qp_chunks_of(&kind).len()
                    )
                });
                Ok(heap)
            }
        }
    }

    /// This heap with what its chunk sets of `kinds` gave away, and is held again, back in
    /// them (`algebra::combine::settle`). An instruction that brings permission in hands on
    /// the settled heap. A set that got something back has a new map, so whoever settled a
    /// heap on its own, a call as well as a read, would see a value of its own.
    pub(crate) fn settled<'k>(
        &self,
        ctx: &mut VerifyContext<'_>,
        kinds: impl IntoIterator<Item = &'k LocationKind>,
    ) -> Heap {
        kinds
            .into_iter()
            .fold(self.clone(), |h, kind| settle(ctx, &h, kind))
    }

    /// Take `access` from this heap under `pc` (or, in [`ConsumeMode::Frame`],
    /// only check that it is held). Returns the heap after and the value that
    /// was held: a location's value, or the covering chunk set's value map. It means
    /// something only where the amount is positive: where nothing is asked for, it can
    /// be the value left in a chunk that holds nothing any more.
    pub(crate) fn consume(
        &self,
        ctx: &mut VerifyContext<'_>,
        access: Access,
        mode: ConsumeMode,
        pc: &[(Id, Polarity)],
    ) -> Result<(Heap, Value), VerifyError> {
        let pc = &self.effective_pc(ctx, pc)[..];
        match access {
            Access::Single { loc, perm, .. } => match mode {
                ConsumeMode::Take => {
                    // Before a holder gives up its share, its value is tied to
                    // every other holder there: a chunk set, or a single chunk that
                    // is there only under the pc. The read of the location has done
                    // that for single chunks, except where it was read only where
                    // something is taken: then one holder may have been enough.
                    let view = self.view(pc);
                    let amount = perm.to_id(ctx);
                    if !self.qp_chunks_of(&loc.kind).is_empty() {
                        view.all_shares(ctx, &loc.kind, loc.addr)?
                            .assume_agreement(ctx);
                    } else if !known_positive(ctx, amount, pc) {
                        view.shares(ctx, &loc.kind, loc.addr)?.assume_agreement(ctx);
                    }
                    self.take_single(ctx, &loc, perm, pc)
                }
                ConsumeMode::Frame => self.frame_single(ctx, &loc, perm, pc),
            },
            Access::Set(spec) => match mode {
                ConsumeMode::Frame => {
                    let (_, value) = self.frame_set(ctx, spec, pc)?;
                    Ok((self.clone(), value))
                }
                ConsumeMode::Take => self.take_set(ctx, spec, pc),
            },
        }
    }

    /// [`Heap::consume`] of a chunk set in [`ConsumeMode::Frame`], and which
    /// holders frame it ([`SetCover`]): the heap is unchanged, so the cover
    /// names a holder of this very heap.
    pub(crate) fn frame_set(
        &self,
        ctx: &mut VerifyContext<'_>,
        spec: QuantSpec,
        pc: &[(Id, Polarity)],
    ) -> Result<(SetCover, Value), VerifyError> {
        let pc = &self.effective_pc(ctx, pc)[..];
        let d = self.demand(ctx, spec, ConsumeMode::Frame, pc)?;
        let value = match d.cover {
            Some(i) => self.covering_map(ctx, &d.kind, i),
            None => self.spread_map(ctx, &d.kind, pc)?,
        };
        Ok((SetCover(d.cover), value))
    }

    /// The locations of the set that `cover` of this heap was produced as
    /// ([`Captures::locs`]), if those of `spec`, whose calls are checked under `pc`, are
    /// among them wherever the current block is reached. (The prover always assumes the
    /// block's cube.) That is a question about two sets of locations. What the heap holds,
    /// and where, does not matter.
    pub(crate) fn part_of(
        &self,
        ctx: &mut VerifyContext<'_>,
        cover: SetCover,
        spec: &QuantSpec,
        pc: &[(Id, Polarity)],
    ) -> Result<Option<Value>, VerifyError> {
        let (Some(i), Some(part)) = (cover.0, &spec.caps.locs) else {
            return Ok(None);
        };
        let holder = &self.qp_chunks_of(&spec.kind())[i];
        let Some(all) = &holder.caps.locs else {
            return Ok(None);
        };
        let known = ctx.egraph.find(part.id) == ctx.egraph.find(all.id)
            || lies_within(ctx, &spec.q, &spec.caps, pc, holder)?;
        Ok(known.then(|| all.clone()))
    }

    /// [`Heap::consume`] of a chunk set in [`ConsumeMode::Take`], under the
    /// effective `pc`.
    fn take_set(
        &self,
        ctx: &mut VerifyContext<'_>,
        spec: QuantSpec,
        pc: &[(Id, Polarity)],
    ) -> Result<(Heap, Value), VerifyError> {
        let SetDemand {
            kind,
            mut exhaled,
            wild,
            cover,
        } = self.demand(ctx, spec, ConsumeMode::Take, pc)?;
        if wild {
            // What leaves: `D(l)`, fresh and positive, bounded by what the
            // covering set (`qp_perm_at`) or all holders together (`share_at`)
            // held where it is read.
            exhaled.caps.wildcard = Some(mint_wildcard(ctx, &exhaled.q));
        }
        let Some(i) = cover else {
            let value = self.spread_map(ctx, &kind, pc)?;
            // Every set may give: each is tied to the others before the take.
            // Its debits record the heap before it.
            let n = self.qp_chunks_of(&kind).len();
            self.hand_over(ctx, &kind, 0..n, pc)?;
            let heap = take_spread(ctx, self, &kind, exhaled)?;
            return Ok((heap, value));
        };
        let value = self.covering_map(ctx, &kind, i);
        // Before the take: it may drop set `i` and shift the indices of the
        // others.
        self.hand_over(ctx, &kind, i..i + 1, pc)?;
        Ok((take_from_qp(ctx, self, &kind, i, exhaled), value))
    }

    /// The demanded set `spec` under the effective `pc`, and which holders
    /// cover it: the first held set that covers it by itself, or `None` when
    /// only all holders together do. `InsufficientPermission` when not even
    /// they do.
    fn demand(
        &self,
        ctx: &mut VerifyContext<'_>,
        spec: QuantSpec,
        mode: ConsumeMode,
        pc: &[(Id, Polarity)],
    ) -> Result<SetDemand, VerifyError> {
        assert!(
            matches!(spec.check, QpCheck::Body | QpCheck::Injectivity),
            "a consumed chunk set must have its injectivity checked"
        );
        // A wildcard demand asks for a positive share
        // (`WildcardAsks::AnyShare`); a take then debits a fresh amount below
        // what the covering set held (`Captures::wildcard`). A body at a
        // `wildcard` scale (`fold acc(P(..), wildcard)`) is one too: `scaled`
        // marks its every leaf wild, and the take is bounded the same way.
        let wild =
            spec.q.body.contains_wc_permission() || spec.caps.scale.is_some_and(Scale::is_wildcard);
        let kind = spec.kind();
        // The exhaled set's values are the covering set's (an exhale changes
        // no value), known only once one is found below; until then it
        // carries a placeholder map that is never read.
        let placeholder = ctx.fresh_symbolic_value(Type::ValueMap(Box::new(spec.q.loc_ty.clone())));
        crate::verify::qp_trace::qp_set(
            ctx,
            match mode {
                ConsumeMode::Take => "consume",
                ConsumeMode::Frame => "frame",
            },
            &spec.q,
            &spec.caps,
            spec.check,
        );
        let exhaled = quant_chunk_from_caps(
            ctx,
            &spec.q,
            spec.caps,
            pc,
            Value::plain(placeholder),
            spec.check,
        )?;
        let mut cover = find_covering_qp(ctx, self, &kind, &exhaled)?;
        if cover.is_none() {
            // No single set covers it: try all holders together.
            let n = self.qp_chunks_of(&kind).len();
            let n_points = self.chunks_of(&kind).len();
            if !covered_by_sum(ctx, self, &kind, &exhaled)? {
                crate::verify::qp_trace::note(|| {
                    format!(
                        "no single set covers it, nor all {n} set(s) and {n_points} chunk(s) together: insufficient permission"
                    )
                });
                return Err(VerifyError::InsufficientPermission);
            }
            crate::verify::qp_trace::note(|| {
                format!(
                    "no single set covers it; covered by all {n} set(s) and {n_points} chunk(s) together (spread)"
                )
            });
            // Together is alone if there is only one: `covered_by_sum` tries harder.
            if (n, n_points) == (1, 0) {
                cover = Some(0);
            }
        }
        Ok(SetDemand {
            kind,
            exhaled,
            wild,
            cover,
        })
    }

    /// The values of a demand that held set `i` of `kind` covers: its value
    /// map.
    fn covering_map(&self, ctx: &mut VerifyContext<'_>, kind: &LocationKind, i: usize) -> Value {
        let held = &self.qp_chunks_of(kind)[i];
        crate::verify::qp_trace::note(|| {
            format!(
                "covered by held set #{i} of {}; value map {}",
                self.qp_chunks_of(kind).len(),
                crate::verify::qp_trace::eclass(ctx, held.value_map.id)
            )
        });
        held.value_map.clone()
    }

    /// The values of a demand only all holders of `kind` cover together: a
    /// map made for this demand alone (`spread`).
    fn spread_map(
        &self,
        ctx: &mut VerifyContext<'_>,
        kind: &LocationKind,
        pc: &[(Id, Polarity)],
    ) -> Result<Value, VerifyError> {
        let value = crate::verify::heap::spread::spread_value(ctx, self, kind, pc)?;
        crate::verify::qp_trace::note(|| {
            format!(
                "values: a spread map over all holders{}",
                if value.recipe.is_some() {
                    ", with a recipe"
                } else {
                    ""
                }
            )
        });
        Ok(value)
    }

    /// `loc := value`: needs write permission at `loc`, summed over its
    /// holders, and gives every holder the new value (a single chunk that only
    /// may alias `loc` takes it where it does). Permissions are unchanged.
    pub(crate) fn write(
        &self,
        ctx: &mut VerifyContext<'_>,
        loc: &Loc,
        value: Id,
        pc: &[(Id, Polarity)],
    ) -> Result<Heap, VerifyError> {
        let pc = &self.effective_pc(ctx, pc)[..];
        // The common case: one chunk sits exactly at `loc` with write permission.
        if let Some(mut c) = self.chunk(&loc.kind, loc.addr).cloned() {
            let perm = PermSum::of(&c.gated_perm(ctx));
            // A probe: on `false` the sum over every holder is asked below.
            if prove_perm_write(ctx, &perm, &loc.kind.bound, pc, Effort::Probe) {
                let new = c
                    .value()
                    .written(ctx, &Scalar { addr: c.addr }, loc.addr, value);
                c.set_value(new);
                return Ok(self.with_chunk(&loc.kind, c));
            }
        }
        let holders = self.view(pc).all_shares(ctx, &loc.kind, loc.addr)?;
        let total = holders.total();
        if !prove_perm_write(ctx, &total, &loc.kind.bound, pc, Effort::Obligation) {
            return Err(VerifyError::InsufficientPermission);
        }
        // Every holder of the location stores the new value at it, in its own
        // representation (`value::Repr`).
        let mut heap = self.clone();
        for h in holders.iter() {
            match h.at {
                HolderAt::Chunk(at) => {
                    let mut c = self
                        .chunk(&loc.kind, at)
                        .expect("a share's chunk is held")
                        .clone();
                    let new = c
                        .value()
                        .written(ctx, &Scalar { addr: c.addr }, loc.addr, value);
                    c.set_value(new);
                    heap = heap.with_chunk(&loc.kind, c);
                }
                HolderAt::Set(i) => {
                    let mut set = heap.qp_chunks_of(&loc.kind)[i].clone();
                    set.value_map = set.value_map.written(ctx, &Map(&loc.kind), loc.addr, value);
                    heap = heap.with_qp_chunk_replaced(&loc.kind, i, set);
                }
            }
        }
        Ok(heap)
    }

    /// The heap after a branch: `then` where `cond` holds, `els` elsewhere.
    /// Chunk sets are kept from both arms, each under its arm's literal.
    /// `region` is the join block's cube. The arms are taken as built, not
    /// rehomed: appending each arm's literal is the rehoming.
    pub(crate) fn merge(
        ctx: &mut VerifyContext<'_>,
        cond: Id,
        then: &Heap,
        els: &Heap,
        region: &[(Id, Polarity)],
    ) -> Heap {
        merge_heaps(ctx, cond, then, els, region)
    }

    /// The sum of two heaps held at once.
    ///
    /// A location or chunk set given back to the set it was taken from cancels that take
    /// (`algebra::combine::settle`); everything else is kept as it is.
    pub(crate) fn union(
        &self,
        ctx: &mut VerifyContext<'_>,
        other: &Heap,
        pc: &[(Id, Polarity)],
    ) -> Heap {
        let pc = &self.effective_pc(ctx, pc)[..];
        union_heaps(ctx, self, other, pc)
    }

    /// For an exhale of a chunk set that takes from this heap's sets `givers`
    /// (of `kind`) under `pc`: what they hold is tied to every other holder
    /// before any of it is forgotten.
    ///
    /// - Each single chunk of the kind agrees, at its own address, with every
    ///   holder there ([`Shares::assume_agreement`]): ground, stated now.
    /// - Each giver agrees with every other set wherever both hold a positive
    ///   amount, under `pc`: one quantified fact per pair
    ///   ([`amount::assume_sets_agree`]), over the sets as they are now, before
    ///   the take, so what either gave up earlier is already accounted for. It
    ///   stays true after: it is about their maps and amounts at this moment.
    fn hand_over(
        &self,
        ctx: &mut VerifyContext<'_>,
        kind: &LocationKind,
        givers: std::ops::Range<usize>,
        pc: &[(Id, Polarity)],
    ) -> Result<(), VerifyError> {
        for c in self.chunks_of(kind) {
            self.view(pc)
                .all_shares(ctx, kind, c.addr)?
                .assume_agreement(ctx);
        }
        let sets = self.qp_chunks_of(kind);
        for g in givers.clone() {
            for (j, kept) in sets.iter().enumerate() {
                // Each unordered pair once: agreement is symmetric, so a pair
                // of two givers was stated with the earlier one as giver.
                if j == g || (givers.contains(&j) && j < g) {
                    continue;
                }
                amount::assume_sets_agree(ctx, kind, &sets[g], kept, pc)?;
            }
        }
        Ok(())
    }

    /// [`Heap::consume`] of one location: the permission is taken (from the
    /// single chunks, else from the chunk sets) and the value handed back is
    /// the one the take resolved from the holders it took from.
    fn take_single(
        &self,
        ctx: &mut VerifyContext<'_>,
        loc: &Loc,
        perm: ChunkPerm,
        pc: &[(Id, Polarity)],
    ) -> Result<(Heap, Value), VerifyError> {
        let demand = if perm.has_wild() {
            Demand::Wildcard
        } else {
            Demand::Concrete
        };
        subtract_location(ctx, self, &loc.kind, loc.addr, perm, pc, demand)
    }

    /// [`Heap::consume`] of one location in [`ConsumeMode::Frame`]: `presence`
    /// says where the location is demanded (`0 < presence`); there the heap must
    /// hold a positive share. Nothing is taken.
    fn frame_single(
        &self,
        ctx: &mut VerifyContext<'_>,
        loc: &Loc,
        presence: ChunkPerm,
        pc: &[(Id, Polarity)],
    ) -> Result<(Heap, Value), VerifyError> {
        let guard = presence.is_held(ctx);
        let mut under_guard = pc.to_vec();
        under_guard.push((guard, Polarity::Positive));
        // The chunk at the address on ground, when there is one: `guard ⇒ 0 <
        // held`, proven per leaf (the held `Select` is never materialized).
        let (_, existing) = find_chunk_consolidated(ctx, self, &loc.kind, loc.addr, true);
        let framed = existing.is_some_and(|c| {
            let held = PermSum::of(&c.gated_perm(ctx));
            prove_perm_positive(
                ctx,
                &held,
                &under_guard,
                Effort::Probe,
                Obligation::PermPositive,
            )
        }) || {
            let holders = self.view(pc).all_shares(ctx, &loc.kind, loc.addr)?;
            !holders.is_empty() && {
                let total = holders.total();
                prove_perm_positive(
                    ctx,
                    &total,
                    &under_guard,
                    Effort::Obligation,
                    Obligation::PermPositive,
                )
            }
        } || {
            let not_guard = expr!(ctx, not { guard });
            ctx.prove_under_pc(not_guard, pc, Effort::Obligation, Obligation::GuardAbsent)
        };
        if !framed {
            return Err(VerifyError::InsufficientPermission);
        }
        // The value of the location as its holders resolve it, as for a read: a
        // chunk that matched on ground but holds nothing here does not name it.
        let value = self
            .view(pc)
            .shares(ctx, &loc.kind, loc.addr)?
            .resolve(ctx, None);
        Ok((self.clone(), value))
    }
}
