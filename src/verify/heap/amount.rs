//! A held chunk set's **exact amount** at a location, as a term over a bound
//! location `at`: what [`qp_perm_at`] computes at one ground address, built
//! once for every address, so a quantified fact can be conditional on it.
//!
//! ```text
//! amount(set, at) = presence ? (body(set, at) − Σ_d debit_d(at)) : 0
//! body(set, at)   = s · A(cs, at)
//! A(cs, at)      == ite(e(inv(cs, at)) == at, p(inv(cs, at)), 0)  (definition)
//! debit_d(at)     = presence_d ? taken_d(at) : 0
//!   Set(t)          amount(t, at)
//!   Single(a, p)    ite(a == at, p, 0)
//!   Share(d, h, j)  greedy take of holder j of h: rem_0 = amount(d, at),
//!                   take_k = ite(hold_k < rem_k, hold_k, rem_k),
//!                   rem_k+1 = rem_k − take_k
//! ```
//!
//! `A` is minted once per set body (its inverses and wildcard function, which
//! fix the body; [`amount_fn`]) with its definition, a quantifier over its
//! captures `cs`. Every other part is spelled out over ground arguments (the
//! captures, presence literals, debited addresses and amounts, the single
//! chunks of a heap a share was split over), collected by a [`Builder`].
//!
//! # Soundness
//!
//! A fact conditional on `0 < amount(set, at)` (a spread map's choice of
//! holder, an agreement between two sets) is only as sound as the amount is
//! exact: one that is positive where the set holds nothing would tie the set's
//! stale values to live ones. Every case above mirrors [`qp_perm_at`] and the
//! parts it calls ([`super::view::View::all_shares`],
//! `Shares::greedy_takes`, [`ChunkPerm::gate`], `gate_at`), which is the
//! amount the heap checks and takes with. Two of them prune what they sum,
//! both exactly where the pruned part is `0`:
//! - a single chunk whose address is known distinct from the location, or whose
//!   presence the pc excludes, is skipped by `chunk_share_at`; here it is kept
//!   as `ite(c == at, presence ? p : 0, 0)`, which is `0` there too;
//! - a share is recomputed under the exhale's pc, as the debit itself is: the
//!   set it is recorded on exists only where that pc holds.
//!
//! What a wildcard take is bounded by (`bound_wildcard_take`) is a fact about
//! its fresh amount, not part of the amount, and is not restated here: without
//! it a positivity may stay undecided, never wrong.
//!
//! `HELIUM_CHECK_AMOUNTS` checks the mirror at every address a set is read at:
//! the term here, evaluated there, against [`qp_perm_at`] ([`check`]).
//!
//! [`qp_perm_at`]: super::quantified_permissions::qp_perm_at

use crate::verify::egraph::Id;
use std::rc::Rc;

use crate::dhash::HashMap;
use crate::verify::context::{Effort, VerifyContext};
use crate::verify::error::VerifyError;
use crate::verify::heap::cond::Lit;
use crate::verify::heap::holder::Holder;
use crate::verify::heap::quantified_permissions::{and, qp_perm_at};
use crate::verify::heap::{Heap, LocationKind, QuantChunk, SetId, TakeId, Taken};
use crate::verify::lang::{FuncId, RecipeId, Symbolic};
use crate::verify::quant::{AddressDef, Canonical, QuantRecipe};
use crate::verify::rewrite::{AxiomInst, AxiomPure, PreparedTerm, PreparedTrigger, TermHead};
use crate::vmir::{self, BinOp, InstKind, PermInst, PermVal, Polarity, Type, Val};

/// A term over a [`Builder`]'s arguments and the bound location.
pub(super) enum Term {
    /// The builder's argument `i`.
    Arg(usize),
    /// The bound location.
    At,
    Zero,
    True,
    False,
    App(FuncId, Vec<E>),
    Bin(BinOp, E, E),
    Ite(E, E, E),
    /// `A(cs, at)` of a set body ([`amount_fn`]); `bare` is the set without
    /// presence, debits and scale, whose [`qp_perm_at`] is this at one address
    /// (what [`check`] evaluates it as).
    Body {
        func: FuncId,
        caps: Vec<E>,
        bare: Box<QuantChunk>,
    },
}

pub(super) type E = Rc<Term>;

/// Which version of a set an amount is of: its origin and what was taken from
/// it, each under the presence it is held under.
#[derive(PartialEq, Eq, Hash)]
struct SetKey {
    origin: SetId,
    presence: Vec<Lit>,
    taken: Vec<(TakeId, Vec<Lit>)>,
}

/// Collects the ground arguments of terms over one bound location, and the
/// definitions ([`amount_fn`]) those terms apply.
pub(super) struct Builder {
    kind: LocationKind,
    /// Each argument's e-class, and its recipe in a certificate walk.
    args: Vec<(Id, Option<Val>)>,
    /// The body definitions applied, each with the arguments of its captures.
    defs: Vec<(RecipeId, Vec<usize>)>,
    at: E,
    memo: HashMap<SetKey, E>,
}

impl Builder {
    pub(super) fn new(kind: &LocationKind) -> Self {
        Builder {
            kind: kind.clone(),
            args: Vec::new(),
            defs: Vec::new(),
            at: Rc::new(Term::At),
            memo: HashMap::default(),
        }
    }

    pub(super) fn at(&self) -> E {
        self.at.clone()
    }

    /// The argument `id`, with its recipe if it has one; one argument per
    /// e-class.
    pub(super) fn arg(&mut self, ctx: &VerifyContext<'_>, id: Id, recipe: Option<Val>) -> E {
        let id = ctx.egraph.find(id);
        let i = match self
            .args
            .iter()
            .position(|&(a, _)| ctx.egraph.find(a) == id)
        {
            Some(i) => {
                if self.args[i].1.is_none() {
                    self.args[i].1 = recipe;
                }
                i
            }
            None => {
                self.args.push((id, recipe));
                self.args.len() - 1
            }
        };
        Rc::new(Term::Arg(i))
    }

    /// The index of an argument term.
    pub(super) fn index(e: &E) -> usize {
        match **e {
            Term::Arg(i) => i,
            _ => panic!("not an argument term"),
        }
    }

    pub(super) fn args(&self) -> Vec<Id> {
        self.args.iter().map(|&(id, _)| id).collect()
    }

    /// Every argument's recipe, `None` unless each has one.
    pub(super) fn arg_recipes(&self) -> Option<Vec<Val>> {
        self.args.iter().map(|(_, r)| r.clone()).collect()
    }

    /// The body definitions applied, each with its captures' arguments.
    pub(super) fn defs(&self) -> &[(RecipeId, Vec<usize>)] {
        &self.defs
    }

    pub(super) fn bin(op: BinOp, a: E, b: E) -> E {
        Rc::new(Term::Bin(op, a, b))
    }

    pub(super) fn ite(c: E, t: E, e: E) -> E {
        Rc::new(Term::Ite(c, t, e))
    }

    pub(super) fn and(a: E, b: E) -> E {
        Self::ite(a, b, Rc::new(Term::False))
    }

    pub(super) fn positive(a: E) -> E {
        Self::bin(BinOp::LtR, Rc::new(Term::Zero), a)
    }

    pub(super) fn truth() -> E {
        Rc::new(Term::True)
    }

    pub(super) fn falsity() -> E {
        Rc::new(Term::False)
    }

    /// `lookup(map, at)` for a map of this builder's kind.
    pub(super) fn lookup(&self, ctx: &mut VerifyContext<'_>, map: E) -> E {
        let lookup = ctx.alloc.value_map(&self.kind).lookup;
        Rc::new(Term::App(lookup, vec![map, self.at()]))
    }

    /// The conjunction of the literals `lits` (`true` when empty).
    pub(super) fn holds(&mut self, ctx: &VerifyContext<'_>, lits: &[Lit]) -> E {
        lits.iter().rev().fold(Self::truth(), |acc, &(id, pol)| {
            let l = self.arg(ctx, id, None);
            match pol {
                Polarity::Positive => Self::ite(l, acc, Self::falsity()),
                Polarity::Negative => Self::ite(l, Self::falsity(), acc),
            }
        })
    }

    /// `amount` where the literals `lits` hold, `0` elsewhere
    /// ([`ChunkPerm::gate`](super::ChunkPerm::gate)).
    fn gate(&mut self, ctx: &VerifyContext<'_>, lits: &[Lit], amount: E) -> E {
        lits.iter().fold(amount, |acc, &(id, pol)| {
            let l = self.arg(ctx, id, None);
            let zero = Rc::new(Term::Zero);
            match pol {
                Polarity::Positive => Self::ite(l, acc, zero),
                Polarity::Negative => Self::ite(l, zero, acc),
            }
        })
    }

    /// What `set` holds at the bound location, exactly as [`qp_perm_at`]
    /// computes it at an address.
    pub(super) fn set_amount(
        &mut self,
        ctx: &mut VerifyContext<'_>,
        set: &QuantChunk,
    ) -> Result<E, VerifyError> {
        let key = SetKey {
            origin: set.origin,
            presence: canon(ctx, set.presence()),
            taken: set
                .taken
                .iter()
                .map(|d| (d.id, canon(ctx, d.presence())))
                .collect(),
        };
        if let Some(e) = self.memo.get(&key) {
            return Ok(e.clone());
        }
        let mut amount = self.body(ctx, set)?;
        for debit in set.taken.iter() {
            let taken = match &debit.what {
                // A set, held under the debit's presence (`as_set`).
                Taken::Set(_) => {
                    let t = debit
                        .as_set()
                        .expect("a whole-set take reads back as a set");
                    self.set_amount(ctx, &t)?
                }
                Taken::Single { addr, perm } => {
                    let p = perm.to_id(ctx);
                    let p = self.arg(ctx, p, None);
                    let p = self.gate(ctx, debit.presence(), p);
                    let a = self.arg(ctx, *addr, None);
                    let is_at = Self::bin(BinOp::Eq, a, self.at());
                    Self::ite(is_at, p, Rc::new(Term::Zero))
                }
                Taken::Share {
                    demand,
                    before,
                    holder,
                    ..
                } => {
                    let take = self.share(ctx, demand, before, *holder)?;
                    self.gate(ctx, debit.presence(), take)
                }
            };
            amount = Self::bin(BinOp::SubR, amount, taken);
        }
        let amount = self.gate(ctx, set.presence(), amount);
        self.memo.insert(key, amount.clone());
        Ok(amount)
    }

    /// `0 < amount(set, at)`. A set nothing was taken from, at a scale `s`
    /// proven positive under `pc`, holds a positive amount exactly where its
    /// unscaled body does, `0 < s · a ⟺ 0 < a`: so stated, the scale needs no
    /// argument, and a certificate keeps its recipe.
    pub(super) fn set_positive(
        &mut self,
        ctx: &mut VerifyContext<'_>,
        set: &QuantChunk,
        pc: &[Lit],
    ) -> Result<E, VerifyError> {
        if let Some(s) = set.caps.scale
            && set.taken.is_empty()
        {
            let s = s.amount();
            let pos = expr!(ctx, (0 / 1) < r { s });
            if ctx.prove_under_pc(
                pos,
                pc,
                Effort::Obligation,
                crate::verify::origin::Obligation::PermAmount,
            ) {
                let body = self.unscaled(ctx, set)?;
                return Ok(Self::positive(self.gate(ctx, set.presence(), body)));
            }
        }
        Ok(Self::positive(self.set_amount(ctx, set)?))
    }

    /// `s · A(cs, at)`: the set's body at the binding that names the bound
    /// location, scaled by its scale.
    fn body(&mut self, ctx: &mut VerifyContext<'_>, set: &QuantChunk) -> Result<E, VerifyError> {
        let body = self.unscaled(ctx, set)?;
        Ok(match set.caps.scale {
            Some(s) => {
                let s = self.arg(ctx, s.amount(), None);
                Self::bin(BinOp::MulR, s, body)
            }
            None => body,
        })
    }

    /// `A(cs, at)`: the set's body at the binding that names the bound
    /// location.
    fn unscaled(
        &mut self,
        ctx: &mut VerifyContext<'_>,
        set: &QuantChunk,
    ) -> Result<E, VerifyError> {
        let (func, def) = amount_fn(ctx, set)?;
        let ids = set.caps.cap_ids();
        let recipes = set.caps.cap_recipes();
        let caps: Vec<E> = ids
            .iter()
            .enumerate()
            .map(|(k, &id)| self.arg(ctx, id, recipes.as_ref().map(|r| r[k].clone())))
            .collect();
        let idx = caps.iter().map(Self::index).collect();
        if !self.defs.iter().any(|(d, i)| *d == def && *i == idx) {
            self.defs.push((def, idx));
        }
        let mut bare = (**set).clone();
        bare.taken = Rc::from([]);
        bare.caps.scale = None;
        Ok(Rc::new(Term::Body {
            func,
            caps,
            bare: Box::new(Holder::unconditional(bare)),
        }))
    }

    /// What the holder `holder` (a set index) of `before` gave up of `demand`
    /// at the bound location, split greedily over every holder there in
    /// `View::all_shares` order: the single chunks, then the sets.
    fn share(
        &mut self,
        ctx: &mut VerifyContext<'_>,
        demand: &QuantChunk,
        before: &Heap,
        holder: usize,
    ) -> Result<E, VerifyError> {
        let kind = LocationKind::from_addr_type(&demand.q.loc_ty).expect("QP loc_ty must be Addr");
        let mut remaining = self.set_amount(ctx, demand)?;
        let mut holds = Vec::new();
        for c in before.chunks_of(&kind) {
            let p = c.gated_perm(ctx).to_id(ctx);
            let p = self.arg(ctx, p, None);
            let a = self.arg(ctx, c.addr, None);
            let is_at = Self::bin(BinOp::Eq, a, self.at());
            holds.push(Self::ite(is_at, p, Rc::new(Term::Zero)));
        }
        let first_set = holds.len();
        for set in before.qp_chunks_of(&kind) {
            holds.push(self.set_amount(ctx, set)?);
        }
        let at = first_set + holder;
        assert!(
            at < holds.len(),
            "a share names a set of the heap it was split over"
        );
        for (k, hold) in holds.into_iter().enumerate() {
            let less = Self::bin(BinOp::LtR, hold.clone(), remaining.clone());
            let take = Self::ite(less, hold, remaining.clone());
            if k == at {
                return Ok(take);
            }
            remaining = Self::bin(BinOp::SubR, remaining, take);
        }
        unreachable!("the share's holder is among the holders")
    }

    /// Emit `roots` as recipe steps over the arguments (temps `0..n`) and the
    /// bound location (temp `n`), from temp `n + 1`. Shared subterms are
    /// emitted once.
    pub(super) fn emit(&self, roots: &[E]) -> (Steps, Vec<Val>) {
        let n = self.args.len();
        let mut steps = Steps::new(n + 1);
        let mut memo: HashMap<*const Term, Val> = HashMap::default();
        let vals = roots
            .iter()
            .map(|r| emit_term(r, n, &mut steps, &mut memo))
            .collect();
        (steps, vals)
    }

    /// `e` at the ground address `addr`, with every body evaluated there by
    /// [`qp_perm_at`], or, with `through_defs`, applied as `A(cs, addr)` for
    /// its definition to say what it is.
    fn ground(
        &self,
        ctx: &mut VerifyContext<'_>,
        e: &E,
        addr: Id,
        through_defs: bool,
    ) -> Result<Id, VerifyError> {
        let g = |ctx: &mut VerifyContext<'_>, e: &E| self.ground(ctx, e, addr, through_defs);
        Ok(match &**e {
            Term::Arg(i) => self.args[*i].0,
            Term::At => addr,
            Term::Zero => expr!(ctx, 0 / 1),
            Term::True => expr!(ctx, true),
            Term::False => expr!(ctx, false),
            Term::App(f, args) => {
                let args = args
                    .iter()
                    .map(|a| g(ctx, a))
                    .collect::<Result<Vec<_>, _>>()?;
                ctx.add(Symbolic::FuncApp(*f, Box::new([]), args.into()))
            }
            Term::Bin(op, a, b) => {
                let (a, b) = (g(ctx, a)?, g(ctx, b)?);
                ctx.add(Symbolic::Binary(*op, [a, b]))
            }
            Term::Ite(c, t, f) => {
                let c = g(ctx, c)?;
                let (t, f) = (g(ctx, t)?, g(ctx, f)?);
                ctx.add(Symbolic::Ite([c, t, f]))
            }
            Term::Body { func, caps, .. } if through_defs => {
                let mut args = caps
                    .iter()
                    .map(|a| g(ctx, a))
                    .collect::<Result<Vec<_>, _>>()?;
                args.push(addr);
                ctx.add(Symbolic::FuncApp(*func, Box::new([]), args.into()))
            }
            Term::Body { bare, .. } => qp_perm_at(ctx, bare, addr)?.to_id(ctx),
        })
    }

    /// Assume `fact` (a boolean term) for every location, triggered by
    /// `lookup(m, at)` of the argument maps `triggers` all at once (one
    /// multi-pattern), with the body definitions it applies. The quantifier is
    /// interned by its steps, so one shape is one recipe.
    pub(super) fn assume_forall(&self, ctx: &mut VerifyContext<'_>, fact: &E, triggers: &[usize]) {
        let (steps, vals) = self.emit(std::slice::from_ref(fact));
        let res = vals[0].clone();
        let key = (steps.insts.clone(), res.clone(), triggers.to_vec());
        let recipe = match ctx.spread_fns.facts.get(&key) {
            Some(&r) => r,
            None => {
                let group = triggers
                    .iter()
                    .map(|&m| lookup_trigger(ctx, &self.kind, m))
                    .collect();
                let groups = vec![group];
                let loc_ty = self.kind.addr_type();
                let r = push_recipe(
                    ctx,
                    self.args.len(),
                    &loc_ty,
                    groups,
                    steps.insts,
                    res,
                    None,
                );
                ctx.spread_fns.facts.insert(key, r);
                r
            }
        };
        let args = self.args();
        for (def, idx) in &self.defs {
            let caps: Vec<Id> = idx.iter().map(|&i| args[i]).collect();
            assume_definition(ctx, *def, &caps);
        }
        assume_definition(ctx, recipe, &args);
    }
}

fn canon(ctx: &VerifyContext<'_>, lits: &[Lit]) -> Vec<Lit> {
    lits.iter()
        .map(|&(id, p)| (ctx.egraph.find(id), p))
        .collect()
}

fn emit_term(e: &E, n: usize, steps: &mut Steps, memo: &mut HashMap<*const Term, Val>) -> Val {
    if let Some(v) = memo.get(&Rc::as_ptr(e)) {
        return v.clone();
    }
    let v = match &**e {
        Term::Arg(i) => Val::Temp(*i),
        Term::At => Val::Temp(n),
        Term::Zero => vmir::none(),
        Term::True => vmir::TRUE,
        Term::False => vmir::FALSE,
        Term::App(f, args) => {
            let args = args.iter().map(|a| emit_term(a, n, steps, memo)).collect();
            steps.push(AxiomPure::App {
                func: *f,
                type_args: Vec::new(),
                args,
            })
        }
        Term::Bin(op, a, b) => {
            let (a, b) = (emit_term(a, n, steps, memo), emit_term(b, n, steps, memo));
            steps.push(AxiomPure::Binary(*op, a, b))
        }
        Term::Ite(c, t, f) => {
            let c = emit_term(c, n, steps, memo);
            let (t, f) = (emit_term(t, n, steps, memo), emit_term(f, n, steps, memo));
            steps.push(AxiomPure::Ternary(c, t, f))
        }
        Term::Body { func, caps, .. } => {
            let mut args: Vec<Val> = caps.iter().map(|a| emit_term(a, n, steps, memo)).collect();
            args.push(Val::Temp(n));
            steps.push(AxiomPure::App {
                func: *func,
                type_args: Vec::new(),
                args,
            })
        }
    };
    memo.insert(Rc::as_ptr(e), v.clone());
    v
}

/// The amount function of `set`'s body and its definition,
///
/// ```text
/// forall at :: {A(cs, at)}  A(cs, at) == ite(e(xs) == at, p(xs), 0) [∧ 0 < W(e(xs))]
///     where xs = inv(cs, at)
/// ```
///
/// over its captures `cs`: what one binding of the body holds at `at`, the
/// body as [`qp_perm_at`] evaluates it (the binding's condition is folded into
/// `p`). A wildcard body's amount is its set's fresh `W(l)`, positive as
/// wherever the body is evaluated. Minted once per body: its inverses and
/// wildcard function fix it.
pub(super) fn amount_fn(
    ctx: &mut VerifyContext<'_>,
    set: &QuantChunk,
) -> Result<(FuncId, RecipeId), VerifyError> {
    let key = (set.inv.clone(), set.caps.wildcard);
    if let Some(&found) = ctx.spread_fns.amounts.get(&key) {
        return Ok(found);
    }
    let found = mint_amount(ctx, set)?;
    ctx.spread_fns.amounts.insert(key, found);
    Ok(found)
}

fn mint_amount(
    ctx: &mut VerifyContext<'_>,
    set: &QuantChunk,
) -> Result<(FuncId, RecipeId), VerifyError> {
    let (q, caps) = (&set.q, &set.caps);
    let mut params = types_of(ctx, &caps.cap_ids())
        .expect("the captures of a held chunk set have inferable types");
    params.push(q.loc_ty.clone());
    let func = ctx.alloc.qp_amount(params);

    let free: Vec<usize> = caps.temps.iter().map(|&(k, _)| k).collect();
    let shape = caps.reads.shape();
    let (interner, decls) = (ctx.interner, ctx.decls);
    let names = move |m| crate::verify::context::member_name_in(interner, decls, m);
    let table = std::sync::Arc::clone(ctx.alloc.quant_table());
    let mut c = Canonical::at_binding(
        ctx.alloc,
        &table.read().expect("recipe table lock"),
        &names,
        ctx.certs,
        q.binder_base,
        q.bound.len(),
        &free,
        &q.heap_reads(),
        &shape,
        &q.body.insts,
        1,
    )?;
    let n_caps = c.n_caps();
    let at = Val::Temp(n_caps);
    // The inverses take the captures, then the location.
    let inv_args: Vec<Val> = (0..=n_caps).map(Val::Temp).collect();
    c.bind(
        set.inv
            .iter()
            .map(|&func| AxiomPure::App {
                func,
                type_args: Vec::new(),
                args: inv_args.clone(),
            })
            .collect(),
    );
    let perms: Vec<&PermInst> = q
        .body
        .insts
        .iter()
        .filter_map(|i| match &i.kind {
            InstKind::Perm(p) => Some(p),
            _ => None,
        })
        .collect();
    let loc = c.rename(&q.body.loc);
    let p = amount_of(&mut c, &q.body.perm, &perms, caps.wildcard, &loc);
    let image = loc.clone();
    let is_at = c.push(AxiomPure::Binary(BinOp::Eq, loc.clone(), at.clone()));
    let held = c.push(AxiomPure::Ternary(is_at, p, vmir::none()));
    let mut args: Vec<Val> = (0..n_caps).map(Val::Temp).collect();
    args.push(at);
    let app = c.push(AxiomPure::App {
        func,
        type_args: Vec::new(),
        args,
    });
    let mut res = c.push(AxiomPure::Binary(BinOp::Eq, app, held));
    if let Some(w) = caps.wildcard {
        let wl = c.push(AxiomPure::App {
            func: w,
            type_args: Vec::new(),
            args: vec![loc],
        });
        let pos = c.push(AxiomPure::Binary(BinOp::LtR, vmir::none(), wl));
        res = and(&mut c, res, pos);
    }
    let args = (0..n_caps).map(PreparedTerm::Capture);
    let trigger = application(func, args.chain([PreparedTerm::Bound(0)]));
    let groups = vec![vec![trigger]];
    let def = push_recipe(ctx, n_caps, &q.loc_ty, groups, c.insts, res, Some(image));
    Ok((func, def))
}

/// The body's amount `p` as a value, through the permission's `ite`s: `W(loc)`
/// for a `wildcard` of a set that minted `W`.
fn amount_of(
    c: &mut Canonical,
    p: &PermVal,
    perms: &[&PermInst],
    wildcard: Option<FuncId>,
    loc: &Val,
) -> Val {
    match p {
        PermVal::Amount(v) => c.rename(v),
        PermVal::Wildcard => {
            let w = wildcard.expect("a held set with a wildcard body has its wildcard function");
            c.push(AxiomPure::App {
                func: w,
                type_args: Vec::new(),
                args: vec![loc.clone()],
            })
        }
        PermVal::Temp(i) => {
            let PermInst::Ite(cond, t, e) = perms[*i];
            let t = amount_of(c, t, perms, wildcard, loc);
            let e = amount_of(c, e, perms, wildcard, loc);
            let cond = c.rename(cond);
            c.push(AxiomPure::Ternary(cond, t, e))
        }
    }
}

/// [`HELIUM_CHECK_AMOUNTS`](self): whether the term of `set`'s amount at `addr`
/// is provably `perm`, what [`qp_perm_at`] gave there. Reports a mismatch on
/// stderr; never changes the live graph.
pub(super) fn check(
    ctx: &mut VerifyContext<'_>,
    kind: &LocationKind,
    set: &QuantChunk,
    addr: Id,
    perm: Id,
) {
    thread_local! {
        static ON: bool = std::env::var_os("HELIUM_CHECK_AMOUNTS").is_some();
    }
    if !ON.with(|on| *on) {
        return;
    }
    let pc = set.eval_pc();
    // The structure (debits, presences, scale) with each body as the heap
    // evaluates it, then each body through its definition.
    let ok = ctx.with_scratch_graph(|ctx| {
        let mut b = Builder::new(kind);
        let e = b.set_amount(ctx, set)?;
        let g = b.ground(ctx, &e, addr, false)?;
        let eq = expr!(ctx, { g } == { perm });
        if !ctx.prove_under_pc(
            eq,
            &pc,
            Effort::Obligation,
            crate::verify::origin::Obligation::AmountCheck,
        ) {
            return Ok::<_, VerifyError>(false);
        }
        let args = b.args();
        for (def, idx) in &b.defs {
            let caps: Vec<Id> = idx.iter().map(|&i| args[i]).collect();
            assume_definition(ctx, *def, &caps);
        }
        let d = b.ground(ctx, &e, addr, true)?;
        let eq = expr!(ctx, { d } == { perm });
        Ok(ctx.prove_under_pc(
            eq,
            &pc,
            Effort::Obligation,
            crate::verify::origin::Obligation::AmountCheck,
        ))
    });
    match ok {
        Ok(true) => {
            if std::env::var_os("HELIUM_CHECK_AMOUNTS").is_some_and(|v| v == "verbose") {
                let kinds: Vec<&str> = set
                    .taken
                    .iter()
                    .map(|d| match &d.what {
                        Taken::Set(_) => "set",
                        Taken::Single { .. } => "single",
                        Taken::Share { .. } => "share",
                    })
                    .collect();
                eprintln!("[amount-ok] debits {kinds:?}");
            }
        }
        Ok(false) => {
            eprintln!(
                "[amount-mismatch] set with {} debit(s): compiled amount not provably qp_perm_at",
                set.taken.len()
            );
        }
        Err(e) => eprintln!("[amount-mismatch] error building the amount: {e:?}"),
    }
}

/// The trigger term `f(args)`.
pub(super) fn application(f: FuncId, args: impl Iterator<Item = PreparedTerm>) -> PreparedTerm {
    PreparedTerm::App {
        head: TermHead::Func {
            func: f,
            type_args: Box::new([]),
        },
        args: args.collect(),
    }
}

/// The trigger `lookup(Capture(map), Bound(0))` for a map of `kind`.
pub(super) fn lookup_trigger(
    ctx: &mut VerifyContext<'_>,
    kind: &LocationKind,
    map: usize,
) -> PreparedTerm {
    let lookup = ctx.alloc.value_map(kind).lookup;
    application(
        lookup,
        [PreparedTerm::Capture(map), PreparedTerm::Bound(0)].into_iter(),
    )
}

/// Assume the definition `def` over `caps`, unguarded: it holds for any
/// arguments.
pub(super) fn assume_definition(ctx: &mut VerifyContext<'_>, def: RecipeId, caps: &[Id]) {
    crate::verify::qp_trace::recipe(ctx, "amount definition", def, caps);
    let node = ctx.add(Symbolic::Forall(def, Box::new([]), caps.into()));
    ctx.assume_guarded(node, std::iter::empty());
}

/// A ground recipe binding one location `at` of `loc_ty` after `n_caps`
/// captures: a definition over that address ([`AddressDef`]), whose body names the
/// `image` of it.
pub(super) fn push_recipe(
    ctx: &mut VerifyContext<'_>,
    n_caps: usize,
    loc_ty: &Type,
    groups: Vec<Vec<PreparedTerm>>,
    insts: Vec<AxiomInst>,
    res: Val,
    image: Option<Val>,
) -> RecipeId {
    ctx.alloc
        .quant_table()
        .write()
        .expect("recipe table lock")
        .push_fresh(QuantRecipe {
            n_caps,
            bound: Box::new([loc_ty.clone()]),
            n_tys: 0,
            own_tys: vec![],
            groups: groups
                .into_iter()
                .map(|g| g.into_iter().map(PreparedTrigger::any).collect())
                .collect(),
            insts,
            res,
            address_def: Some(AddressDef { image }),
            guard: None,
        })
}

/// Recipe steps whose temps count from `first`.
pub(super) struct Steps {
    first: usize,
    pub(super) insts: Vec<AxiomInst>,
}

impl Steps {
    pub(super) fn new(first: usize) -> Self {
        Steps {
            first,
            insts: Vec::new(),
        }
    }

    pub(super) fn push(&mut self, p: AxiomPure) -> Val {
        self.insts.push(AxiomInst::Val(p));
        Val::Temp(self.first + self.insts.len() - 1)
    }
}

/// The types of `ids`, inferred; `None` if one cannot be.
pub(super) fn types_of(ctx: &VerifyContext<'_>, ids: &[Id]) -> Option<Vec<Type>> {
    let mut memo = HashMap::default();
    ids.iter()
        .map(|&id| ctx.infer_type(id, &mut memo))
        .collect()
}

/// Assume that the sets `a` and `b` of `kind` agree wherever both hold a
/// positive amount, under `pc`:
///
/// ```text
/// forall at :: {lookup(m_a, at), lookup(m_b, at)}
///     pc ∧ 0 < amount(a, at) ∧ 0 < amount(b, at)  ==>  lookup(m_a, at) == lookup(m_b, at)
/// ```
///
/// A location has one value, which every holder of a positive share holds
/// (`agree`). The amounts are the sets' as they are now, exactly
/// (the module docs), so the fact stays true when either later gives its
/// share up: it is about these maps and these amounts. Nothing when the two
/// maps are one already.
///
/// It fires where both maps are read at one location: a read of a location
/// reads every set of its kind there (`View::all_shares`), so where one set's
/// value was ever known, the term is there. Triggered on either map alone, every
/// read of a map written in a loop (a new `store` each iteration) instantiated
/// every such fact again (`passing/qp/array_copy_loop.vpr`: 0.4 s to 240 s).
pub(super) fn assume_sets_agree(
    ctx: &mut VerifyContext<'_>,
    kind: &LocationKind,
    a: &QuantChunk,
    b: &QuantChunk,
    pc: &[Lit],
) -> Result<(), VerifyError> {
    if ctx.egraph.find(a.value_map.id) == ctx.egraph.find(b.value_map.id) {
        return Ok(());
    }
    let mut bl = Builder::new(kind);
    let held_a = bl.set_positive(ctx, a, pc)?;
    let held_b = bl.set_positive(ctx, b, pc)?;
    let ma = bl.arg(ctx, a.value_map.id, None);
    let mb = bl.arg(ctx, b.value_map.id, None);
    let guard = bl.holds(ctx, pc);
    let (va, vb) = (bl.lookup(ctx, ma.clone()), bl.lookup(ctx, mb.clone()));
    let agree = Builder::bin(BinOp::Eq, va, vb);
    let both = Builder::and(guard, Builder::and(held_a, held_b));
    let fact = Builder::ite(both, agree, Builder::truth());
    bl.assume_forall(ctx, &fact, &[Builder::index(&ma), Builder::index(&mb)]);
    Ok(())
}

/// A set given back to the chunk set `kept` it was taken from (a loop exit
/// hands back what its head took, `algebra::combine`), where the two maps
/// differ: `kept`'s values become the fresh `map`, which reads the returned
/// values `new` inside the taken `region` and `kept`'s own `old` elsewhere.
pub(crate) struct Restored<'a> {
    pub(crate) map: Id,
    pub(crate) region: &'a QuantChunk,
    pub(crate) kept: &'a QuantChunk,
    pub(crate) new: Id,
    pub(crate) old: Id,
}

/// Define a restored map (see [`Restored`]), for every location:
///
/// ```text
/// forall at :: {lookup(map, at)}
///     lookup(map, at) == (0 < amount(region, at) ? lookup(new, at) : lookup(old, at))
///   ∧ (pc ∧ 0 < amount(region, at) ∧ 0 < amount(kept, at)  ==>  lookup(new, at) == lookup(old, at))
/// ```
///
/// The first line defines a fresh map, so it holds on every path. The second
/// is agreement: where `kept` (as it was before the give-back) held a share
/// too, the values cannot have changed. It holds under `pc`, the give-back's
/// path condition: `new` is the map of the heap that reached that loop exit,
/// unrelated to `old` on any other path.
pub(crate) fn assume_restored(
    ctx: &mut VerifyContext<'_>,
    kind: &LocationKind,
    r: &Restored<'_>,
    pc: &[Lit],
) -> Result<(), VerifyError> {
    let mut bl = Builder::new(kind);
    let in_region = bl.set_positive(ctx, r.region, pc)?;
    let in_kept = bl.set_positive(ctx, r.kept, pc)?;
    let map = bl.arg(ctx, r.map, None);
    let new = bl.arg(ctx, r.new, None);
    let old = bl.arg(ctx, r.old, None);
    let read = bl.lookup(ctx, map.clone());
    let (vn, vo) = (bl.lookup(ctx, new), bl.lookup(ctx, old));
    let chosen = Builder::ite(in_region.clone(), vn.clone(), vo.clone());
    let defined = Builder::bin(BinOp::Eq, read, chosen);
    let guard = bl.holds(ctx, pc);
    let both = Builder::and(guard, Builder::and(in_region, in_kept));
    let unchanged = Builder::ite(both, Builder::bin(BinOp::Eq, vn, vo), Builder::truth());
    let fact = Builder::and(defined, unchanged);
    bl.assume_forall(ctx, &fact, &[Builder::index(&map)]);
    Ok(())
}
