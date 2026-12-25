//! A held chunk set's **exact amount** at a location, as a term over a bound
//! location `at`: what [`qp_perm_at`] computes at one ground address, built
//! once for every address, so a quantified fact can be conditional on it.
//!
//! ```text
//! given(set, at)  = presence ? s · A(cs, at) : 0
//! A(cs, at)      == ite(e(inv(cs, at)) == at, p(inv(cs, at)), 0)  (definition)
//! taken(t, at)    = given(t, at) of a set, presence ? ite(a == at, p, 0) : 0 of a location
//! left(set, at)   = given(set, at) − Σ_t taken(t, at)   over the takes since the set came
//! ```
//!
//! `A` is minted once per set body (its inverses fix the body;
//! [`amount_fn`]) with its definition, a quantifier over its
//! captures `cs`. Every other part is spelled out over ground arguments (the
//! captures, presence literals, addresses and amounts), collected by a [`Builder`].
//!
//! # Soundness
//!
//! A fact conditional on `0 < left(set, at)` (an agreement between two sets) is only as sound
//! as the amount is exact: one that is positive where the set may have been given away
//! would tie the set's stale values to live ones. Every case above mirrors [`qp_perm_at`]
//! and `view::View::takes_at`, which is the amount the heap checks and takes with. Of the takes
//! none may be left out, except one that is known to have taken nothing there.
//!
//! What a wildcard take is bounded by (`view::bound_wildcard_take`) is a fact about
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
use crate::verify::heap::holder::{Holder, SetBody};
use crate::verify::heap::quantified_permissions::qp_perm_at;
use crate::verify::heap::{ChunkPerm, LocationKind, QuantChunk, Stamp, Take, Taken};
use crate::verify::lang::{FuncId, RecipeId, Symbolic};
use crate::verify::quant::{Canonical, QuantRecipe};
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
    /// presence and scale, whose [`qp_perm_at`] is this at one address
    /// (what [`check`] evaluates it as).
    Body {
        func: FuncId,
        caps: Vec<E>,
        bare: Box<QuantChunk>,
    },
}

pub(super) type E = Rc<Term>;

/// Whose amount it is: when that came, and the presence it is held under.
type SetKey = (Stamp, Vec<Lit>);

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
    /// ([`ChunkPerm::gate`]).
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

    /// What `set` was given at the bound location, exactly as [`qp_perm_at`]
    /// computes it at an address.
    pub(super) fn set_amount(
        &mut self,
        ctx: &mut VerifyContext<'_>,
        set: &QuantChunk,
    ) -> Result<E, VerifyError> {
        let key = (set.stamp, canon(ctx, set.presence()));
        if let Some(e) = self.memo.get(&key) {
            return Ok(e.clone());
        }
        let amount = self.body(ctx, set)?;
        let amount = self.gate(ctx, set.presence(), amount);
        self.memo.insert(key, amount.clone());
        Ok(amount)
    }

    /// What `take` took at the bound location.
    fn taken(&mut self, ctx: &mut VerifyContext<'_>, take: &Take) -> Result<E, VerifyError> {
        Ok(match &take.what {
            Taken::Set { body, .. } => {
                let set = take.with_body(SetBody::clone(body));
                self.set_amount(ctx, &set)?
            }
            Taken::Single { addr, perm } => {
                let amount = self.arg(ctx, perm.to_id(), None);
                let amount = self.gate(ctx, take.presence(), amount);
                let addr = self.arg(ctx, *addr, None);
                let is_at = Self::bin(BinOp::Eq, addr, self.at());
                Self::ite(is_at, amount, Rc::new(Term::Zero))
            }
        })
    }

    /// That `set` was given more at the bound location than all of `takes` that came since took
    /// there: then its value is the location's.
    pub(super) fn undrained(
        &mut self,
        ctx: &mut VerifyContext<'_>,
        set: &QuantChunk,
        takes: &[Take],
        pc: &[Lit],
    ) -> Result<E, VerifyError> {
        let mut gone = None;
        for take in takes.iter().filter(|take| take.after(set.since())) {
            let taken = self.taken(ctx, take)?;
            gone = Some(match gone {
                Some(gone) => Self::bin(BinOp::AddR, gone, taken),
                None => taken,
            });
        }
        match gone {
            Some(gone) => Ok(Self::bin(BinOp::LtR, gone, self.set_amount(ctx, set)?)),
            None => self.set_positive(ctx, set, pc),
        }
    }

    /// `0 < given(set, at)`. At a scale `s` proven positive under `pc`, a set was given
    /// something exactly where its unscaled body is positive, `0 < s · a ⟺ 0 < a`: so stated,
    /// the scale needs no argument, and a certificate keeps its recipe.
    pub(super) fn set_positive(
        &mut self,
        ctx: &mut VerifyContext<'_>,
        set: &QuantChunk,
        pc: &[Lit],
    ) -> Result<E, VerifyError> {
        if let Some(s) = set.caps.scale {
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
        bare.caps.scale = None;
        Ok(Rc::new(Term::Body {
            func,
            caps,
            bare: Box::new(Holder::unconditional(bare)),
        }))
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
            Term::Body { bare, .. } => qp_perm_at(ctx, bare, addr).to_id(),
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
        let recipe = match ctx.alloc.spread_fns.facts.get(&key) {
            Some(&r) => r,
            None => {
                let group = triggers
                    .iter()
                    .map(|&m| lookup_trigger(ctx, &self.kind, m))
                    .collect();
                let groups = vec![group];
                let loc_ty = self.kind.addr_type();
                let r = push_recipe(ctx, self.args.len(), &loc_ty, groups, steps.insts, res);
                ctx.alloc.spread_fns.facts.insert(key, r);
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
/// forall at :: {A(cs, at)}  A(cs, at) == ite(e(xs) == at, p(xs), 0)
///     where xs = inv(cs, at)
/// ```
///
/// over its captures `cs`: what one binding of the body holds at `at`, the
/// body as [`qp_perm_at`] evaluates it (the binding's condition is folded into
/// `p`). The set's `wildcard` is a part of its scale and not of the body.
/// Minted once per body: its inverses fix it.
pub(super) fn amount_fn(
    ctx: &mut VerifyContext<'_>,
    set: &QuantChunk,
) -> Result<(FuncId, RecipeId), VerifyError> {
    if let Some(&found) = ctx.alloc.spread_fns.amounts.get(&set.inv) {
        return Ok(found);
    }
    let found = mint_amount(ctx, set)?;
    ctx.alloc.spread_fns.amounts.insert(set.inv.clone(), found);
    Ok(found)
}

fn mint_amount(
    ctx: &mut VerifyContext<'_>,
    set: &QuantChunk,
) -> Result<(FuncId, RecipeId), VerifyError> {
    let (q, caps) = (&set.q, &set.caps);
    let mut params = types_of(ctx, &caps.cap_ids());
    params.push(q.loc_ty.clone());
    let func = ctx.alloc.qp_amount(params);

    let free: Vec<usize> = caps.temps.iter().map(|&(k, _)| k).collect();
    let shape = caps.reads.shape();
    let (interner, decls) = (ctx.interner, ctx.decls);
    let names = move |m| crate::verify::context::member_name_in(interner, decls, m);
    let mut c = Canonical::at_binding(
        ctx.alloc,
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
    let p = amount_of(&mut c, &q.body.perm, &perms);
    let is_at = c.push(AxiomPure::Binary(BinOp::Eq, loc, at.clone()));
    let held = c.push(AxiomPure::Ternary(is_at, p, vmir::none()));
    let mut args: Vec<Val> = (0..n_caps).map(Val::Temp).collect();
    args.push(at);
    let app = c.push(AxiomPure::App {
        func,
        type_args: Vec::new(),
        args,
    });
    let res = c.push(AxiomPure::Binary(BinOp::Eq, app, held));
    let args = (0..n_caps).map(PreparedTerm::Capture);
    let trigger = application(func, args.chain([PreparedTerm::Bound(0)]));
    let def = push_recipe(ctx, n_caps, &q.loc_ty, vec![vec![trigger]], c.insts, res);
    Ok((func, def))
}

/// The body's amount `p` as a value, through the permission's `ite`s.
fn amount_of(c: &mut Canonical, p: &PermVal, perms: &[&PermInst]) -> Val {
    match p {
        PermVal::Amount(v) => c.rename(v),
        PermVal::Wildcard => unreachable!("the wildcard of a set stands in front of it"),
        PermVal::Temp(i) => {
            let PermInst::Ite(cond, t, e) = perms[*i];
            let t = amount_of(c, t, perms);
            let e = amount_of(c, e, perms);
            let cond = c.rename(cond);
            c.push(AxiomPure::Ternary(cond, t, e))
        }
    }
}

/// [`HELIUM_CHECK_AMOUNTS`](self): whether the term of `set`'s amount at `addr`
/// is provably what [`qp_perm_at`] gives there, `bare` where it is held. Reports a
/// mismatch on stderr; never changes the live graph.
pub(super) fn check(
    ctx: &mut VerifyContext<'_>,
    kind: &LocationKind,
    set: &QuantChunk,
    addr: Id,
    bare: ChunkPerm,
) {
    thread_local! {
        static ON: bool = std::env::var_os("HELIUM_CHECK_AMOUNTS").is_some();
    }
    if !ON.with(|on| *on) {
        return;
    }
    let perm = set.gate(ctx, bare).to_id();
    let pc = set.eval_pc();
    // The structure (presence, scale) with each body as the heap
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
                eprintln!("[amount-ok]");
            }
        }
        Ok(false) => eprintln!("[amount-mismatch] compiled amount not provably qp_perm_at"),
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
pub(crate) fn assume_definition(ctx: &mut VerifyContext<'_>, def: RecipeId, caps: &[Id]) {
    crate::verify::qp_trace::recipe(ctx, "definition", def, caps);
    let node = ctx.add(Symbolic::Forall(def, Box::new([]), caps.into()));
    ctx.assume_guarded(node, std::iter::empty());
}

/// A ground recipe binding one location `at` of `loc_ty` after `n_caps`
/// captures.
pub(super) fn push_recipe(
    ctx: &mut VerifyContext<'_>,
    n_caps: usize,
    loc_ty: &Type,
    groups: Vec<Vec<PreparedTerm>>,
    insts: Vec<AxiomInst>,
    res: Val,
) -> RecipeId {
    let recipe = QuantRecipe {
        n_caps,
        bound: Box::new([loc_ty.clone()]),
        n_tys: 0,
        own_tys: vec![],
        groups: groups
            .into_iter()
            .map(|g| g.into_iter().map(PreparedTrigger::any).collect())
            .collect(),
        insts,
        says: vec![res],
        guard: None,
    };
    ctx.alloc.add_fresh_recipe(recipe, vec![])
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

/// The types of `ids`.
pub(super) fn types_of(ctx: &VerifyContext<'_>, ids: &[Id]) -> Vec<Type> {
    ids.iter().map(|&id| ctx.class_type(id)).collect()
}

/// Assume that the sets `a` and `b` of `kind` agree wherever both have the location's value
/// ([`Builder::undrained`] of `takes`, all that was taken of the kind), under `pc`:
///
/// ```text
/// forall at :: {lookup(m_a, at), lookup(m_b, at)}
///     pc ∧ 0 < left(a, at) ∧ 0 < left(b, at)  ==>  lookup(m_a, at) == lookup(m_b, at)
/// ```
///
/// The amounts are the sets' as they are now, exactly (the module docs), so the fact stays true
/// when something is taken later: it is about these maps and these amounts. Nothing when the
/// two maps are one already.
///
/// It fires where both maps are read at one location: a read of a location
/// reads every set of its kind there (`View::all_shares`), so where one set's
/// value was ever known, the term is there. Triggered on either map alone, every
/// read of a map written in a loop (a new `store` each iteration) instantiated
/// every such fact again (`passing/qp/array_copy_loop.vpr`: 0.4 s to 240 s).
pub(super) fn assume_sets_agree(
    ctx: &mut VerifyContext<'_>,
    kind: &LocationKind,
    [a, b]: [&QuantChunk; 2],
    takes: &[Take],
    pc: &[Lit],
) -> Result<(), VerifyError> {
    if ctx.egraph.find(a.value_map.id) == ctx.egraph.find(b.value_map.id) {
        return Ok(());
    }
    let mut bl = Builder::new(kind);
    let held_a = bl.undrained(ctx, a, takes, pc)?;
    let held_b = bl.undrained(ctx, b, takes, pc)?;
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
