//! Functions: unfolding a verified definition at a call, and stating its
//! postcondition there.
//!
//! A call `f(args)` is made together with its **precondition token**
//! `f%pre(args)`, assumed under the path condition of the call. The token plays
//! two roles. Its *presence* asks for the definition: an occurrence no call
//! produced (a term in a dead branch of another unfolding) has none and is not
//! unfolded. Its *truth* is what the definition is stated under:
//! `f%pre(args) ==> f(args) == body`. If `f` is
//! [`opaque`](crate::vmir::Function::opaque), a token of the open calls, `f%open(args)`, takes
//! both roles for the body, and `f%pre(args)` keeps them for the postcondition.
//! While a recursion cycle is verified, its calls have the token `f%made` instead, and
//! only their postconditions are stated.
//!
//! Which functions there are to unfold is data, in the tables `Unfold` and
//! `Post`, joined with the application and its token:
//!
//! ```text
//! unfold(f, f_pre) = def, app(f, tys, args) = x, app(f_pre, args) = token
//! ```
//!
//! Semi-naive evaluation finds each call once, whichever of the three rows comes
//! last.

use egglog_bridge::EGraph as Db;
use egglog_core_relations::ExternalFunctionId;

use super::recipe::{Body, Guards, Operand, guards, operand};
use super::{applied, as_deep_as};
use crate::verify::cert::FunctionDefinition;
use crate::verify::egraph::generation::GenerationId;
use crate::verify::egraph::symbols::{Head, HeadId, Symbols, TysId};
use crate::verify::egraph::{Builder, EGraph, Id, Phase, Rows, Rule, Table, Term, action};
use crate::verify::lang::{FuncId, RecipeId};
use crate::vmir::{BinOp, Val};

/// A [`FunctionDefinition`] with its symbols interned.
pub(crate) struct CompiledDef {
    n_params: usize,
    body: Body,
    /// The body's value. `None` for an abstract function.
    res: Option<Operand>,
    /// The tokens of the calls in the body, each with the conditions it is under
    /// there.
    tokens: Box<[(Operand, Guards)]>,
    post: Option<CompiledPost>,
}

struct CompiledPost {
    body: Body,
    /// The facts to state: that the postcondition holds, and its own tokens,
    /// which let it unfold.
    facts: Box<[Operand]>,
}

impl CompiledDef {
    fn compile(symbols: &Symbols, def: FunctionDefinition) -> Self {
        let op = |v: &Val| operand(symbols, v);
        Self {
            n_params: def.n_params,
            body: Body::compile(symbols, &def.steps),
            res: def.res.as_ref().map(op),
            tokens: def
                .token_steps
                .iter()
                .map(|t| (op(&t.token), guards(symbols, &t.guards)))
                .collect(),
            post: def.post.as_ref().map(|post| CompiledPost {
                body: Body::compile(symbols, &post.steps),
                facts: std::iter::once(&post.res)
                    .chain(&post.tokens)
                    .map(op)
                    .collect(),
            }),
        }
    }

    /// `token ==> f(args) == body`, and `token ==> (guards ==> g%pre(..))` for
    /// each call in the body: the callee's axioms are active exactly where this
    /// body's equation is and its own guards hold.
    ///
    /// The equation cannot be a merge, which is unconditional, so it is a term.
    /// Once the token is true, the `ite` is the equality, and the equality, then
    /// true, merges its operands.
    fn unfold<R: Rows>(&self, b: &mut Builder<'_, R>, call: Id, token: Id, args: &[Id]) {
        let mut vals = args.to_vec();
        self.body.build(b, TysId::NONE, &mut vals);
        if let Some(res) = self.res {
            let res = b.operand(&vals, res);
            let eq = b.host.bin(&b.rows, BinOp::Eq, call, res);
            let fact = b.implies(token, eq);
            b.assume(fact);
        }
        for (callee, guards) in &self.tokens {
            let callee = b.operand(&vals, *callee);
            let guarded = b.guarded_by(&vals, guards, callee);
            let fact = b.implies(token, guarded);
            b.assume(fact);
        }
    }

    /// `token ==> post`. Built from the arguments alone: it mentions no term of
    /// the body. It must not be stated without the token: a term `f'(a)` only
    /// says that the term exists, and unfolding builds the terms of dead
    /// branches too, where the precondition need not hold.
    fn state_post<R: Rows>(&self, b: &mut Builder<'_, R>, token: Id, args: &[Id]) {
        let Some(post) = &self.post else { return };
        let mut vals = args.to_vec();
        post.body.build(b, TysId::NONE, &mut vals);
        for &fact in &post.facts {
            let fact = b.operand(&vals, fact);
            let fact = b.implies(token, fact);
            b.assume(fact);
        }
    }
}

/// A definition once it is published: compiled into the program's interner, and
/// named by this handle from then on. Publishing it once and not in every graph
/// that installs it keeps one copy per program.
#[derive(Clone, Copy)]
pub(crate) struct PublishedDef {
    /// Its [`CompiledDef`], by [`Symbols::def`].
    compiled: u32,
    n_params: usize,
    /// See [`FunctionDefinition::limited`].
    limited: Option<FuncId>,
    has_post: bool,
}

impl PublishedDef {
    pub(crate) fn publish(symbols: &Symbols, def: FunctionDefinition) -> Self {
        Self {
            n_params: def.n_params,
            limited: def.limited,
            has_post: def.post.is_some(),
            compiled: symbols.add_def(CompiledDef::compile(symbols, def)),
        }
    }
}

pub(crate) struct Actions {
    /// `(definition, head, types, call, token, generation, args..)`, where
    /// `generation` is the call's own (its `Table::Depth` row).
    unfold: ExternalFunctionId,
    post: ExternalFunctionId,
    /// `(twin or quantifier, types, call, generation, args..)`.
    everywhere: ExternalFunctionId,
}

/// Keys of one-time actions start with a tag no interned head has.
const UNFOLDED: Id = Id(u32::MAX - 1);
const POSTED: Id = Id(u32::MAX - 2);

/// Whether the call `head[tys](args)`, of generation `generation`, gets the
/// treatment `tag`: for the first time, or again because the call is
/// shallower than when it got it, so that what it builds is too
/// (`Host::built_again`).
fn takes<R: Rows>(
    b: &mut Builder<'_, R>,
    tag: Id,
    head: Id,
    tys: Id,
    args: &[Id],
    generation: GenerationId,
) -> bool {
    let mut key = vec![tag, head, tys];
    key.extend(args.iter().map(|&a| b.host.find(a)));
    let before = b.host.taken_at(&key);
    if before.is_some_and(|at| !(b.host.symbols()).generation_shallower(generation, at)) {
        return false;
    }
    b.host.take_at(&key, generation);
    true
}

impl Actions {
    pub(crate) fn register(db: &mut Db) -> Self {
        let definition = |symbols: &Symbols, def: Id, args: &[Id]| {
            let def = symbols.def(def.0);
            assert_eq!(args.len(), def.n_params, "function unfold arity");
            def
        };
        Self {
            unfold: action(db, move |act, args| {
                let [def, head, tys, call, token, generation, args @ ..] = args else {
                    unreachable!()
                };
                let generation = GenerationId(generation.0);
                let mut b = act.builder();
                if takes(&mut b, UNFOLDED, *head, *tys, args, generation) {
                    let def = definition(b.host.symbols(), *def, args);
                    as_deep_as(&mut b, generation, |b| {
                        def.unfold(b, *call, *token, args);
                        def.state_post(b, *token, args);
                    });
                }
            }),
            post: action(db, move |act, args| {
                let [def, head, tys, _call, token, generation, args @ ..] = args else {
                    unreachable!()
                };
                let generation = GenerationId(generation.0);
                let mut b = act.builder();
                if takes(&mut b, POSTED, *head, *tys, args, generation) {
                    let def = definition(b.host.symbols(), *def, args);
                    as_deep_as(&mut b, generation, |b| {
                        def.state_post(b, *token, args);
                    });
                }
            }),
            everywhere: action(db, |act, args| {
                let [head, tys, call, generation, args @ ..] = args else {
                    unreachable!()
                };
                let generation = GenerationId(generation.0);
                let mut b = act.builder();
                let head = HeadId(head.0);
                if let Head::Forall(_) = b.host.symbols().head_of(head) {
                    // Of no generation: it is as true as an axiom, however deep the term is.
                    let quantifier = b.host.app(&b.rows, head, TysId::NONE, &[]);
                    b.assume(quantifier);
                    return;
                }
                as_deep_as(&mut b, generation, |b| {
                    let twin = b.host.app(&b.rows, head, TysId(tys.0), args);
                    b.host.union(*call, twin);
                });
            }),
        }
    }
}

/// The rules for functions of `n` parameters.
pub(super) fn install_arity(g: &mut EGraph, n: usize) {
    let prims = g.prims();
    let p = &prims.function;
    let app = |r: &mut Rule<'_>, head: &Term, tys: &Term, args: &[Term], x: &Term| {
        let mut row = vec![head.clone(), tys.clone()];
        row.extend_from_slice(args);
        row.push(x.clone());
        r.row(Table::App(n), &row);
    };
    // The call `head[tys](args)` of class `x`. Its own generation: a rule is
    // found again when the call becomes shallower.
    let call = |r: &mut Rule<'_>, head: &Term, tys: &Term, args: &[Term], x: &Term| {
        let mut key = vec![head.clone(), tys.clone()];
        key.extend_from_slice(args);
        applied(r, key, Some(x))
    };
    for (name, table, act) in [
        ("function-unfold", Table::Unfold, p.unfold),
        ("function-post", Table::Post, p.post),
    ] {
        g.rule(Phase::Instantiate, name, |r| {
            let [f, pre, def, tys] = r.symbols();
            let [x, token] = r.classes();
            let args: Vec<Term> = (0..n).map(|_| r.class()).collect();
            r.row(table, &[f.clone(), pre.clone(), def.clone()]);
            let generation = call(r, &f, &tys, &args, &x);
            let no_tys = r.sym(TysId::NONE.0);
            app(r, &pre, &no_tys, &args, &token);
            let mut row = vec![def, f, tys, x, token, generation];
            row.extend(args);
            r.run(act, &row);
        });
    }
    // A recursive function's calls in its own body go to its limited twin `f'`,
    // which does not unfold, so that unfolding stops after one level. `f(args)
    // == f'(args)` holds at every occurrence (Silicon's `limitedAxiom`), token
    // or not: a fact stated about `f'` must reach an `f` that arrived through a
    // callee's postcondition. It only ever makes an `f'` from an `f`.
    //
    // The same rule states the quantifier that defines a function ([`install_definition`]).
    g.rule(Phase::Instantiate, "function-everywhere", |r| {
        let [f, head, tys] = r.symbols();
        let x = r.class();
        let args: Vec<Term> = (0..n).map(|_| r.class()).collect();
        r.row(Table::Everywhere, &[f.clone(), head.clone()]);
        let generation = call(r, &f, &tys, &args, &x);
        let mut row = vec![head, tys, x, generation];
        row.extend(args);
        r.run(p.everywhere, &row);
    });
}

fn define(g: &mut EGraph, table: Table, f: FuncId, token: FuncId, def: PublishedDef) {
    g.ensure_arity(def.n_params);
    let [f, token] = [f, token].map(|f| Id(g.symbols().func(f).0));
    g.insert(table, &[f, token, Id(def.compiled)]);
}

/// Let calls of `f` unfold to `def` behind the token `open` if `f` has one
/// ([`FuncRegistry::open_token`](crate::verify::func_registry::FuncRegistry::open_token)),
/// otherwise behind `pre`. The postcondition is behind `pre` in any case. For a recursive
/// function, also connect `f` with its limited twin, and state the postcondition
/// at the twin's occurrences, which unfolding a recursive body produces.
pub(crate) fn install_unfold(
    g: &mut EGraph,
    f: FuncId,
    pre: FuncId,
    open: Option<FuncId>,
    def: PublishedDef,
) {
    define(g, Table::Unfold, f, open.unwrap_or(pre), def);
    if open.is_some() && def.has_post {
        install_post(g, f, pre, def);
    }
    if let Some(twin) = def.limited {
        let row = [f, twin].map(|f| Id(g.symbols().func(f).0));
        g.insert(Table::Everywhere, &row);
        if def.has_post {
            install_post(g, twin, pre, def);
        }
    }
}

/// Let `quantifier`, which has no captures and holds on every path, define `f` or say what
/// is known of it: it is stated in every graph that has an application of `f`, whatever built
/// that term, and in no other.
pub(crate) fn install_definition(g: &mut EGraph, f: FuncId, quantifier: RecipeId) {
    let symbols = g.symbols();
    let row = [Head::Func(f), Head::Forall(quantifier)].map(|h| Id(symbols.head(h).0));
    g.insert(Table::Everywhere, &row);
}

/// State the postcondition of `def` at calls of `f`, behind `token(args)`, and unfold
/// nothing. This is what a member of a recursion cycle may assume about the calls that it
/// makes into the cycle while it is verified (Silicon's phase-1 `post` axiom). `token` is
/// then [`FuncRegistry::made_token`](crate::verify::func_registry::FuncRegistry::made_token),
/// which holds only on the path that makes the call.
pub(crate) fn install_post(g: &mut EGraph, f: FuncId, token: FuncId, def: PublishedDef) {
    define(g, Table::Post, f, token, def);
}
