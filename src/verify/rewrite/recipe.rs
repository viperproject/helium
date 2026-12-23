//! Axiom recipes and instance building: the pure forms an axiom or function body
//! is recorded as ([`AxiomPure`], [`AxiomInst`]), their compiled form with every
//! symbol interned ([`Body`]), and the one function that builds a body's terms
//! at given arguments ([`Body::build`]).
//!
//! Independent of quantifiers: instantiating one is one user, unfolding a
//! function another, grafting a resource's body a third.

use crate::verify::egraph::symbols::{Head, HeadId, LitId, Symbols, TysId};
use crate::verify::egraph::{Builder, EGraph, FALSE, Id, Rows, TRUE};
use crate::verify::lang::{FuncId, RecipeId};
use crate::vmir::{BinOp, CollKind, CollOp, Polarity, Type, Val};

/// A pure step of a prepared body. Mirrors the `PureInst` subset legal in an
/// axiom, with every callee resolved to its verifier `FuncId` up front (the
/// applier has no registry access). Its type arguments are ground, except in a
/// generic axiom's quantifier, where they may mention its `Generic(i)` until an
/// instantiation substitutes them ([`subst_types`]).
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum AxiomPure {
    Binary(BinOp, Val, Val),
    Ternary(Val, Val, Val),
    RealCast(Val),
    App {
        func: FuncId,
        type_args: Vec<Type>,
        args: Vec<Val>,
    },
    Coll {
        tys: Box<[Type]>,
        op: CollOp,
        args: Vec<Val>,
    },
    CollLit {
        kind: CollKind,
        elem_ty: Type,
        elem: Val,
    },
}

/// One step of a prepared body, which has a value: a pure step, or a nested
/// `forall` — materialized as a [`Symbolic::Forall`] node whose capture
/// children are resolved through the *enclosing* instance's temps, so an outer
/// instantiation bakes its σ into the inner quantifier and the generic rule picks
/// the new node up on the next iteration.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum AxiomInst {
    Val(AxiomPure),
    Forall {
        recipe: RecipeId,
        /// The inner node's type payload (see [`Symbolic::Forall`]), in the
        /// enclosing body's type parameters: open (`Generic(i)`) until the
        /// enclosing instantiation substitutes it.
        type_args: Vec<Type>,
        caps: Vec<Val>,
    },
}

/// A token that a quantifier's body needs: the `f%pre` of a call, or the token
/// of a nested quantifier that makes calls ([`Calls`]). `guards` is the path
/// condition inside the body, outermost first.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) struct Call {
    pub(crate) token: FuncId,
    pub(crate) type_args: Vec<Type>,
    pub(crate) args: Vec<Val>,
    pub(crate) guards: Vec<(Val, Polarity)>,
}

/// The calls of a quantifier's body, behind the quantifier's own token:
/// `checked<types>(caps) ==> forall binders :: guards ==> token(args)` for each. The
/// token is assumed where the body was shown to be well-defined, or belongs to an
/// axiom, which is trusted to be
/// ([`VerifyContext::assume_calls_checked`](crate::verify::context::VerifyContext::assume_calls_checked)).
///
/// The quantifier's truth is no substitute: `forall i :: f(i) == f(i)` is true
/// where nothing shows the precondition of `f`.
pub(crate) struct Calls {
    pub(crate) checked: FuncId,
    pub(crate) calls: Vec<Call>,
}

/// A value of a body: a temp (an argument of the body, or the value of one of its
/// steps) or a literal.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Operand {
    Temp(u32),
    Lit(LitId),
}

/// An [`AxiomInst`] with its symbols interned.
#[derive(Clone, Debug)]
pub(crate) enum Step {
    Bin(BinOp, [Operand; 2]),
    Ite([Operand; 3]),
    Cast(Operand),
    App {
        head: HeadId,
        tys: TysId,
        args: Box<[Operand]>,
    },
    /// The equality of two collections: the typed operation and the untyped
    /// `==`, which share a class.
    CollEq {
        head: HeadId,
        tys: TysId,
        args: [Operand; 2],
    },
}

/// A conjunction of literals, outermost first.
pub(crate) type Guards = Box<[(Operand, Polarity)]>;

/// A body, compiled.
#[derive(Clone, Debug)]
pub(crate) struct Body {
    pub(crate) steps: Box<[Step]>,
}

pub(crate) fn operand(symbols: &Symbols, v: &Val) -> Operand {
    match v {
        Val::Temp(n) => Operand::Temp(*n as u32),
        Val::Literal(l) => Operand::Lit(symbols.lit(l)),
    }
}

fn operands(symbols: &Symbols, vs: &[Val]) -> Box<[Operand]> {
    vs.iter().map(|v| operand(symbols, v)).collect()
}

pub(crate) fn guards(symbols: &Symbols, guards: &[(Val, Polarity)]) -> Guards {
    guards
        .iter()
        .map(|(v, p)| (operand(symbols, v), *p))
        .collect()
}

impl Step {
    fn compile(symbols: &Symbols, inst: &AxiomInst) -> Step {
        let op = |v: &Val| operand(symbols, v);
        match inst {
            AxiomInst::Val(AxiomPure::Binary(o, l, r)) => Step::Bin(*o, [op(l), op(r)]),
            AxiomInst::Val(AxiomPure::Ternary(c, t, e)) => Step::Ite([op(c), op(t), op(e)]),
            AxiomInst::Val(AxiomPure::RealCast(v)) => Step::Cast(op(v)),
            AxiomInst::Val(AxiomPure::App {
                func,
                type_args,
                args,
            }) => Step::App {
                head: symbols.func(*func),
                tys: symbols.tys(type_args),
                args: operands(symbols, args),
            },
            AxiomInst::Val(AxiomPure::Coll { tys, op: o, args }) => {
                let (head, tys) = (symbols.head(Head::Coll(*o)), symbols.tys(tys));
                if o.is_eq() {
                    let [l, r] = &args[..] else {
                        unreachable!("a collection equality has two operands")
                    };
                    Step::CollEq {
                        head,
                        tys,
                        args: [op(l), op(r)],
                    }
                } else {
                    Step::App {
                        head,
                        tys,
                        args: operands(symbols, args),
                    }
                }
            }
            AxiomInst::Val(AxiomPure::CollLit {
                kind,
                elem_ty,
                elem,
            }) => Step::App {
                head: symbols.head(Head::CollLit(*kind)),
                tys: symbols.tys(std::slice::from_ref(elem_ty)),
                args: Box::new([op(elem)]),
            },
            AxiomInst::Forall {
                recipe,
                type_args,
                caps,
            } => Step::App {
                head: symbols.head(Head::Forall(*recipe)),
                tys: symbols.tys(type_args),
                args: operands(symbols, caps),
            },
        }
    }
}

/// [`Calls`], compiled.
pub(crate) struct CompiledCalls {
    checked: HeadId,
    calls: Box<[(HeadId, TysId, Box<[Operand]>, Guards)]>,
}

impl CompiledCalls {
    pub(crate) fn compile(symbols: &Symbols, calls: &Calls) -> Self {
        let call = |c: &Call| {
            let (args, guards) = (operands(symbols, &c.args), guards(symbols, &c.guards));
            (
                symbols.func(c.token),
                symbols.tys(&c.type_args),
                args,
                guards,
            )
        };
        Self {
            checked: symbols.func(calls.checked),
            calls: calls.calls.iter().map(call).collect(),
        }
    }

    /// State the calls of the instance whose temps are `vals`, the first
    /// `n_caps` of them the captures.
    pub(crate) fn state<R: Rows>(
        &self,
        b: &mut Builder<'_, R>,
        payload: TysId,
        tys: TysId,
        vals: &[Id],
        n_caps: usize,
    ) {
        let checked = (b.host).app(&b.rows, self.checked, payload, &vals[..n_caps]);
        for (token, pattern, args, guards) in &self.calls {
            let at = b.host.symbols().subst(*pattern, tys);
            let args = b.args(vals, args);
            let token = b.host.app(&b.rows, *token, at, &args);
            let fact = b.guarded_by(vals, guards, token);
            let fact = b.implies(checked, fact);
            b.assume(fact);
        }
    }
}

type Args = smallvec::SmallVec<[Id; 8]>;

impl<R: Rows> Builder<'_, R> {
    /// The class of an operand of a body whose temps are `vals`.
    pub(crate) fn operand(&mut self, vals: &[Id], v: Operand) -> Id {
        match v {
            Operand::Temp(n) => vals[n as usize],
            Operand::Lit(l) => self.host.lit(&self.rows, l),
        }
    }

    fn args(&mut self, vals: &[Id], args: &[Operand]) -> Args {
        args.iter().map(|&v| self.operand(vals, v)).collect()
    }

    /// `c ==> x`.
    pub(crate) fn implies(&mut self, c: Id, x: Id) -> Id {
        self.host.ite(&self.rows, c, x, TRUE)
    }

    /// `guards ==> x`, as nested `ite`s with `true` on the dead sides.
    pub(crate) fn guarded(&mut self, guards: &[(Id, Polarity)], x: Id) -> Id {
        guards.iter().rev().fold(x, |x, &(g, pol)| match pol {
            Polarity::Positive => self.host.ite(&self.rows, g, x, TRUE),
            Polarity::Negative => self.host.ite(&self.rows, g, TRUE, x),
        })
    }

    /// [`Self::guarded`] with guards of a body whose temps are `vals`.
    pub(crate) fn guarded_by(&mut self, vals: &[Id], guards: &Guards, x: Id) -> Id {
        let guards: smallvec::SmallVec<[(Id, Polarity); 4]> = guards
            .iter()
            .map(|&(g, pol)| (self.operand(vals, g), pol))
            .collect();
        self.guarded(&guards, x)
    }

    /// The conjunction of `guards`, outermost first. An `and` is an `ite`.
    fn cube(&mut self, guards: &[(Id, Polarity)]) -> Id {
        guards.iter().rev().fold(TRUE, |x, &(g, pol)| match pol {
            Polarity::Positive => self.host.ite(&self.rows, g, x, FALSE),
            Polarity::Negative => self.host.ite(&self.rows, g, FALSE, x),
        })
    }

    pub(crate) fn assume(&mut self, x: Id) {
        self.host.union(x, TRUE);
    }
}

impl Body {
    pub(crate) fn compile(symbols: &Symbols, insts: &[AxiomInst]) -> Self {
        Self {
            steps: insts.iter().map(|i| Step::compile(symbols, i)).collect(),
        }
    }

    /// Build the body's terms, and state nothing about them. `vals` holds its
    /// leading temps (the captures and binders of a quantifier, the arguments
    /// of a function) and receives the value of every step. `tys` replaces the
    /// type parameters of a generic body.
    pub(crate) fn build<R: Rows>(&self, b: &mut Builder<'_, R>, tys: TysId, vals: &mut Vec<Id>) {
        let at = |b: &Builder<'_, R>, pattern: TysId| b.host.symbols().subst(pattern, tys);
        for step in &self.steps {
            let value = match step {
                Step::Bin(op, [l, r]) => {
                    let (l, r) = (b.operand(vals, *l), b.operand(vals, *r));
                    b.host.bin(&b.rows, *op, l, r)
                }
                Step::Ite(parts) => {
                    let [c, t, e] = parts.map(|v| b.operand(vals, v));
                    b.host.ite(&b.rows, c, t, e)
                }
                Step::Cast(x) => {
                    let x = b.operand(vals, *x);
                    b.host.cast(&b.rows, x)
                }
                Step::App { head, tys, args } => {
                    let args = b.args(vals, args);
                    let tys = at(b, *tys);
                    b.host.app(&b.rows, *head, tys, &args)
                }
                Step::CollEq { head, tys, args } => {
                    let [l, r] = args.map(|v| b.operand(vals, v));
                    let tys = at(b, *tys);
                    let typed = b.host.app(&b.rows, *head, tys, &[l, r]);
                    let eq = b.host.bin(&b.rows, BinOp::Eq, l, r);
                    b.host.union(typed, eq);
                    typed
                }
            };
            vals.push(value);
        }
    }
}

/// Build a body at the arguments `seed` and return the classes of its steps and of its
/// result `res`, assuming the orphan `g%pre(gargs)` tokens in `token_steps` that a
/// resource recipe carries (see
/// [`BodyRecipe::token_steps`](crate::verify::cert::BodyRecipe::token_steps)).
/// Building a token makes `g` unfold here; assuming it is what activates `g`'s
/// own axioms, so that a function application from a contract unfolds at a
/// client.
///
/// Two guard layers apply, outer first. `outer` is the **graft site's** path
/// condition: a resource grafted on one arm of a branch must not release its
/// callees' axioms on the other, exactly as a function call's token carries the
/// path condition it was made under. (There is no enclosing token to inherit: a
/// resource has none.) Then each token's own guards from inside the body.
///
/// Viper scopes an `unfolding`'s *heap*, not the facts derived under it:
/// `joiner.join` resets the heaps and assumes the recorded path conditions again
/// in conditional form (`Joiner.scala`, `PathConditions.scala:263`). So a token
/// made inside one legitimately outlives it, guarded by the branch conditions it
/// was derived under, which is what `outer` carries.
pub(crate) fn build_instance_releasing_tokens(
    egraph: &mut EGraph,
    insts: &[AxiomInst],
    res: &Val,
    seed: &[Id],
    token_steps: &[crate::verify::cert::TokenStep],
    outer: &[(Id, Polarity)],
) -> (Vec<Id>, Id) {
    let symbols = std::sync::Arc::clone(egraph.symbols());
    let body = Body::compile(&symbols, insts);
    let mut b = egraph.builder();
    let mut vals = seed.to_vec();
    body.build(&mut b, TysId::NONE, &mut vals);
    if !token_steps.is_empty() {
        // One cube for the whole graft, not one spine of guards per token.
        let cube = b.cube(outer);
        for ts in token_steps {
            let token = b.operand(&vals, operand(&symbols, &ts.token));
            let inner = b.guarded_by(&vals, &guards(&symbols, &ts.guards), token);
            let fact = b.implies(cube, inner);
            b.assume(fact);
        }
    }
    let res = b.operand(&vals, operand(&symbols, res));
    (vals.split_off(seed.len()), res)
}
