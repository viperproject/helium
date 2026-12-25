use crate::vmir::display::VmirDisplay;
use crate::vmir::{Inst, MemberId, TyParams, Type, Val};
use derive_generic_visitor::{Drive, DriveMut};
use lasso::Spur;
use std::fmt::{self, Display, Formatter};

/// A **pure, heap-free** function. Its value is a plain uninterpreted
/// application in the e-graph — no context heap. A Viper function's contracts
/// are *not* stored here: they are separate boolean functions (`f#requires`,
/// `f#ensures`) recorded in the frontend `contracts` map and stitched as pure
/// `assume`/`assert` at definition and call sites.
///
/// A **heap-dependent** function (one whose `requires` grants permission) is
/// still this same declaration: its `f#requires` is a self-framed `Resource`,
/// and the function takes that resource's snapshot as an ordinary trailing
/// parameter (`Type::Snap(req_id)`). Call sites build the snapshot with
/// a frame-only `exhale` of its `#requires`; the body reconstructs its precondition heap with
/// `HeapInst::a bound inhale` and reads it via `Deref`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Function {
    pub name: Spur,
    /// Generic over this many types (`Generic(0..n)` in `params` / `ret`). Only a
    /// domain function is generic: over the domain parameters its signature
    /// mentions, renumbered `0..n` in order of first occurrence. A call's
    /// [`FunctionCall::type_args`] instantiates them.
    pub ty_params: TyParams,
    pub params: Params,
    pub ret: Type,
    /// The function's definition, when it has a body. `None` ⟹ abstract /
    /// uninterpreted. A function with a body and contracts assumes `f#requires`
    /// at entry and asserts `f#ensures` at exit (via their calls); a boolean
    /// contract function (`f#requires` / `f#ensures`) stores the lowered
    /// pre/postcondition here.
    pub body: Option<FunctionBody>,
    /// The precondition: a boolean `Function` for a heap-free function, a self-framed
    /// `Resource` for one with a trailing [`Type::Snap`] parameter. Also set on the
    /// generated `f#ensures`, whose amounts mean what they mean in the precondition
    /// ([`Program::amounts`](crate::vmir::Program::amounts)).
    pub requires: Option<MemberId>,
    /// Contract link: the postcondition member (`f#ensures`, a boolean
    /// `Function`) applied to this function's params plus
    /// [`ContractArg::Result`] (plus the trailing snapshot param when
    /// heap-dependent). `Result` is only expressible here — a precondition
    /// cannot mention the result.
    pub ensures: Option<ContractCall>,
    /// A Viper `unique` domain function: a **nullary**, abstract constant
    /// (no params, no body, no contracts) whose value differs from that of every
    /// other unique function **of the same return type**, program-wide (across
    /// domains). A generic one is distinct at each instantiation of its type
    /// arguments. Nothing beyond that: it may equal a literal or any non-unique
    /// term. Only the domain translator sets this.
    pub unique: bool,
    /// Whether calls may leave the function closed ([`Opening::Closed`]) although it has a
    /// body. Every call of a function with a body that is not opaque is open.
    pub opaque: bool,
}

/// An argument of a postcondition link: a value over the owning function's params,
/// or the function's own result.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub enum ContractArg {
    Val(Val),
    Result,
}

/// A postcondition link: `member` applied to explicit `args`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct ContractCall {
    pub member: MemberId,
    pub args: Vec<ContractArg>,
}

/// A pure function body: a stream of pure/heap instructions plus the result
/// `Val`. Mirrors [`crate::vmir::ResourceBody`] but returns a single value with
/// no heap delta (a function produces a value, not a heap change).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct FunctionBody {
    pub insts: Vec<Inst>,
    pub res: Val,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub(super) struct Param {
    ty: Type,
    injective: bool,
}

/// The types of a function's parameters, and which of them are **injective**: two
/// applications of the function (with the same type arguments) that are equal have
/// equal arguments there. So `f(a, x) == f(b, y)` gives `a == b` if the first
/// parameter of `f` is injective, whatever is known of the second.
///
/// This is an assumption about the function, like an axiom, and nobody proves it: a
/// wrong mark proves `false`, for example one on a function from `Int` to `Bool`. A
/// function with a body, a precondition or a postcondition cannot have marks. The
/// translator marks every parameter of the location of a field or predicate, and no
/// others.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Params(Vec<Param>);

/// None of them is injective.
impl From<Vec<Type>> for Params {
    fn from(v: Vec<Type>) -> Self {
        v.into_iter().collect()
    }
}

/// None of them is injective.
impl FromIterator<Type> for Params {
    fn from_iter<I: IntoIterator<Item = Type>>(iter: I) -> Self {
        Self::new(iter, false)
    }
}

impl Params {
    fn new(types: impl IntoIterator<Item = Type>, injective: bool) -> Self {
        let param = |ty| Param { ty, injective };
        Self(types.into_iter().map(param).collect())
    }

    /// Parameters of these types, all of them injective.
    pub fn injective(types: impl IntoIterator<Item = Type>) -> Self {
        Self::new(types, true)
    }

    /// Mark the parameter at `position` as injective, in a program that does not come
    /// from the translator.
    pub fn mark_injective(&mut self, position: usize) {
        self.0[position].injective = true;
    }

    /// The positions of the injective parameters.
    pub fn injective_positions(&self) -> impl Iterator<Item = usize> {
        (0..self.len()).filter(|&i| self.0[i].injective)
    }

    /// The types of the parameters.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = &Type> + Clone {
        self.0.iter().map(|param| &param.ty)
    }
    pub fn len(&self) -> usize {
        self.0.len()
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

/// A function invocation.
///
/// A (possibly generic) function application. `type_args` records the result-type
/// instantiation for the verifier's `FuncApp` payload (empty for a fully-concrete
/// result). Always pure and heap-free: a heap-dependent function receives its
/// precondition snapshot (yielded by the frame-only `exhale` at the call site) as an
/// ordinary trailing argument.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct FunctionCall {
    pub function: MemberId,
    pub type_args: Vec<Type>,
    pub args: Args,
    /// **Export** this call's callee precondition token: when the body containing
    /// this call is replayed at a call site, release the callee's `%pre(args)`
    /// there under this call's path condition (Silicon's
    /// `bodyPreconditionPropagation`). Rendered as a leading `export`.
    ///
    /// Set by the translator, which knows why it emitted the call, rather than
    /// re-derived by the verifier from the call's shape. It is `true` for a
    /// genuine value-position use of a Viper `function` — the one whose result
    /// flows onward, so whose application really is materialized at the caller
    /// and really does need its token. A **contract** definition
    /// (`#requires` / `#ensures`) is no exception: it is an ordinary function and
    /// a call in its body is an ordinary value position, or the fact the contract
    /// carries is stranded at the client. It is `false` for:
    ///
    /// - an **obligation** call — `g#requires(gargs)` before a call, the entry
    ///   `assume f#requires(..)`, the exit `assert f#ensures(..)` — which feeds no
    ///   result, so no enclosing body has to re-mint it when replayed;
    /// - an application of a location function or a domain function, which are
    ///   not Viper `function`s at all: no axioms about them that a
    ///   token could activate;
    /// - every call in a **method body**, which nothing ever replays — there is no
    ///   later site for the token to be re-released at, and the verifier reads
    ///   this field only while building a recipe (`ctx.recipe.is_some()`, which a
    ///   method walk never sets).
    ///
    /// The verifier still mints the token *at* the call while checking this body
    /// itself; that is a different role of the same token (presence here vs.
    /// re-release there) and this flag does not govern it.
    pub export: bool,
    /// Whether the call sees the definition of its callee.
    pub opening: Opening,
}

/// Whether a call `f(args)` sees the definition of `f`. The postcondition of `f` holds
/// at every call.
///
/// It is a property of the call and not of `f`: a call that is [`Closed`](Self::Closed)
/// knows `f(args) == body` all the same where an open call with the same arguments has
/// stated it, since both are one value.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Opening {
    /// The call knows only the postcondition of `f`. If `f` has a body, it must be
    /// [`opaque`](Function::opaque). The translator writes it for a call of an `@opaque()`
    /// function without `@reveal()`, for a domain function, and for the address of a
    /// field or a predicate.
    Closed,
    /// The call also knows `f(args) == body`, if `f` has a body. Rendered as a leading
    /// `open`.
    ///
    /// A recursive call in a body is closed whatever this says, unless it stands in a
    /// quantifier, so that one call unfolds one step: it goes to a limited copy of `f`,
    /// which has no definition.
    Open,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub struct Args(Vec<Val>);

impl From<Vec<Val>> for Args {
    fn from(v: Vec<Val>) -> Self {
        Self(v)
    }
}

impl Args {
    pub fn iter(&self) -> std::slice::Iter<'_, Val> {
        self.0.iter()
    }
}

impl Display for VmirDisplay<'_, &'_ Params> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "(")?;
        for (i, param) in self.item.0.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            if param.injective {
                write!(f, "injective ")?;
            }
            write!(f, "e{i}: {}", self.with(&param.ty))?;
        }
        write!(f, ")")
    }
}

impl Display for VmirDisplay<'_, &Function> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        self.write_named(f, self.interner.resolve(&self.item.name))
    }
}

impl VmirDisplay<'_, &Function> {
    pub(super) fn write_named(&self, f: &mut impl fmt::Write, name: impl Display) -> fmt::Result {
        let params = &self.item.params;
        let ret = &self.item.ret;
        if self.item.unique {
            write!(f, "unique ")?;
        }
        if self.item.opaque {
            write!(f, "opaque ")?;
        }
        write!(
            f,
            "function {name}{}{} -> {}",
            self.item.ty_params,
            self.with(params),
            self.with(ret)
        )?;
        if let Some(rq) = &self.item.requires {
            write!(f, "\n  requires {}", self.member(*rq))?;
        }
        if let Some(en) = &self.item.ensures {
            write!(f, "\n  ensures {}", self.with(en))?;
        }
        // Heap-free: body heaps count from `h0`.
        match &self.item.body {
            None => Ok(()),
            Some(body) => {
                writeln!(f, " {{")?;
                write!(
                    f,
                    "{}",
                    self.with((self.item.params.0.len(), 0usize, 0usize, &body.insts[..]))
                )?;
                writeln!(f, "  result: {}", body.res)?;
                write!(f, "}}")
            }
        }
    }
}

impl Display for ContractArg {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            ContractArg::Val(v) => write!(f, "{v}"),
            ContractArg::Result => write!(f, "result"),
        }
    }
}

impl Display for VmirDisplay<'_, &'_ ContractCall> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}(", self.member(self.item.member))?;
        for (i, a) in self.item.args.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{a}")?;
        }
        write!(f, ")")
    }
}

impl Display for Args {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "(")?;
        for (i, arg) in self.0.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{arg}")?;
        }
        write!(f, ")")
    }
}

impl Display for VmirDisplay<'_, &'_ FunctionCall> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let function = self.member(self.item.function);
        let args = &self.item.args;
        if self.item.export {
            write!(f, "export ")?;
        }
        if self.item.opening == Opening::Open {
            write!(f, "open ")?;
        }
        write!(f, "{function}")?;
        // A generic call shows its full type-argument instantiation in angle
        // brackets (`[..]` is reserved for heaps / addr groups).
        if !self.item.type_args.is_empty() {
            write!(f, "<")?;
            for (i, t) in self.item.type_args.iter().enumerate() {
                if i > 0 {
                    write!(f, ", ")?;
                }
                write!(f, "{}", self.with(t))?;
            }
            write!(f, ">")?;
        }
        write!(f, "{args}")
    }
}
