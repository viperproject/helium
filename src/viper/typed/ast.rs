use lasso::Spur;

use crate::position::Position;
use crate::viper::Interner;

#[derive(Debug, PartialEq)]
pub struct Program {
    pub decls: Vec<Declaration>,
    /// The symbol alphabet every `Spur` in this program resolves through.
    pub interner: Interner,
}

/// A resolved identifier string.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Ident(pub Spur);

/// An identifier bundled with its explicit type (e.g., `x: Int`).
#[derive(Debug, Clone, PartialEq)]
pub struct TypedIdent {
    /// That of the name.
    pub pos: Position,
    pub name: Ident,
    pub ty: Type,
}

#[derive(Debug, Clone, PartialEq)]
pub enum BuiltinCollection {
    Seq(Box<Type>),
    Set(Box<Type>),
    MultiSet(Box<Type>),
    Map(Box<Type>, Box<Type>),
}

#[derive(Debug, Clone, PartialEq)]
pub enum Type {
    Bool,
    Int,
    Real,
    Ref,
    Generic(Ident),
    Collection(BuiltinCollection),
    Domain(Ident, Vec<Type>),
}

impl Type {
    /// Lower a parsed type. The parser emits every named type as a `Domain`, so
    /// a type parameter in scope (`type_params`) arrives as `Domain(T, [])` and
    /// becomes `Generic(T)` here.
    pub fn lower(ty: &crate::viper::parsed::ast::Type, type_params: &[Spur]) -> Self {
        use crate::viper::parsed::ast::TypeKind as A;
        let lower = |ty| Self::lower(ty, type_params);
        let boxed = |ty| Box::new(lower(ty));
        match &ty.kind {
            A::Bool => Type::Bool,
            A::Int => Type::Int,
            A::Real => Type::Real,
            A::Ref => Type::Ref,
            A::Domain(id, args) if args.is_empty() && type_params.contains(&id.id()) => {
                Type::Generic(Ident(id.id()))
            }
            A::Domain(id, args) => Type::Domain(Ident(id.id()), args.iter().map(lower).collect()),
            A::Seq(ty) => Type::Collection(BuiltinCollection::Seq(boxed(ty))),
            A::Set(ty) => Type::Collection(BuiltinCollection::Set(boxed(ty))),
            A::Map(k, v) => Type::Collection(BuiltinCollection::Map(boxed(k), boxed(v))),
            A::Multiset(ty) => Type::Collection(BuiltinCollection::MultiSet(boxed(ty))),
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum UnOp {
    Not,
    Neg,
    Cardinality,
}
#[derive(Debug, Clone, PartialEq)]
pub enum BinOp {
    Or,
    And,
    Implies,
    Iff,
    Eq,
    Neq,

    Lt,
    Le,
    Gt,
    Ge,

    Plus,
    Minus,
    Mult,
    Div,
    /// Integer division (`\`) — `Int` operands only, unlike `Div`.
    IntDiv,
    Mod,

    In,
    Union,
    SetMinus,
    Intersection,
    Subset,
    Concat,
    Range,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Literal {
    Bool(bool),
    Int(num::BigInt),
    Real(num::BigRational),
    Null,
    Wildcard,
}

/// A pure expression bundled with its synthesized type.
#[derive(Debug, Clone, PartialEq)]
pub struct TypedPureExp<Ext> {
    pub ty: Type,
    pub exp: Box<PureExpKind<Ext>>,
    pub pos: Position,
}

/// A generic function or predicate call.
#[derive(Debug, Clone, PartialEq)]
pub struct Call<Ext> {
    pub name: Ident,
    pub args: Vec<TypedPureExp<Ext>>,
}

/// A call of a Viper `function`.
#[derive(Debug, Clone, PartialEq)]
pub struct FunctionCall<Ext> {
    pub call: Call<Ext>,
    /// `@reveal()`: the call sees the body also of an [opaque](Function::opaque) function.
    pub reveal: bool,
}

/// The **heap-free** core expression variants — exactly those legal in a domain
/// axiom. Heap-dependent constructs (`e.f`, `unfolding`, calls to Viper
/// `function`s, `old`/`perm`/`result`) are supplied per context through `Ext`
/// (see [`HeapNode`]).
#[derive(Debug, Clone, PartialEq)]
pub enum PureExpKind<Ext> {
    Ident(Ident),
    Const(Literal),
    Unary(UnOp, TypedPureExp<Ext>),
    Binary(BinOp, TypedPureExp<Ext>, TypedPureExp<Ext>),
    Ternary {
        if_: TypedPureExp<Ext>,
        then: TypedPureExp<Ext>,
        else_: TypedPureExp<Ext>,
    },
    LetIn {
        binder: Ident,
        value: TypedPureExp<Ext>,
        exp: TypedPureExp<Ext>,
    },
    /// Call to a domain function (pure).
    DomainFunctionCall(Call<Ext>),
    /// Constructor call of an ADT variant.
    AdtConstructor(Call<Ext>),
    /// A projection from an ADT.
    AdtDestructor(TypedPureExp<Ext>, Ident),
    /// A variant check on an ADT (e.g., `e.isCons(list)`).
    AdtDiscriminator(TypedPureExp<Ext>, Ident),
    /// `Seq(e1, ..., en)`; empty for `Seq[T]()`. The element type is the
    /// node's own `Seq[T]`.
    SeqLit(Vec<TypedPureExp<Ext>>),
    /// `Set(e1, ..., en)`; empty for `Set[T]()`. The element type is the
    /// node's own `Set[T]`.
    SetLit(Vec<TypedPureExp<Ext>>),
    /// `Multiset(e1, ..., en)`; empty for `Multiset[T]()`. The element type
    /// is the node's own `Multiset[T]`.
    MultisetLit(Vec<TypedPureExp<Ext>>),
    /// `s[..]`: an index, a take, a drop, a slice, or an update of `s`.
    SeqIndex(TypedPureExp<Ext>, SeqIndexOp<Ext>),
    /// `Map(k1 := v1, ..., kn := vn)`; empty for `Map[K, V]()`. The key and
    /// value types are the node's own `Map[K, V]`.
    MapLit(Vec<(TypedPureExp<Ext>, TypedPureExp<Ext>)>),
    /// `m[..]`: a lookup or an update of the map `m`.
    MapIndex(TypedPureExp<Ext>, MapIndexOp<Ext>),
    /// `domain(m)`, the keys of `m`: a `Set[K]`.
    MapDomain(TypedPureExp<Ext>),
    /// `range(m)`, the values of `m`: a `Set[V]`.
    MapRange(TypedPureExp<Ext>),
    /// The context-specific extension — heap nodes (`Ext::Heap`), `old`, `perm`,
    /// `result`.
    Ext(Ext),
}

/// What `s[..]` does to the sequence `s`.
#[derive(Debug, Clone, PartialEq)]
pub enum SeqIndexOp<Ext> {
    /// `s[i]`
    Index(TypedPureExp<Ext>),
    /// `s[..n]`
    Take(TypedPureExp<Ext>),
    /// `s[n..]`
    Drop(TypedPureExp<Ext>),
    /// `s[a..b]`, i.e. `s[..b][a..]`
    Slice(TypedPureExp<Ext>, TypedPureExp<Ext>),
    /// `s[i := v]`
    Update(TypedPureExp<Ext>, TypedPureExp<Ext>),
}

/// The heap-reading expression constructs, shared by every heap-bearing context
/// (`Ext`): a field dereference, a Viper `function` call, and `unfolding`. A
/// domain axiom has only the call (see [`AxiomExt`]).
#[derive(Debug, Clone, PartialEq)]
pub enum HeapNode<Ext> {
    /// Heap field access: `e.f` where `f` is a Viper `field` declaration.
    Field(TypedPureExp<Ext>, Ident),
    /// Call to a (heap-dependent) Viper `function`.
    FunctionCall(FunctionCall<Ext>),
    /// Evaluates the inner expression under a temporary unfolding of the predicate.
    Unfolding(PredicateWithPerm<Ext>, TypedPureExp<Ext>),
}

/// An expression that asserts or transfers heap resources.
#[derive(Debug, Clone, PartialEq)]
pub struct SpatialExp<PureExt> {
    pub exp: Box<SpatialExpKind<PureExt>>,
    /// That of the member or the loop if several clauses of it are joined to one assertion.
    pub pos: Position,
}

#[derive(Debug, Clone, PartialEq)]
pub enum SpatialExpKind<PureExt> {
    /// `let x == (value) in body`, with an assertion `body`.
    LetIn(Ident, TypedPureExp<PureExt>, SpatialExp<PureExt>),
    Implies(TypedPureExp<PureExt>, SpatialExp<PureExt>),
    Conj(SpatialExp<PureExt>, SpatialExp<PureExt>),
    Ternary {
        if_: TypedPureExp<PureExt>,
        then: SpatialExp<PureExt>,
        else_: SpatialExp<PureExt>,
    },
    /// Represents `acc(resource, perm)`.
    Acc(ResourceExp<PureExt>, TypedPureExp<PureExt>),
    /// Lifts a pure boolean expression into the spatial context.
    Pure(TypedPureExp<PureExt>),
    /// `[A, B]`: `A` where the assertion is inhaled (or assumed), `B` where it is
    /// exhaled (or asserted). Never inside a quantifier or a predicate body, and
    /// without permissions in a function contract: typechecking rejects those.
    InhaleExhale(SpatialExp<PureExt>, SpatialExp<PureExt>),

    Forall(Box<QuantPerm<PureExt>>),
}

/// A quantified permission `forall xs :: cond ==> acc(res, perm)`. Its innards
/// are typed with the **host's** extension, like a pure [`Forall`]'s: a heap
/// read in the condition, receiver or amount (`x.next.f`) is legal wherever the
/// host allows one. Translation decides what a quantifier body can lower.
#[derive(Debug, Clone, PartialEq)]
pub struct QuantPerm<Ext> {
    pub bound: Vec<TypedIdent>,
    pub triggers: Vec<Vec<TriggerTerm<Ext>>>, // may be empty
    /// No user triggers, and the location `f(e(xs))` can serve as the trigger.
    pub location_trigger: bool,
    pub cond: TypedPureExp<Ext>, // conjunction of the guards on the path
    pub res: ResourceExp<Ext>,
    pub perm: TypedPureExp<Ext>,
}

/// The valid targets for acc or perm queries.
#[derive(Debug, Clone, PartialEq)]
pub struct ResourceExp<PureExt> {
    pub exp: Box<ResourceExpKind<PureExt>>,
    pub pos: Position,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ResourceExpKind<PureExt> {
    /// A mutable heap location: `e.f`
    Field(TypedPureExp<PureExt>, Ident),
    /// A spatial predicate: `P(args)`
    PredicateCall(Call<PureExt>),
}

/// A predicate call bundled with an explicit permission amount.
#[derive(Debug, Clone, PartialEq)]
pub struct PredicateWithPerm<PureExt> {
    pub pos: Position,
    pub pred_call: Call<PureExt>,
    pub perm: TypedPureExp<PureExt>,
}

/// Heap access with **no** state extension: predicate bodies, function
/// preconditions and bodies. (`old`/`perm`/`result` are not available here.)
#[derive(Debug, Clone, PartialEq)]
pub enum HeapExt {
    Heap(HeapNode<HeapExt>),
    /// A pure `forall` quantifier (innards typed with this extension; see [`Forall`]).
    Forall(Box<Forall<HeapExt>>),
}

/// The extensions allowed in a domain axiom: a call to a Viper `function`
/// (Viper's only restriction on such calls is that the callee has **no
/// precondition**, which also makes it heap-free), and a pure `forall`
/// quantifier. Field access, `unfolding`, `old`, `perm`, and `result` remain
/// illegal.
///
/// The no-precondition rule is enforced during **typechecking**, by
/// `check_axiom_function_calls` (`viper::typecheck`, raising
/// `TypeError::PreconditionedFunctionInAxiom`) — not after lowering. That check
/// runs *only* over domain axioms, and it bars **any** precondition, heap-free
/// ones included. A `forall` hosted in a contract, a statement, or a predicate
/// body is typed with its host's extension instead (see [`Forall`]) and never
/// reaches it.
#[derive(Debug, Clone, PartialEq)]
pub enum AxiomExt {
    FunctionCall(FunctionCall<AxiomExt>),
    Forall(Box<Forall<AxiomExt>>),
}

/// A pure universal quantifier: `forall x: T, ... :: { trig } body`. The `body`
/// is boolean; `triggers` is a disjunction of trigger *groups*, each a
/// conjunction of trigger terms (Viper's `{ .. }{ .. }` syntax). An
/// `exists` is lowered to a negated `forall` of the negated body.
///
/// Triggers and body are typed with the **host's** extension `Ext`: a
/// quantifier body allows what its host allows (a domain axiom's nothing
/// heap-flavoured, a method body's field reads and labelled `old`, ...).
/// Typecheck states only what the host permits; which of those constructs a
/// quantifier body can be *lowered* with is translation's call
/// (`translate::pure_exp`, `HeapCtx::in_quantifier`). Free variables of the
/// enclosing scope, `result` among them, are permitted — translation turns
/// them into captures.
#[derive(Debug, Clone, PartialEq)]
pub struct Forall<Ext> {
    pub bound: Vec<TypedIdent>,
    pub triggers: Vec<Vec<TriggerTerm<Ext>>>,
    /// What each of `triggers` states about its instances (`@helium.depth`).
    pub depths: Vec<crate::viper::annotations::InstDepth>,
    pub body: TypedPureExp<Ext>,
}

/// One term of a trigger group (of a [`Forall`] or a [`QuantPerm`]).
#[derive(Debug, Clone, PartialEq)]
pub enum TriggerTerm<Ext> {
    /// An application or collection operation. At the root, an unlabelled
    /// `old` may wrap a function or domain function call without field reads.
    Exp(TypedPureExp<Ext>),
    /// A location at the trigger's root: a field read `e.f` or a predicate
    /// instance `P(args)`. It matches the location term `f(e)` / `P(args)`,
    /// which every read, `acc`, `fold`, `unfold` and `unfolding` of it builds.
    /// Below the root, `e.f` matches the value read from the heap instead.
    /// A predicate instance has no value and can only appear at the root.
    Location(ResourceExp<Ext>),
}

/// Extensions allowed in function postconditions: heap access. `result` is an
/// ordinary identifier, bound by translation.
#[derive(Debug, Clone, PartialEq)]
pub enum FuncEnsuresExt {
    Heap(HeapNode<FuncEnsuresExt>),
    Old(TypedPureExp<FuncEnsuresExt>),
    /// A pure `forall` quantifier (innards typed with this extension; see [`Forall`]).
    Forall(Box<Forall<Self>>),
}

/// Extensions allowed in a method's body and contract: heap access + labelled
/// `old` + `perm`. Typecheck rejects what a contract may not use.
#[derive(Debug, Clone, PartialEq)]
pub enum MethodBodyExt {
    Heap(HeapNode<MethodBodyExt>),
    Old(Option<Spur>, TypedPureExp<MethodBodyExt>),
    Perm(ResourceExp<MethodBodyExt>),
    /// A pure `forall` quantifier (innards typed with this extension; see [`Forall`]).
    Forall(Box<Forall<Self>>),
}

pub type PureMethodExp = TypedPureExp<MethodBodyExt>;
pub type SpatialMethodExp = SpatialExp<MethodBodyExt>;

#[derive(Debug, Clone, PartialEq)]
pub struct StmtBlock {
    pub stmts: Vec<Statement>,
    pub pos: Position,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Statement {
    pub kind: StatementKind,
    pub pos: Position,
}

#[derive(Debug, Clone, PartialEq)]
pub enum StatementKind {
    Assume(SpatialMethodExp),
    Assert(SpatialMethodExp),
    /// `refute A`: succeeds iff `A` is **not** provable in this state. It
    /// holds no permission.
    Refute(SpatialMethodExp),
    Inhale(SpatialMethodExp),
    Exhale(SpatialMethodExp),
    If(PureMethodExp, StmtBlock, Option<StmtBlock>),
    /// Variable declaration (e.g., `var x: Int := 5`)
    Var(Vec<TypedIdent>, Option<AssignRhs>),
    /// Imperative assignment (e.g., `x, y.f := 1, 2`)
    Assign(Vec<AssignLhs>, AssignRhs),
    Block(StmtBlock),
    Fold(PredicateWithPerm<MethodBodyExt>),
    Unfold(PredicateWithPerm<MethodBodyExt>),
    /// Label marking a heap state for `old[L](...)` to refer back to; also a
    /// jump target for `goto`.
    ///
    /// A label may carry loop invariants (`label L invariant A invariant B`) —
    /// Silver's `Label(name, invs)`, conjoined here. They are the invariants of the
    /// loop whose head this label is, and every `goto L` reaching it must
    /// re-establish them. This is how Prusti transmits loop invariants, since it emits
    /// goto-CFGs with no `while` at all.
    Label(Spur, Option<SpatialMethodExp>),
    /// `goto L`: unconditional jump to the block labelled `L`.
    Goto(Spur),
    /// `while (c) invariant A { .. }`, the invariants conjoined.
    ///
    /// Kept structured all the way to CFG construction: a `while` head needs no
    /// name, so an earlier `label`+`goto` rewrite would mint a synthetic identifier
    /// for nothing and lose the source shape diagnostics want. `viper::cfg` turns it
    /// into the same head/body/back-edge structure a hand-written `goto` loop
    /// produces, so there is one loop shape downstream of the CFG.
    ///
    /// `decreases` clauses are dropped by typechecking.
    // TODO(loops): termination — `decreases` is parsed and ignored.
    While(PureMethodExp, Option<SpatialMethodExp>, StmtBlock),
}

#[derive(Debug, Clone, PartialEq)]
pub enum AssignLhs {
    /// Field assignment to `e.f` where `e` is of type `Ref`.
    Field(PureMethodExp, Ident),
    /// Local variable assignment.
    Var(Ident),
}

#[derive(Debug, Clone, PartialEq)]
pub enum AssignRhs {
    /// `new(f1, f2)`. The typechecker expands `new(*)` to every declared
    /// field, so the list is always explicit here.
    New(Vec<Ident>),
    MethodCall(Call<MethodBodyExt>),
    Exp(PureMethodExp),
}

#[derive(Debug, Clone, PartialEq)]
pub enum Declaration {
    Function(Function),
    Predicate(Predicate),
    Method(Method),
    Field(Field),
    Adt(Adt),
    Domain(Domain),
}

#[derive(Debug, Clone, PartialEq)]
pub struct Domain {
    pub pos: Position,
    pub name: Ident,
    pub type_params: Vec<Ident>,
    pub functions: Vec<DomainFunction>,
    pub axioms: Vec<Axiom>,
}

/// A ground (quantifier-free) domain axiom: a closed boolean expression over
/// domain functions, ADT operations, and precondition-free Viper `function`s.
/// Implicitly generic over any of the owning domain's type parameters it
/// mentions (an unconstrained instantiation defaults to the parameter itself,
/// mirroring Silver's `ground()` rule).
#[derive(Debug, Clone, PartialEq)]
pub struct Axiom {
    pub pos: Position,
    pub name: Option<Ident>,
    pub exp: TypedPureExp<AxiomExt>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Adt {
    pub pos: Position,
    pub name: Ident,
    pub type_params: Vec<Ident>,
    pub variants: Vec<AdtVariant>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct AdtVariant {
    pub pos: Position,
    pub name: Ident,
    pub params: Vec<TypedIdent>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Field(pub TypedIdent);

#[derive(Debug, Clone, PartialEq)]
pub struct DomainFunction {
    pub pos: Position,
    /// Declared `unique`: a nullary constant distinct from every other unique
    /// constant of the same type, program-wide.
    pub unique: bool,
    pub name: Ident,
    /// Without names: a parameter need not have one, and nothing refers to it.
    pub params: Vec<Type>,
    pub ret: Type,
}

/// A purely mathematical function that cannot mutate state.
#[derive(Debug, Clone, PartialEq)]
pub struct Function {
    pub pos: Position,
    pub name: Ident,
    pub params: Vec<TypedIdent>,
    pub ret: Type,
    pub requires: Option<SpatialExp<HeapExt>>,
    /// Holds no `acc`; an assertion only so that it can hold a pair `[A, B]`.
    pub ensures: Option<SpatialExp<FuncEnsuresExt>>,
    pub body: Option<TypedPureExp<HeapExt>>,
    /// `@opaque()`: only a call that reveals it ([`FunctionCall::reveal`]) sees the body.
    /// Every call sees the postcondition.
    pub opaque: bool,
}

/// An imperative sub-routine that can mutate the heap.
#[derive(Debug, Clone, PartialEq)]
pub struct Method {
    pub pos: Position,
    pub name: Ident,
    pub params: Vec<TypedIdent>,
    pub rets: Vec<TypedIdent>,
    pub requires: Option<SpatialExp<MethodBodyExt>>,
    pub ensures: Option<SpatialExp<MethodBodyExt>>,
    pub body: Option<StmtBlock>,
}

/// A spatial macro representing a fraction of the heap.
#[derive(Debug, Clone, PartialEq)]
pub struct Predicate {
    pub pos: Position,
    pub name: Ident,
    pub params: Vec<TypedIdent>,
    pub body: Option<SpatialExp<HeapExt>>,
}

/// What `m[..]` does to the map `m`. Written like the sequence index and
/// update; typecheck tells them apart by the type of `m`.
#[derive(Debug, Clone, PartialEq)]
pub enum MapIndexOp<Ext> {
    /// `m[k]`
    Lookup(TypedPureExp<Ext>),
    /// `m[k := v]`
    Update(TypedPureExp<Ext>, TypedPureExp<Ext>),
}

impl<Ext> MapIndexOp<Ext> {
    /// The operands besides the map itself, in source order.
    pub fn operands(&self) -> Vec<&TypedPureExp<Ext>> {
        match self {
            MapIndexOp::Lookup(k) => vec![k],
            MapIndexOp::Update(k, v) => vec![k, v],
        }
    }
}

impl<Ext> SeqIndexOp<Ext> {
    /// The operands besides the sequence itself, in source order.
    pub fn operands(&self) -> Vec<&TypedPureExp<Ext>> {
        match self {
            SeqIndexOp::Index(e) | SeqIndexOp::Take(e) | SeqIndexOp::Drop(e) => vec![e],
            SeqIndexOp::Slice(a, b) | SeqIndexOp::Update(a, b) => vec![a, b],
        }
    }
}
