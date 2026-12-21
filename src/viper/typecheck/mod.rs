use crate::dhash::{HashMap, HashSet};
use itertools::Itertools;
use lasso::Spur;
use rusttyc::{TcKey, TypeChecker, VarlessTypeChecker};

use crate::viper::{
    self, IdnDeclTyped, QuantifierKind, annotations,
    globals::{DtorInfo, GlobalSignature, Globals},
    interner::Interner,
    typed::{
        self, BinOp, Call, FuncEnsuresExt, Ident, Literal, MapIndexOp, MethodBodyExt,
        MethodEnsuresExt, PredicateWithPerm, PureExpKind, ResourceExp, ResourceExpKind, SeqIndexOp,
        SpatialExp, SpatialExpKind, TrigNode, TriggerTerm, Type, TypedIdent, TypedPureExp, UnOp,
    },
    unsupported::{mentions_acc, mentions_acc_in_pair, mentions_pair},
};

use annotations::InstDepth;

mod error;
mod lattice;
mod wildcard;

use crate::viper::typed::BuiltinCollection;
pub use error::TypeError;
use lattice::{ELEMENT, INDEX, MEMBER, MEMBERSHIP, ViperTcType, type_to_tc};
// ==========================================
// 3. Context types
// ==========================================

// Produced by the type-inference crate (a `std` map); only looked up, never iterated.
type TypeTable = std::collections::HashMap<TcKey, Type>;

/// Reject `fold` / `unfold` / `unfolding` on a bodyless (abstract) predicate.
/// An abstract predicate is a bare location — it has no body to exchange the
/// location for, and lowers to a `function` + `domain` pair rather than a
/// `vmir::Resource`, so the fold instruction is unrepresentable downstream.
/// Written once here and called from both fold/unfold and `unfolding`.
fn check_predicate_foldable(
    globals: &Globals,
    interner: &Interner,
    name: Spur,
) -> Result<(), TypeError> {
    let foldable = globals
        .resolve(name)
        .and_then(|s| s.as_predicate())
        .is_some_and(|sig| sig.has_body);
    if foldable {
        Ok(())
    } else {
        Err(TypeError::AbstractPredicateNotFoldable(
            interner.resolve(&name).to_string(),
        ))
    }
}

/// Viper's well-formedness of a written type: every named type is a declared
/// domain or ADT applied to as many type arguments as it declares, or a type
/// parameter in scope (`is_param`). Nothing else checks this — `Type::from`
/// turns any name into an opaque domain type.
fn check_type(
    ty: &viper::Type,
    globals: &Globals,
    interner: &Interner,
    is_param: &dyn Fn(Spur) -> bool,
) -> Result<(), TypeError> {
    use crate::viper::parsed::ast::Type as P;
    match ty {
        P::Bool | P::Int | P::Real | P::Ref => Ok(()),
        P::Generic(id) if is_param(id.id()) => Ok(()),
        P::Generic(id) => Err(TypeError::UnboundTypeParam(
            interner.resolve(&id.id()).to_string(),
        )),
        P::Domain(id, args) => {
            let name = id.id();
            if args.is_empty() && is_param(name) {
                return Ok(());
            }
            let expected = match globals.resolve(name).map(|s| s.signature()) {
                Some(GlobalSignature::Domain(d)) => d.type_arity,
                Some(GlobalSignature::Adt(a)) => a.type_arity,
                // The collection types. A well-formed `Seq[T]`/`Set[T]`/
                // `Multiset[T]`/`Map[K, V]` is `P::Seq`/`P::Set`/
                // `P::Multiset`/`P::Map`; they only land here with the wrong
                // number of type arguments.
                _ => match interner.resolve(&name) {
                    "Seq" | "Set" | "Multiset" => 1,
                    "Map" => 2,
                    other => return Err(TypeError::UndeclaredType(other.to_string())),
                },
            };
            if args.len() != expected {
                return Err(TypeError::WrongTypeArgCount {
                    name: interner.resolve(&name).to_string(),
                    expected,
                    found: args.len(),
                });
            }
            args.iter()
                .try_for_each(|a| check_type(a, globals, interner, is_param))
        }
        P::Seq(ty) | P::Set(ty) | P::Multiset(ty) => check_type(ty, globals, interner, is_param),
        P::Map(k, v) => {
            check_type(k, globals, interner, is_param)?;
            check_type(v, globals, interner, is_param)
        }
    }
}

/// Persistent lexical environment for a declaration (function, method, or predicate).
/// Holds only scope data: `locals` grows incrementally as params and `var` stmts are
/// processed (so uses before declarations produce UndefinedVariable), and pre-collected
/// `labels` (checked for presence only, not position/dominance). Type inference state
/// lives in the ephemeral `ConstraintCtx` / `LoweringCtx`, never here.
struct LocalEnv<'g> {
    globals: &'g Globals,
    interner: &'g Interner,
    locals: HashMap<Spur, TypedIdent>,
    names: MethodNames,
    /// The method's parameters: in scope like any local, but not assignable.
    params: HashSet<Spur>,
    /// Every local in declaration order, so a block can drop its own on exit.
    declared_order: Vec<Spur>,
    // The last block to declare each retired name. Reuse is allowed only
    // if that block ended before the current one began. A higher preorder
    // number means the retired block was nested in the current one.
    retired: HashMap<Spur, usize>,
    scope: usize,
    next_scope: usize,
}

impl<'g> LocalEnv<'g> {
    fn new(globals: &'g Globals, interner: &'g Interner) -> Self {
        Self {
            globals,
            interner,
            locals: HashMap::default(),
            names: MethodNames::default(),
            params: HashSet::default(),
            declared_order: Vec::new(),
            retired: HashMap::default(),
            scope: 0,
            next_scope: 0,
        }
    }

    /// Whether `name` is already taken where a new local or binder would be
    /// declared: a global, a local, or a label. (ADT field names are not
    /// globals here — Viper lets a local share one.)
    fn declared(&self, name: Spur) -> bool {
        self.globals.resolve(name).is_some()
            || self.locals.contains_key(&name)
            || self.retired.get(&name).is_some_and(|&id| id >= self.scope)
            || self.names.labels.contains(&name)
    }

    fn add_local(&mut self, name: Spur, ty: Type) -> Result<&TypedIdent, TypeError> {
        if self.declared(name) {
            return Err(TypeError::ShadowedName(
                self.interner.resolve(&name).to_string(),
            ));
        }
        let id = if self.retired.contains_key(&name) {
            self.names
                .reused
                .get_mut(&name)
                .and_then(|ids| ids.pop_front())
                .expect("each repeated local has a fresh name")
        } else {
            name
        };
        self.declared_order.push(name);
        Ok(self.locals.entry(name).or_insert(TypedIdent {
            name: Ident(id),
            ty,
        }))
    }

    fn local_name(&self, name: Spur) -> Ident {
        self.locals
            .get(&name)
            .map_or(Ident(name), |local| local.name)
    }

    fn check_type(&self, ty: &viper::Type) -> Result<(), TypeError> {
        check_type(ty, self.globals, self.interner, &|_| false)
    }

    /// Typecheck a pure expression and lower it to `typed`.
    /// `result_ty` enables the `result` keyword (function postconditions); pass `None`
    /// for methods, predicates, and function bodies.
    fn typecheck_pure<Ext: PureExt>(
        &self,
        exp: &mut viper::Exp,
        expected: &Type,
        result_ty: Option<Type>,
    ) -> Result<TypedPureExp<Ext>, TypeError> {
        let mut c = ConstraintCtx::new(self, result_ty);
        let root = c.constrain_pure(exp)?;
        // Impose the expected type with full structure (including any `Domain`
        // type arguments) so a nested mismatch (e.g. `Option[Int]` vs
        // `Option[Bool]`) is caught at the root.
        c.impose_type(root, expected, &HashMap::default())?;
        c.resolve_shared_destructors()?;
        c.resolve_arith()?;
        let table = c.tc.type_check().map_err(TypeError::from)?;
        LoweringCtx::new(self, &table).lower_pure::<Ext>(exp)
    }

    /// Typecheck a domain axiom body: a closed boolean expression with the
    /// owning domain's type parameters (`rigid`) in scope as rigid types.
    /// Applies Silver's `ground()` rule: a generic-instantiation variable no
    /// argument pinned defaults to the enclosing domain's parameter itself
    /// (making the axiom implicitly generic over it); one from a foreign
    /// domain's function is an error.
    fn typecheck_axiom(
        &self,
        exp: &mut viper::Exp,
        rigid: &[Spur],
    ) -> Result<TypedPureExp<typed::AxiomExt>, TypeError> {
        let mut c = ConstraintCtx::new(self, None);
        c.rigid_generics = rigid.iter().copied().collect();
        let root = c.constrain_pure(exp)?;
        c.impose_type(root, &Type::Bool, &HashMap::default())?;
        c.resolve_shared_destructors()?;
        c.resolve_arith()?;
        // Peek at the solved variants (preliminary pass on a clone; the real
        // checker stays open for the defaulting impositions below).
        let prelim =
            c.tc.clone()
                .type_check_preliminary()
                .map_err(TypeError::from)?;
        let insts = std::mem::take(&mut c.generic_insts);
        for (name, key) in insts {
            let unconstrained = prelim
                .get(&key)
                .is_none_or(|p| matches!(p.variant, ViperTcType::Top));
            if !unconstrained {
                continue;
            }
            if c.rigid_generics.contains(&name) {
                c.tc.impose(key.concretizes_explicit(ViperTcType::Generic(Ident(name))))?;
            } else {
                return Err(TypeError::UnconstrainedTypeParamInAxiom(
                    self.interner.resolve(&name).to_string(),
                ));
            }
        }
        let table = c.tc.type_check().map_err(TypeError::from)?;
        LoweringCtx::new(self, &table)
            .with_rigid(rigid)
            .lower_pure::<typed::AxiomExt>(exp)
    }

    /// Typecheck a spatial (assertion) expression and lower it to `typed`.
    fn typecheck_spatial<Ext: PureExt>(
        &self,
        exp: &mut viper::Exp,
    ) -> Result<SpatialExp<Ext>, TypeError> {
        self.typecheck_spatial_with_result(exp, None)
    }

    /// [`Self::typecheck_spatial`] where `result` is in scope if `result_ty` is
    /// given.
    fn typecheck_spatial_with_result<Ext: PureExt>(
        &self,
        exp: &mut viper::Exp,
        result_ty: Option<Type>,
    ) -> Result<SpatialExp<Ext>, TypeError> {
        let mut c = ConstraintCtx::new(self, result_ty);
        c.constrain_spatial(exp)?;
        c.resolve_shared_destructors()?;
        c.resolve_arith()?;
        let table = c.tc.type_check().map_err(TypeError::from)?;
        LoweringCtx::new(self, &table).lower_spatial::<Ext>(exp)
    }

    /// Typecheck a clause of a function postcondition. It is a pure fact, except
    /// that it may hold pairs `[A, B]`, which only an assertion can represent.
    fn typecheck_function_post(
        &self,
        exp: &mut viper::Exp,
        ret_ty: &Type,
    ) -> Result<SpatialExp<FuncEnsuresExt>, TypeError> {
        if !mentions_pair(exp) {
            let exp = self.typecheck_pure(exp, &Type::Bool, Some(ret_ty.clone()))?;
            return Ok(SpatialExp(Box::new(SpatialExpKind::Pure(exp))));
        }
        if mentions_acc(exp) {
            return Err(TypeError::Other(
                "a permission in a function postcondition".to_string(),
            ));
        }
        self.typecheck_spatial_with_result(exp, Some(ret_ty.clone()))
    }

    /// Typecheck a `acc(pred(..), perm)` location used by fold/unfold.
    fn typecheck_pred_with_perm<Ext: PureExt>(
        &self,
        acc: &mut viper::AccExp,
    ) -> Result<PredicateWithPerm<Ext>, TypeError> {
        let mut c = ConstraintCtx::new(self, None);
        c.constrain_resource(&mut acc.loc)?;
        let pk = c.constrain_pure(&mut acc.perm)?;
        c.tc.impose(pk.concretizes_explicit(ViperTcType::Real))?;
        c.resolve_shared_destructors()?;
        c.resolve_arith()?;
        let table = c.tc.type_check().map_err(TypeError::from)?;

        let lowerer = LoweringCtx::new(self, &table);
        let resource = lowerer.lower_resource::<Ext>(&acc.loc)?;
        let perm = lowerer.lower_pure::<Ext>(&acc.perm)?;
        let pred_call = match *resource.0 {
            ResourceExpKind::PredicateCall(call) => call,
            ResourceExpKind::Field(..) => {
                return Err(TypeError::Other(
                    "fold/unfold requires a predicate, not a field".to_string(),
                ));
            }
        };
        check_predicate_foldable(self.globals, self.interner, pred_call.name.0)?;
        Ok(PredicateWithPerm { pred_call, perm })
    }
}

/// Phase 1: constraint generation. Walks `viper::Exp`, stamps a fresh `TcKey` onto every
/// pure node (`exp.ty = Infer(key)`), and feeds rules into the `rusttyc` solver. Produces
/// no `typed`; that is the lowering phase's job.
struct ConstraintCtx<'a, 'g> {
    env: &'a LocalEnv<'g>,
    tc: VarlessTypeChecker<ViperTcType>,
    /// Let-binders and quantifier binders local to the expression being walked.
    let_bindings: HashMap<Spur, TcKey>,
    /// Return type for the enclosing function, enabling `result`; None otherwise.
    result_ty: Option<Type>,
    /// Type parameters in scope as **rigid** types (a domain's params while
    /// typechecking its axioms): a `Generic` mentioning one is legal without a
    /// `subst` entry and unifies only with itself. Empty everywhere else.
    rigid_generics: HashSet<Spur>,
    /// Every generic-instantiation variable minted by `instantiate_generics`,
    /// with the type-parameter name it instantiates. Lets the axiom path apply
    /// Silver's `ground()` defaulting to the ones no argument pinned.
    generic_insts: Vec<(Spur, TcKey)>,
    /// Destructors `e.f` whose name several ADTs declare, as (field, receiver
    /// key, result key): the owner is picked by
    /// `resolve_shared_destructors` once the receiver's type is known.
    shared_dtors: Vec<(Spur, TcKey, TcKey)>,
    /// Every `*` and `/`, operands before the operation (post-order), for
    /// `resolve_arith`.
    arith: Vec<Arith>,
}

/// A `*` or `/` node: its result key and its operand keys.
struct Arith {
    mult: bool,
    key: TcKey,
    operands: [TcKey; 2],
}

impl<'a, 'g> ConstraintCtx<'a, 'g> {
    fn new(env: &'a LocalEnv<'g>, result_ty: Option<Type>) -> Self {
        Self {
            env,
            tc: TypeChecker::without_vars(),
            let_bindings: HashMap::default(),
            result_ty,
            rigid_generics: HashSet::default(),
            generic_insts: Vec::new(),
            shared_dtors: Vec::new(),
            arith: Vec::new(),
        }
    }
}

/// Phase 3: lowering. Reads the solved `TypeTable` and maps each `viper::Exp` into a
/// `typed` node in one immutable pass. Stateless w.r.t. binders: every node's type is
/// fetched from its stamped `TcKey`, so let/quantifier bindings need no bookkeeping here.
struct LoweringCtx<'a, 'g> {
    env: &'a LocalEnv<'g>,
    table: &'a TypeTable,
    /// Type parameters in scope as rigid types (a domain's, while lowering its
    /// axioms): a bare binder type naming one lowers to `Generic`.
    rigid: Vec<Spur>,
}

impl<'a, 'g> LoweringCtx<'a, 'g> {
    fn new(env: &'a LocalEnv<'g>, table: &'a TypeTable) -> Self {
        Self {
            env,
            table,
            rigid: Vec::new(),
        }
    }

    fn with_rigid(mut self, rigid: &[Spur]) -> Self {
        self.rigid = rigid.to_vec();
        self
    }

    fn resolved_ty(&self, exp: &viper::Exp) -> Result<Type, TypeError> {
        match exp.ty {
            viper::InferenceType::Infer(k) => self
                .table
                .get(&k)
                .cloned()
                .ok_or_else(|| TypeError::Other("unresolved type variable".to_string())),
            _ => Err(TypeError::Other(
                "expression was not assigned a type key".to_string(),
            )),
        }
    }
}

// ==========================================
// 4. PureExt trait
// ==========================================

trait PureExt: typed::TriggerExt + Clone {
    fn lower_old(
        label: Option<Spur>,
        inner: TypedPureExp<Self>,
        known_labels: &HashSet<Spur>,
        interner: &Interner,
    ) -> Result<Self, TypeError>;
    fn lower_perm(resource: ResourceExp<Self>) -> Result<Self, TypeError>;
    /// Lift a heap-reading construct (`e.f`, `function` call, `unfolding`) into
    /// this context's extension. A pure context (`!`) rejects it.
    fn lower_heap(node: typed::HeapNode<Self>) -> Result<Self, TypeError>;
    /// Whether this context lowers a `forall` into a first-class quantifier
    /// term. Axioms, contracts, predicate bodies, and method statements do
    /// (`true`); in the remaining pure contexts (`!`) a quantifier is still
    /// erased to `true` (see the dispatch in `lower_pure_kind`) — so the body
    /// is **not** recursed into, preserving the silent-erase for quantified
    /// permissions and other unsupported forms there.
    const LOWER_FORALL: bool = false;
    /// Assemble a lowered `forall` into this context's extension. The innards
    /// are typed with this same extension: a quantifier body allows what its
    /// host allows (see [`typed::Forall`]). Only invoked when
    /// [`Self::LOWER_FORALL`] is `true`; the default is therefore unreachable.
    /// `exists` is rejected here.
    fn build_forall(
        _kind: viper::QuantifierKind,
        _bound: Vec<typed::TypedIdent>,
        _triggers: Vec<Vec<TriggerTerm<Self>>>,
        _depths: Vec<InstDepth>,
        _body: TypedPureExp<Self>,
    ) -> Result<PureExpKind<Self>, TypeError> {
        unreachable!("build_forall on a context with LOWER_FORALL = false")
    }
    /// Whether this context has a heap, so that a trigger may be a location
    /// (a field read or a predicate instance, [`TriggerTerm::Location`]).
    const HAS_HEAP: bool;
}

/// Shared `build_forall` body: assemble the [`typed::Forall`] node, rejecting
/// `exists`. Each `LOWER_FORALL` host wraps the result in its own variant.
fn assemble_forall<Ext>(
    kind: viper::QuantifierKind,
    bound: Vec<typed::TypedIdent>,
    triggers: Vec<Vec<TriggerTerm<Ext>>>,
    depths: Vec<InstDepth>,
    body: TypedPureExp<Ext>,
) -> Result<Box<typed::Forall<Ext>>, TypeError> {
    match kind {
        viper::QuantifierKind::Forall => Ok(Box::new(typed::Forall {
            bound,
            triggers,
            depths,
            body,
        })),
        viper::QuantifierKind::Exists => Err(TypeError::ExistsUnsupported),
    }
}

/// Domain axioms: Viper `function` calls allowed (the no-precondition check
/// happens after lowering, in `typecheck_program`), everything else
/// heap-flavoured rejected. Pure `forall` quantifiers allowed.
impl PureExt for typed::AxiomExt {
    fn lower_old(
        _label: Option<Spur>,
        _inner: TypedPureExp<Self>,
        _known_labels: &HashSet<Spur>,
        _interner: &Interner,
    ) -> Result<Self, TypeError> {
        Err(TypeError::IllegalOldUsage)
    }
    fn lower_perm(_resource: ResourceExp<Self>) -> Result<Self, TypeError> {
        Err(TypeError::PermissionInPureContext)
    }
    fn lower_heap(node: typed::HeapNode<Self>) -> Result<Self, TypeError> {
        match node {
            typed::HeapNode::FunctionCall(call) => Ok(typed::AxiomExt::FunctionCall(call)),
            typed::HeapNode::Field(..) => Err(TypeError::FieldAccessInAxiom),
            typed::HeapNode::Unfolding(..) => Err(TypeError::UnfoldingInAxiom),
        }
    }
    const LOWER_FORALL: bool = true;
    const HAS_HEAP: bool = false;
    fn build_forall(
        kind: viper::QuantifierKind,
        bound: Vec<typed::TypedIdent>,
        triggers: Vec<Vec<TriggerTerm<Self>>>,
        depths: Vec<InstDepth>,
        body: TypedPureExp<Self>,
    ) -> Result<PureExpKind<Self>, TypeError> {
        Ok(PureExpKind::Ext(typed::AxiomExt::Forall(assemble_forall(
            kind, bound, triggers, depths, body,
        )?)))
    }
}

impl PureExt for ! {
    const HAS_HEAP: bool = false;
    fn lower_old(
        _label: Option<Spur>,
        _inner: TypedPureExp<!>,
        _known_labels: &HashSet<Spur>,
        _interner: &Interner,
    ) -> Result<!, TypeError> {
        Err(TypeError::IllegalOldUsage)
    }
    fn lower_perm(_resource: ResourceExp<!>) -> Result<!, TypeError> {
        Err(TypeError::PermissionInPureContext)
    }
    fn lower_heap(_node: typed::HeapNode<!>) -> Result<!, TypeError> {
        Err(TypeError::HeapInPureContext)
    }
}

/// Heap context with no state extension (predicate bodies, function pre/body,
/// method pre): heap nodes allowed, `old`/`perm`/`result` rejected.
impl PureExt for typed::HeapExt {
    fn lower_old(
        _label: Option<Spur>,
        _inner: TypedPureExp<typed::HeapExt>,
        _known_labels: &HashSet<Spur>,
        _interner: &Interner,
    ) -> Result<typed::HeapExt, TypeError> {
        Err(TypeError::IllegalOldUsage)
    }
    fn lower_perm(_resource: ResourceExp<typed::HeapExt>) -> Result<typed::HeapExt, TypeError> {
        Err(TypeError::PermissionInPureContext)
    }
    fn lower_heap(node: typed::HeapNode<typed::HeapExt>) -> Result<typed::HeapExt, TypeError> {
        Ok(typed::HeapExt::Heap(node))
    }
    const LOWER_FORALL: bool = true;
    const HAS_HEAP: bool = true;
    fn build_forall(
        kind: viper::QuantifierKind,
        bound: Vec<typed::TypedIdent>,
        triggers: Vec<Vec<TriggerTerm<Self>>>,
        depths: Vec<InstDepth>,
        body: TypedPureExp<Self>,
    ) -> Result<PureExpKind<Self>, TypeError> {
        Ok(PureExpKind::Ext(typed::HeapExt::Forall(assemble_forall(
            kind, bound, triggers, depths, body,
        )?)))
    }
}

impl PureExt for FuncEnsuresExt {
    fn lower_old(
        label: Option<Spur>,
        inner: TypedPureExp<FuncEnsuresExt>,
        _known_labels: &HashSet<Spur>,
        _interner: &Interner,
    ) -> Result<FuncEnsuresExt, TypeError> {
        match label {
            Some(_) => Err(TypeError::IllegalLabeledOldUsage),
            None => Ok(FuncEnsuresExt::Old(inner)),
        }
    }
    fn lower_perm(_resource: ResourceExp<FuncEnsuresExt>) -> Result<FuncEnsuresExt, TypeError> {
        Err(TypeError::PermissionInPureContext)
    }
    fn lower_heap(node: typed::HeapNode<FuncEnsuresExt>) -> Result<FuncEnsuresExt, TypeError> {
        Ok(FuncEnsuresExt::Heap(node))
    }
    const LOWER_FORALL: bool = true;
    const HAS_HEAP: bool = true;
    fn build_forall(
        kind: viper::QuantifierKind,
        bound: Vec<typed::TypedIdent>,
        triggers: Vec<Vec<TriggerTerm<Self>>>,
        depths: Vec<InstDepth>,
        body: TypedPureExp<Self>,
    ) -> Result<PureExpKind<Self>, TypeError> {
        Ok(PureExpKind::Ext(FuncEnsuresExt::Forall(assemble_forall(
            kind, bound, triggers, depths, body,
        )?)))
    }
}

impl PureExt for MethodEnsuresExt {
    fn lower_old(
        label: Option<Spur>,
        inner: TypedPureExp<MethodEnsuresExt>,
        _known_labels: &HashSet<Spur>,
        _interner: &Interner,
    ) -> Result<MethodEnsuresExt, TypeError> {
        match label {
            Some(_) => Err(TypeError::IllegalLabeledOldUsage),
            None => Ok(MethodEnsuresExt::Old(inner)),
        }
    }
    fn lower_perm(_resource: ResourceExp<MethodEnsuresExt>) -> Result<MethodEnsuresExt, TypeError> {
        Err(TypeError::PermissionInPureContext)
    }
    fn lower_heap(node: typed::HeapNode<MethodEnsuresExt>) -> Result<MethodEnsuresExt, TypeError> {
        Ok(MethodEnsuresExt::Heap(node))
    }
    const LOWER_FORALL: bool = true;
    const HAS_HEAP: bool = true;
    fn build_forall(
        kind: viper::QuantifierKind,
        bound: Vec<typed::TypedIdent>,
        triggers: Vec<Vec<TriggerTerm<Self>>>,
        depths: Vec<InstDepth>,
        body: TypedPureExp<Self>,
    ) -> Result<PureExpKind<Self>, TypeError> {
        Ok(PureExpKind::Ext(MethodEnsuresExt::Forall(assemble_forall(
            kind, bound, triggers, depths, body,
        )?)))
    }
}

impl PureExt for MethodBodyExt {
    fn lower_old(
        label: Option<Spur>,
        inner: TypedPureExp<MethodBodyExt>,
        known_labels: &HashSet<Spur>,
        interner: &Interner,
    ) -> Result<MethodBodyExt, TypeError> {
        if let Some(lbl) = label {
            if !known_labels.contains(&lbl) {
                return Err(TypeError::UndefinedLabel(
                    interner.resolve(&lbl).to_string(),
                ));
            }
        }
        Ok(MethodBodyExt::Old(label, inner))
    }
    fn lower_perm(resource: ResourceExp<MethodBodyExt>) -> Result<MethodBodyExt, TypeError> {
        Ok(MethodBodyExt::Perm(resource))
    }
    fn lower_heap(node: typed::HeapNode<MethodBodyExt>) -> Result<MethodBodyExt, TypeError> {
        Ok(MethodBodyExt::Heap(node))
    }
    const LOWER_FORALL: bool = true;
    const HAS_HEAP: bool = true;
    fn build_forall(
        kind: viper::QuantifierKind,
        bound: Vec<typed::TypedIdent>,
        triggers: Vec<Vec<TriggerTerm<Self>>>,
        depths: Vec<InstDepth>,
        body: TypedPureExp<Self>,
    ) -> Result<PureExpKind<Self>, TypeError> {
        Ok(PureExpKind::Ext(MethodBodyExt::Forall(assemble_forall(
            kind, bound, triggers, depths, body,
        )?)))
    }
}

// ==========================================
// 5. Type translation helpers
// ==========================================

/// Collect the distinct `Generic` type-parameter names occurring in `ty`
/// (recursing into `Domain` type arguments), preserving first-seen order.
fn collect_generics(ty: &Type, acc: &mut Vec<Spur>) {
    match ty {
        Type::Generic(id) => {
            if !acc.contains(&id.0) {
                acc.push(id.0);
            }
        }
        Type::Domain(_, args) => {
            for a in args {
                collect_generics(a, acc);
            }
        }
        Type::Collection(
            BuiltinCollection::Seq(ty)
            | BuiltinCollection::Set(ty)
            | BuiltinCollection::MultiSet(ty),
        ) => collect_generics(ty, acc),
        Type::Collection(BuiltinCollection::Map(k, v)) => {
            collect_generics(k, acc);
            collect_generics(v, acc);
        }
        _ => {}
    }
}

fn write_perm<Ext: PureExt>() -> TypedPureExp<Ext> {
    TypedPureExp {
        ty: Type::Real,
        exp: Box::new(PureExpKind::Const(Literal::Real(num::BigRational::new(
            num::BigInt::from(1),
            num::BigInt::from(1),
        )))),
    }
}

// ==========================================
// 6. Contract helpers
// ==========================================

fn combine_spatial<Ext: PureExt>(
    exps: &mut [viper::Exp],
    ctx: &LocalEnv,
) -> Result<Option<SpatialExp<Ext>>, TypeError> {
    // Balanced, not a left fold: a contract can have thousands of clauses, and
    // every pass recursing over a clause-per-level spine overflowed the stack.
    // Conjunction is associative and the clause order is kept.
    let clauses = exps
        .iter_mut()
        .map(|e| ctx.typecheck_spatial(e))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(clauses
        .into_iter()
        .tree_reduce(|l, r| SpatialExp(Box::new(SpatialExpKind::Conj(l, r)))))
}

// ==========================================
// 7. Phase 1 — constraint generation
// ==========================================

impl<'a, 'g> ConstraintCtx<'a, 'g> {
    /// Open a quantifier's binder scope: impose each binder's declared type like
    /// a let-binder, constrain the trigger terms inside that scope, run `body`,
    /// then restore the previous bindings. Shared by the pure `forall` and the
    /// quantified permission in `constrain_spatial`.
    ///
    /// A binder may not shadow anything in scope, an enclosing binder or one of
    /// its siblings included.
    fn with_binders<R>(
        &mut self,
        bound_vars: &[IdnDeclTyped],
        triggers: &mut [viper::Trigger],
        body: impl FnOnce(&mut Self) -> Result<R, TypeError>,
    ) -> Result<R, TypeError> {
        let mut prev_bindings = Vec::with_capacity(bound_vars.len());
        for bv in bound_vars.iter() {
            let spur = bv.idn.0.id();
            // (Siblings already bound are in `let_bindings`.)
            if self.env.declared(spur) || self.let_bindings.contains_key(&spur) {
                return Err(TypeError::ShadowedName(
                    self.env.interner.resolve(&spur).to_string(),
                ));
            }
            self.check_binder_type(&bv.ty)?;
            let rigid: Vec<Spur> = self.rigid_generics.iter().copied().collect();
            let ty = type_with_generics(&bv.ty, &rigid);
            let bk = self.tc.new_term_key();
            self.impose_type(bk, &ty, &HashMap::default())?;
            let prev = self.let_bindings.insert(bv.idn.0.id(), bk);
            prev_bindings.push((bv.idn.0.id(), prev));
        }
        // Constrain every trigger term inside the binder scope, so each
        // gets a resolved type for later lowering (a dropped trigger
        // would panic `resolved_ty`). A predicate instance is no value: only
        // its arguments are typed, as in `acc(P(..))` (`lower_trigger_term`).
        for trig in triggers.iter_mut() {
            for e in trig.exp.iter_mut() {
                match e.kind.as_mut() {
                    viper::ExpKind::Call(call)
                        if matches!(call.kind, Some(viper::ExpCallKind::Predicate)) =>
                    {
                        self.constrain_predicate_resource(call)?
                    }
                    _ => {
                        self.constrain_pure(e)?;
                    }
                }
            }
        }
        let result = body(self);
        for (spur, prev) in prev_bindings {
            match prev {
                Some(p) => {
                    self.let_bindings.insert(spur, p);
                }
                None => {
                    self.let_bindings.remove(&spur);
                }
            }
        }
        result
    }

    /// Walk a pure expression, stamp its node with a fresh key, impose its rules, and
    /// return that key so callers can relate it to their own.
    fn constrain_pure(&mut self, exp: &mut viper::Exp) -> Result<TcKey, TypeError> {
        use viper::ExpKind;

        let key = self.tc.new_term_key();
        exp.ty = viper::InferenceType::Infer(key);
        // The collection a literal builds, read before `exp.kind` is borrowed
        // mutably below.
        let literal_key: fn(&mut Self, TcKey) -> Result<TcKey, TypeError> = match exp.kind.as_ref()
        {
            ExpKind::SeqLit(..) => Self::seq_key,
            ExpKind::MultisetLit(..) => Self::multiset_key,
            _ => Self::set_key,
        };

        match exp.kind.as_mut() {
            ExpKind::Const(c) => {
                self.tc
                    .impose(key.concretizes_explicit(type_to_tc(&const_type(c))))?;
            }

            ExpKind::Ident(ident) => {
                let spur = ident.id();
                if let Some(&binder_key) = self.let_bindings.get(&spur) {
                    self.tc.impose(key.equate_with(binder_key))?;
                } else {
                    let local = self.env.locals.get(&spur).ok_or_else(|| {
                        TypeError::UndefinedVariable(self.env.interner.resolve(&spur).to_string())
                    })?;
                    self.impose_type(key, &local.ty, &HashMap::default())?;
                }
            }

            ExpKind::Result => {
                let ty = self
                    .result_ty
                    .clone()
                    .ok_or(TypeError::IllegalResultUsage)?;
                self.impose_type(key, &ty, &HashMap::default())?;
            }

            ExpKind::Old(_label, inner) => {
                let inner_key = self.constrain_pure(inner)?;
                self.tc.impose(key.equate_with(inner_key))?;
            }

            ExpKind::Ascribe(inner, ascribed_ty) => {
                self.check_binder_type(ascribed_ty)?;
                // As for a binder: a type parameter in scope (a domain axiom's
                // `T`) is that parameter, not a type of the same name.
                let rigid: Vec<Spur> = self.rigid_generics.iter().copied().collect();
                let target = type_with_generics(ascribed_ty, &rigid);
                let inner_key = self.constrain_pure(inner)?;
                self.impose_type(inner_key, &target, &HashMap::default())?;
                self.impose_type(key, &target, &HashMap::default())?;
            }

            ExpKind::UnOp(op, inner) => self.constrain_unop(op, inner, key)?,

            ExpKind::BinOp(op, left, right) => self.constrain_binop(op, left, right, key)?,

            ExpKind::Ternary(cond, then, else_) => {
                let cond_key = self.constrain_pure(cond)?;
                self.tc
                    .impose(cond_key.concretizes_explicit(ViperTcType::Bool))?;
                let then_key = self.constrain_pure(then)?;
                let else_key = self.constrain_pure(else_)?;
                self.tc.impose(key.is_sym_meet_of(then_key, else_key))?;
            }

            ExpKind::LetIn(binder, value, body) => {
                let value_key = self.constrain_pure(value)?;
                let binder_spur = binder.0.id();
                // Error if binder would shadow a currently in-scope name.
                // Sibling scopes are fine: after the body, binder_spur is removed/restored.
                if self.env.declared(binder_spur) || self.let_bindings.contains_key(&binder_spur) {
                    return Err(TypeError::ShadowedName(
                        self.env.interner.resolve(&binder_spur).to_string(),
                    ));
                }
                self.let_bindings.insert(binder_spur, value_key);
                let body_key = self.constrain_pure(body)?;
                self.let_bindings.remove(&binder_spur);
                self.tc.impose(key.equate_with(body_key))?;
            }

            ExpKind::Call(call) => self.constrain_call(call, key)?,

            ExpKind::Field(base, field_name) => self.constrain_field(base, field_name, key)?,

            ExpKind::HeapUpdate(viper::HeapUpdateOp::Unfold, acc_exp, body) => {
                self.constrain_resource(&mut acc_exp.loc)?;
                self.constrain_pure(&mut acc_exp.perm)?;
                let body_key = self.constrain_pure(body)?;
                self.tc.impose(key.equate_with(body_key))?;
            }

            ExpKind::AdtDestructor(base, field) => {
                // `e.f`: `e` must be the ADT owning destructor `f`; the result is
                // the field's type. A name several ADTs declare (legal Viper)
                // waits for the receiver's type to pick its owner.
                let fid = field.id();
                let base_key = self.constrain_pure(base)?;
                let globals = self.env.globals;
                let owners = globals.dtor_by_name.get(&fid).ok_or_else(|| {
                    TypeError::Other(format!(
                        "unknown ADT destructor: {}",
                        self.env.interner.resolve(&fid)
                    ))
                })?;
                match owners.as_slice() {
                    [only] => self.impose_destructor(only, base_key, key)?,
                    _ => self.shared_dtors.push((fid, base_key, key)),
                }
            }

            ExpKind::AdtDiscriminator(base, variant) => {
                // `e.is<Ctor>`: `e` must be the ADT owning `Ctor`; result is Bool.
                let vid = variant.id();
                let adt = {
                    let sym = self.env.globals.resolve(vid).ok_or_else(|| {
                        TypeError::Other(format!(
                            "unknown ADT constructor in discriminator: {}",
                            self.env.interner.resolve(&vid)
                        ))
                    })?;
                    sym.as_adt_constructor()
                        .ok_or_else(|| {
                            TypeError::Other(format!(
                                "{} is not an ADT constructor",
                                self.env.interner.resolve(&vid)
                            ))
                        })?
                        .adt
                };
                let arity = self
                    .env
                    .globals
                    .resolve(adt)
                    .and_then(|s| s.as_adt())
                    .map_or(0, |s| s.type_arity);
                let base_key = self.constrain_pure(base)?;
                self.tc.impose(
                    base_key.concretizes_explicit(ViperTcType::Domain(Ident(adt), arity)),
                )?;
                self.tc
                    .impose(key.concretizes_explicit(ViperTcType::Bool))?;
            }

            ExpKind::Quantifier(_, bound_vars, triggers, body) => {
                let body_key =
                    self.with_binders(bound_vars, triggers, |this| this.constrain_pure(body))?;
                self.tc
                    .impose(body_key.concretizes_explicit(ViperTcType::Bool))?;
                self.tc
                    .impose(key.concretizes_explicit(ViperTcType::Bool))?;
            }

            ExpKind::SeqLit(ty, elems)
            | ExpKind::SetLit(ty, elems)
            | ExpKind::MultisetLit(ty, elems) => {
                let elem = literal_key(self, key)?;
                if let Some(t) = ty {
                    self.check_binder_type(t)?;
                    let rigid: Vec<Spur> = self.rigid_generics.iter().copied().collect();
                    let written = type_with_generics(t, &rigid);
                    self.impose_type(elem, &written, &HashMap::default())?;
                }
                for e in elems {
                    let k = self.constrain_pure(e)?;
                    self.tc.impose(k.equate_with(elem))?;
                }
            }
            ExpKind::Index(base, op) => {
                let base_key = self.constrain_pure(base)?;
                let int = |this: &mut Self, e: &mut viper::Exp| -> Result<(), TypeError> {
                    let k = this.constrain_pure(e)?;
                    this.tc.impose(k.concretizes_explicit(ViperTcType::Int))?;
                    Ok(())
                };
                match op {
                    // `c[i]`, a sequence index or a map lookup: `i` is the
                    // index (an `Int`, or a key), the result an element (or a
                    // value). Which one is not known yet, so the base is only
                    // `Indexable` (see `lattice::MEMBER`).
                    viper::IndexOp::Index(i) => {
                        let (index, elem) = self.indexable_key(base_key)?;
                        let i_key = self.constrain_pure(i)?;
                        self.tc.impose(i_key.equate_with(index))?;
                        self.tc.impose(key.equate_with(elem))?;
                    }
                    // `c[i := v]`, a sequence or map update: the result is `c`'s type.
                    viper::IndexOp::Assign(i, v) => {
                        let (index, elem) = self.indexable_key(base_key)?;
                        let i_key = self.constrain_pure(i)?;
                        self.tc.impose(i_key.equate_with(index))?;
                        let v_key = self.constrain_pure(v)?;
                        self.tc.impose(v_key.equate_with(elem))?;
                        self.tc.impose(key.equate_with(base_key))?;
                    }
                    // Take, drop and slice are sequence-only and keep its type.
                    viper::IndexOp::UpperBound(n) | viper::IndexOp::LowerBound(n) => {
                        self.seq_key(base_key)?;
                        int(self, n)?;
                        self.tc.impose(key.equate_with(base_key))?;
                    }
                    viper::IndexOp::Range(a, b) => {
                        self.seq_key(base_key)?;
                        int(self, a)?;
                        int(self, b)?;
                        self.tc.impose(key.equate_with(base_key))?;
                    }
                }
            }
            ExpKind::MapLit(ty, entries) => {
                let (k, v) = self.map_key(key)?;
                if let Some(t) = ty {
                    self.check_binder_type(t)?;
                    let rigid: Vec<Spur> = self.rigid_generics.iter().copied().collect();
                    let written = type_with_generics(t, &rigid);
                    self.impose_type(key, &written, &HashMap::default())?;
                }
                for entry in entries {
                    let kk = self.constrain_pure(&mut entry.key)?;
                    self.tc.impose(kk.equate_with(k))?;
                    let vk = self.constrain_pure(&mut entry.value)?;
                    self.tc.impose(vk.equate_with(v))?;
                }
            }
            // `domain(m)` is a set of keys, `range(m)` a set of values.
            ExpKind::MapDomain(m) => {
                let m_key = self.constrain_pure(m)?;
                let (k, _) = self.map_key(m_key)?;
                let elem = self.set_key(key)?;
                self.tc.impose(elem.equate_with(k))?;
            }
            ExpKind::MapRange(m) => {
                let m_key = self.constrain_pure(m)?;
                let (_, v) = self.map_key(m_key)?;
                let elem = self.set_key(key)?;
                self.tc.impose(elem.equate_with(v))?;
            }
            ExpKind::Acc(_)
            | ExpKind::ForPerm(_, _, _)
            | ExpKind::MagicWand(_, _)
            | ExpKind::HeapUpdate(_, _, _)
            | ExpKind::Unsupported(_) => {
                return Err(TypeError::Other(format!(
                    "unsupported pure expression: {}",
                    describe_exp(&exp.kind)
                )));
            }
        }
        Ok(key)
    }

    /// `e.f` with `f` the destructor `info`: the receiver (`base_key`) is
    /// `info`'s ADT and the result (`key`) has the field's type, a generic
    /// field instantiated from the receiver's type arguments.
    fn impose_destructor(
        &mut self,
        info: &DtorInfo,
        base_key: TcKey,
        key: TcKey,
    ) -> Result<(), TypeError> {
        let (arity, adt_params) = match self.env.globals.resolve(info.adt).and_then(|s| s.as_adt())
        {
            Some(s) => (s.type_arity, s.params.clone()),
            None => (0, Vec::new()),
        };
        self.tc
            .impose(base_key.concretizes_explicit(ViperTcType::Domain(Ident(info.adt), arity)))?;
        // Map each of the ADT's type parameters to the scrutinee's
        // corresponding type argument (its `i`-th child), so a generic
        // field type `T` resolves to the concrete instantiation.
        let mut subst = HashMap::default();
        for (i, pname) in adt_params.iter().enumerate() {
            let child = self.tc.get_child_key(base_key, i)?;
            subst.insert(*pname, child);
        }
        self.impose_type(key, &info.ty, &subst)
    }

    /// Tie each `*` and `/` result to its operands by Viper's signatures,
    /// which allow promoting an `Int` operand to `Perm` but never demoting a
    /// `Perm` (`*`: `Int×Int→Int`, `Perm×Perm`, `Int×Perm`, `Perm×Int→Perm`;
    /// `/`: also `Int×Int→Perm`). With `Int ⊑ Perm` that is "the result is at
    /// least the join of the operands", which a meet constraint cannot say, so
    /// it is solved here, over preliminary solves, as two forced rules:
    ///
    /// - *promote*: a `Perm` operand makes the result `Perm`;
    /// - *no demotion*: an `Int` result makes both operands `Int` (a `Perm`
    ///   operand then fails as the `Int`/`Perm` mismatch Silver reports),
    ///
    /// and, once neither applies, one default: a `*` result still open with an
    /// `Int` operand and no `Perm` one is `Int` (Viper has no `Int×Int→Perm`
    /// `*`). Any other open result keeps the `Numeric` default, `Perm`, so an
    /// unconstrained `1/2` stays a fraction. Translation casts each `Int`
    /// operand of a `Perm` result (`real_cast_if`). Every rule refines a key,
    /// so the loop ends; a declaration without `*` or `/` pays nothing.
    fn resolve_arith(&mut self) -> Result<(), TypeError> {
        use ViperTcType::{Int, Real};
        if self.arith.is_empty() {
            return Ok(());
        }
        loop {
            let prelim = self.tc.clone().type_check_preliminary()?;
            let is = |k: TcKey, t: ViperTcType| prelim.get(&k).is_some_and(|p| p.variant == t);
            let mut changed = false;
            for a in &self.arith {
                if !is(a.key, Real) && a.operands.iter().any(|&o| is(o, Real)) {
                    self.tc.impose(a.key.concretizes_explicit(Real))?;
                    changed = true;
                }
                if is(a.key, Int) {
                    for &o in a.operands.iter().filter(|&&o| !is(o, Int)) {
                        self.tc.impose(o.concretizes_explicit(Int))?;
                        changed = true;
                    }
                }
            }
            if changed {
                continue;
            }
            for a in self.arith.iter().filter(|a| a.mult) {
                if is(a.key, ViperTcType::Numeric)
                    && a.operands.iter().any(|&o| is(o, Int))
                    && !a.operands.iter().any(|&o| is(o, Real))
                {
                    self.tc.impose(a.key.concretizes_explicit(Int))?;
                    changed = true;
                }
            }
            if !changed {
                return Ok(());
            }
        }
    }

    /// Pick the owner of each destructor in `shared_dtors` by its receiver's
    /// type, once the whole expression is constrained. One preliminary solve
    /// settles every destructor whose receiver it determines, however many;
    /// another round is needed only when a receiver is itself such a
    /// destructor (`x.f.f`). A receiver of an ADT that does not declare the
    /// field gets the first owner, so its receiver constraint reports the
    /// mismatch; a receiver no round determines is ambiguous.
    fn resolve_shared_destructors(&mut self) -> Result<(), TypeError> {
        let globals = self.env.globals;
        while !self.shared_dtors.is_empty() {
            let prelim = self.tc.clone().type_check_preliminary()?;
            let pending = std::mem::take(&mut self.shared_dtors);
            let mut resolved = false;
            for (field, base_key, key) in pending {
                let Some(ViperTcType::Domain(Ident(adt), _)) =
                    prelim.get(&base_key).map(|p| &p.variant)
                else {
                    self.shared_dtors.push((field, base_key, key));
                    continue;
                };
                let owners = &globals.dtor_by_name[&field];
                let info = owners.iter().find(|d| d.adt == *adt).unwrap_or(&owners[0]);
                self.impose_destructor(info, base_key, key)?;
                resolved = true;
            }
            if !resolved {
                let (field, _, _) = self.shared_dtors[0];
                return Err(TypeError::AmbiguousAdtField(
                    self.env.interner.resolve(&field).to_string(),
                ));
            }
        }
        Ok(())
    }

    /// [`check_type`] for a type written inside an expression; in an axiom
    /// the owning domain's parameters are in scope.
    /// Make `key` a `Seq`, its children `[E, Bool, Int, E]` (see
    /// `lattice::MEMBER`), and return its element key `E`. Every key made a
    /// `Seq` goes through here, so whatever is later equated with it shares
    /// that layout.
    fn seq_key(&mut self, key: TcKey) -> Result<TcKey, TypeError> {
        self.tc.impose(key.concretizes_explicit(ViperTcType::Seq))?;
        let elem = self.tc.get_child_key(key, MEMBER)?;
        self.membership(key, ViperTcType::Bool)?;
        let index = self.tc.get_child_key(key, INDEX)?;
        self.tc
            .impose(index.concretizes_explicit(ViperTcType::Int))?;
        let element = self.tc.get_child_key(key, ELEMENT)?;
        self.tc.impose(element.equate_with(elem))?;
        Ok(elem)
    }

    /// Make `key` a `Set`, its children `[E, Bool]`, and return its element
    /// key.
    fn set_key(&mut self, key: TcKey) -> Result<TcKey, TypeError> {
        self.tc.impose(key.concretizes_explicit(ViperTcType::Set))?;
        self.membership(key, ViperTcType::Bool)?;
        Ok(self.tc.get_child_key(key, MEMBER)?)
    }

    /// Make `key` a `Multiset`, its children `[E, Int]` (`x in m` counts),
    /// and return its element key.
    fn multiset_key(&mut self, key: TcKey) -> Result<TcKey, TypeError> {
        self.tc
            .impose(key.concretizes_explicit(ViperTcType::Multiset))?;
        self.membership(key, ViperTcType::Int)?;
        Ok(self.tc.get_child_key(key, MEMBER)?)
    }

    /// Make `key` a `Set` or a `Multiset`, not yet known which, and return its
    /// element key: what the set operators ask of their operands.
    fn any_set_key(&mut self, key: TcKey) -> Result<TcKey, TypeError> {
        self.tc
            .impose(key.concretizes_explicit(ViperTcType::AnySet))?;
        Ok(self.tc.get_child_key(key, MEMBER)?)
    }

    /// Fix what `x in c` yields for the collection `key`: its
    /// `lattice::MEMBERSHIP` child.
    fn membership(&mut self, key: TcKey, ty: ViperTcType) -> Result<(), TypeError> {
        let child = self.tc.get_child_key(key, MEMBERSHIP)?;
        self.tc.impose(child.concretizes_explicit(ty))?;
        Ok(())
    }

    /// Make `key` a `Map`, its children `[K, Bool, K, V]` (see
    /// `lattice::MEMBER`), and return its key and value keys `K`, `V`.
    fn map_key(&mut self, key: TcKey) -> Result<(TcKey, TcKey), TypeError> {
        self.tc.impose(key.concretizes_explicit(ViperTcType::Map))?;
        let k = self.tc.get_child_key(key, MEMBER)?;
        self.membership(key, ViperTcType::Bool)?;
        let index = self.tc.get_child_key(key, INDEX)?;
        self.tc.impose(index.equate_with(k))?;
        let v = self.tc.get_child_key(key, ELEMENT)?;
        Ok((k, v))
    }

    /// Make `key` a `Seq` or a `Map`, not yet known which, and return what
    /// indexing it takes and yields: an `Int` and an element, or a key and a
    /// value.
    fn indexable_key(&mut self, key: TcKey) -> Result<(TcKey, TcKey), TypeError> {
        self.tc
            .impose(key.concretizes_explicit(ViperTcType::Indexable))?;
        let index = self.tc.get_child_key(key, INDEX)?;
        let elem = self.tc.get_child_key(key, ELEMENT)?;
        Ok((index, elem))
    }

    fn check_binder_type(&self, ty: &viper::Type) -> Result<(), TypeError> {
        check_type(ty, self.env.globals, self.env.interner, &|p| {
            self.rigid_generics.contains(&p)
        })
    }

    fn constrain_unop(
        &mut self,
        op: &viper::UnOp,
        inner: &mut viper::Exp,
        key: TcKey,
    ) -> Result<(), TypeError> {
        match op {
            viper::UnOp::Not => {
                let inner_key = self.constrain_pure(inner)?;
                self.tc
                    .impose(inner_key.concretizes_explicit(ViperTcType::Bool))?;
                self.tc
                    .impose(key.concretizes_explicit(ViperTcType::Bool))?;
            }
            viper::UnOp::Neg => {
                let inner_key = self.constrain_pure(inner)?;
                self.tc
                    .impose(inner_key.concretizes_explicit(ViperTcType::Numeric))?;
                self.tc.impose(key.equate_with(inner_key))?;
            }
            viper::UnOp::Perm => {
                self.constrain_resource(inner)?;
                self.tc
                    .impose(key.concretizes_explicit(ViperTcType::Real))?;
            }
            // `|c|`: a sequence's length, a set's, a map's or a multiset's
            // cardinality.
            viper::UnOp::Cardinality => {
                let inner_key = self.constrain_pure(inner)?;
                self.tc
                    .impose(inner_key.concretizes_explicit(ViperTcType::Collection))?;
                self.tc.impose(key.concretizes_explicit(ViperTcType::Int))?;
            }
        }
        Ok(())
    }

    fn constrain_binop(
        &mut self,
        op: &viper::BinOp,
        left: &mut viper::Exp,
        right: &mut viper::Exp,
        key: TcKey,
    ) -> Result<(), TypeError> {
        use viper::BinOp as SBinOp;

        // `constrain_spatial` handles a pair in assertion position.
        if matches!(op, SBinOp::InhaleExhale) {
            return Err(TypeError::Unsupported(
                "inhale-exhale expression `[A, B]` outside an assertion",
            ));
        }

        let lk = self.constrain_pure(left)?;
        let rk = self.constrain_pure(right)?;

        match op {
            SBinOp::And | SBinOp::Or | SBinOp::Implies | SBinOp::Iff => {
                self.tc.impose(lk.concretizes_explicit(ViperTcType::Bool))?;
                self.tc.impose(rk.concretizes_explicit(ViperTcType::Bool))?;
                self.tc
                    .impose(key.concretizes_explicit(ViperTcType::Bool))?;
            }
            SBinOp::Eq | SBinOp::Neq => {
                self.tc.impose(lk.equate_with(rk))?;
                self.tc
                    .impose(key.concretizes_explicit(ViperTcType::Bool))?;
            }
            SBinOp::Lt | SBinOp::Le | SBinOp::Gt | SBinOp::Ge => {
                self.tc
                    .impose(lk.concretizes_explicit(ViperTcType::Numeric))?;
                self.tc
                    .impose(rk.concretizes_explicit(ViperTcType::Numeric))?;
                self.tc.impose(lk.equate_with(rk))?;
                self.tc
                    .impose(key.concretizes_explicit(ViperTcType::Bool))?;
            }
            SBinOp::Plus | SBinOp::Minus => {
                self.tc
                    .impose(lk.concretizes_explicit(ViperTcType::Numeric))?;
                self.tc
                    .impose(rk.concretizes_explicit(ViperTcType::Numeric))?;
                self.tc.impose(key.is_sym_meet_of(lk, rk))?;
            }
            // `\` is integer division: strictly `Int`, unlike `/` below.
            SBinOp::Mod | SBinOp::IntDiv => {
                self.tc.impose(lk.concretizes_explicit(ViperTcType::Int))?;
                self.tc.impose(rk.concretizes_explicit(ViperTcType::Int))?;
                self.tc.impose(key.concretizes_explicit(ViperTcType::Int))?;
            }
            // `*` and `/` may promote an `Int` operand to `Perm` (Silver's
            // `IntPermMul`, `PermDiv`, `FractionalPerm`), which no meet
            // constraint expresses: the result is left independent of the
            // operands here and tied to them by `resolve_arith`.
            SBinOp::Mult | SBinOp::Div => {
                self.tc
                    .impose(lk.concretizes_explicit(ViperTcType::Numeric))?;
                self.tc
                    .impose(rk.concretizes_explicit(ViperTcType::Numeric))?;
                self.tc
                    .impose(key.concretizes_explicit(ViperTcType::Numeric))?;
                self.arith.push(Arith {
                    mult: matches!(op, SBinOp::Mult),
                    key,
                    operands: [lk, rk],
                });
            }
            // `a ++ b`: both sides and the result are one sequence type.
            SBinOp::Concat => {
                self.seq_key(lk)?;
                self.tc.impose(rk.equate_with(lk))?;
                self.tc.impose(key.equate_with(lk))?;
            }
            // `x in c`: `x` has the element type of the sequence, set or
            // multiset `c`, or the key type of the map `c`. The result is a
            // `Bool`, or for a multiset the `Int` count: `c`'s `MEMBERSHIP`.
            SBinOp::In => {
                self.tc
                    .impose(rk.concretizes_explicit(ViperTcType::Collection))?;
                let elem = self.tc.get_child_key(rk, MEMBER)?;
                self.tc.impose(lk.equate_with(elem))?;
                let membership = self.tc.get_child_key(rk, MEMBERSHIP)?;
                self.tc.impose(key.equate_with(membership))?;
            }
            // `a union b`, `a intersection b`, `a setminus b`: both sides and
            // the result are one set or multiset type.
            SBinOp::Union | SBinOp::Intersection | SBinOp::SetMinus => {
                self.any_set_key(lk)?;
                self.tc.impose(rk.equate_with(lk))?;
                self.tc.impose(key.equate_with(lk))?;
            }
            // `a subset b`: two sets, or two multisets, of one type.
            SBinOp::Subset => {
                self.any_set_key(lk)?;
                self.tc.impose(rk.equate_with(lk))?;
                self.tc
                    .impose(key.concretizes_explicit(ViperTcType::Bool))?;
            }
            // `[a..b)`: a `Seq[Int]`.
            SBinOp::Range => {
                self.tc.impose(lk.concretizes_explicit(ViperTcType::Int))?;
                self.tc.impose(rk.concretizes_explicit(ViperTcType::Int))?;
                let elem = self.seq_key(key)?;
                self.tc
                    .impose(elem.concretizes_explicit(ViperTcType::Int))?;
            }
            _ => {
                return Err(TypeError::Other(format!(
                    "unsupported binary operator: {op:?}"
                )));
            }
        }
        Ok(())
    }

    /// Impose that `key` has type `ty`, recursing into a `Domain`'s type
    /// arguments as `rusttyc` children. `subst` instantiates the free type
    /// parameters (`Generic`) of a generic signature: each is bound to a fresh
    /// type-variable key, so e.g. `Some(value: T): Option[T]` unifies `T` with
    /// the argument and propagates it to the result. A non-generic context
    /// passes an empty `subst`.
    fn impose_type(
        &mut self,
        key: TcKey,
        ty: &Type,
        subst: &HashMap<Spur, TcKey>,
    ) -> Result<(), TypeError> {
        match ty {
            Type::Bool => self
                .tc
                .impose(key.concretizes_explicit(ViperTcType::Bool))?,
            Type::Int => self.tc.impose(key.concretizes_explicit(ViperTcType::Int))?,
            Type::Real => self
                .tc
                .impose(key.concretizes_explicit(ViperTcType::Real))?,
            Type::Ref => self.tc.impose(key.concretizes_explicit(ViperTcType::Ref))?,
            Type::Generic(id) => {
                if let Some(&var) = subst.get(&id.0) {
                    if var != key {
                        self.tc.impose(key.equate_with(var))?;
                    }
                } else if self.rigid_generics.contains(&id.0) {
                    self.tc
                        .impose(key.concretizes_explicit(ViperTcType::Generic(*id)))?;
                } else {
                    return Err(TypeError::UnboundTypeParam(
                        self.env.interner.resolve(&id.0).to_string(),
                    ));
                }
            }
            Type::Domain(id, args) => {
                self.tc
                    .impose(key.concretizes_explicit(ViperTcType::Domain(*id, args.len())))?;
                for (i, arg) in args.iter().enumerate() {
                    let child = self.tc.get_child_key(key, i)?;
                    self.impose_type(child, arg, subst)?;
                }
            }
            // `Seq[T]`: the key is a `Seq`, its element child `T`.
            Type::Collection(BuiltinCollection::Seq(elem)) => {
                let child = self.seq_key(key)?;
                self.impose_type(child, elem, subst)?;
            }
            // `Set[T]`: likewise.
            Type::Collection(BuiltinCollection::Set(elem)) => {
                let child = self.set_key(key)?;
                self.impose_type(child, elem, subst)?;
            }
            // `Map[K, V]`: its key and value children.
            Type::Collection(BuiltinCollection::Map(k, v)) => {
                let (k_key, v_key) = self.map_key(key)?;
                self.impose_type(k_key, k, subst)?;
                self.impose_type(v_key, v, subst)?;
            }
            // `Multiset[T]`: likewise.
            Type::Collection(BuiltinCollection::MultiSet(elem)) => {
                let child = self.multiset_key(key)?;
                self.impose_type(child, elem, subst)?;
            }
        }
        Ok(())
    }

    /// Instantiate the free type parameters of a callee signature: a fresh
    /// type-variable key per distinct `Generic` name occurring in `tys`.
    fn instantiate_generics(&mut self, tys: &[Type]) -> HashMap<Spur, TcKey> {
        let mut names = Vec::new();
        for ty in tys {
            collect_generics(ty, &mut names);
        }
        names
            .into_iter()
            .map(|n| {
                let key = self.tc.new_term_key();
                self.generic_insts.push((n, key));
                (n, key)
            })
            .collect()
    }

    fn constrain_call(
        &mut self,
        call: &mut viper::Call<viper::ExpCallKind>,
        key: TcKey,
    ) -> Result<(), TypeError> {
        use viper::ExpCallKind;
        let call_name = call.name.id();
        let sym = self.env.globals.resolve(call_name).ok_or_else(|| {
            TypeError::UndefinedVariable(self.env.interner.resolve(&call_name).to_string())
        })?;

        match call.kind.as_ref().expect("call kind must be resolved") {
            ExpCallKind::Predicate => Err(TypeError::PredicateInPureContext(
                self.env.interner.resolve(&call_name).to_string(),
            )),
            ExpCallKind::Function | ExpCallKind::DomainFunction | ExpCallKind::AdtConstructor => {
                let (params, ret_ty) = match sym.signature() {
                    GlobalSignature::Function(s) | GlobalSignature::DomainFunction(s) => {
                        (s.params.clone(), s.ret.clone())
                    }
                    GlobalSignature::AdtConstructor(s) => (s.params.clone(), s.ret.clone()),
                    _ => {
                        return Err(TypeError::Other(format!(
                            "{} is not callable",
                            self.env.interner.resolve(&call_name)
                        )));
                    }
                };
                if params.len() != call.args.len() {
                    return Err(TypeError::WrongArgCount {
                        name: self.env.interner.resolve(&call_name).to_string(),
                        expected: params.len(),
                        found: call.args.len(),
                    });
                }
                // Instantiate the callee's free type parameters with fresh
                // type variables (empty for a monomorphic signature), then
                // unify args and result against the substituted signature.
                let mut sig_tys = params.clone();
                sig_tys.push(ret_ty.clone());
                let subst = self.instantiate_generics(&sig_tys);
                for (arg, expected) in call.args.iter_mut().zip(params.iter()) {
                    let arg_key = self.constrain_pure(arg)?;
                    self.impose_type(arg_key, expected, &subst)?;
                }
                self.impose_type(key, &ret_ty, &subst)?;
                Ok(())
            }
            ExpCallKind::Macro => Err(TypeError::Other(
                "macro in expression (should have been inlined)".to_string(),
            )),
        }
    }

    fn constrain_field(
        &mut self,
        base: &mut viper::Exp,
        field_name: &viper::Ident,
        key: TcKey,
    ) -> Result<(), TypeError> {
        let field_id = field_name.id();
        let sym = self.env.globals.resolve(field_id).ok_or_else(|| {
            TypeError::Other(format!(
                "unknown field: {}",
                self.env.interner.resolve(&field_id)
            ))
        })?;
        let field_ty = sym.as_field().ok_or_else(|| {
            TypeError::Other(format!(
                "{} is not a field",
                self.env.interner.resolve(&field_id)
            ))
        })?;
        let ret_ty = field_ty.clone();
        let base_key = self.constrain_pure(base)?;
        self.tc
            .impose(base_key.concretizes_explicit(ViperTcType::Ref))?;
        self.impose_type(key, &ret_ty, &HashMap::default())?;
        Ok(())
    }

    fn constrain_resource(&mut self, exp: &mut viper::Exp) -> Result<(), TypeError> {
        match exp.kind.as_mut() {
            viper::ExpKind::Field(base, _field_name) => {
                let base_key = self.constrain_pure(base)?;
                self.tc
                    .impose(base_key.concretizes_explicit(ViperTcType::Ref))?;
                Ok(())
            }
            viper::ExpKind::Call(call) => match call.kind.as_ref().expect("call kind resolved") {
                viper::ExpCallKind::Predicate => self.constrain_predicate_resource(call),
                _ => Err(TypeError::Other(
                    "resource position requires field or predicate call".to_string(),
                )),
            },
            _ => Err(TypeError::Other(
                "resource position requires field or predicate call".to_string(),
            )),
        }
    }

    fn constrain_predicate_resource(
        &mut self,
        call: &mut viper::Call<viper::ExpCallKind>,
    ) -> Result<(), TypeError> {
        let call_name = call.name.id();
        let sym = self.env.globals.resolve(call_name).ok_or_else(|| {
            TypeError::UndefinedVariable(self.env.interner.resolve(&call_name).to_string())
        })?;
        let sig = sym.as_predicate().ok_or_else(|| {
            TypeError::Other(format!(
                "{} is not a predicate",
                self.env.interner.resolve(&call_name)
            ))
        })?;
        if sig.params.len() != call.args.len() {
            return Err(TypeError::WrongArgCount {
                name: self.env.interner.resolve(&call_name).to_string(),
                expected: sig.params.len(),
                found: call.args.len(),
            });
        }
        let expected_params: Vec<Type> = sig.params.clone();
        for (arg, expected) in call.args.iter_mut().zip(expected_params.iter()) {
            let arg_key = self.constrain_pure(arg)?;
            self.impose_type(arg_key, expected, &HashMap::default())?;
        }
        Ok(())
    }

    fn constrain_spatial(&mut self, exp: &mut viper::Exp) -> Result<(), TypeError> {
        use viper::ExpKind;

        // A bare predicate call in assertion position is shorthand for full permission.
        if let ExpKind::Call(call) = exp.kind.as_mut() {
            if matches!(call.kind, Some(viper::ExpCallKind::Predicate)) {
                return self.constrain_predicate_resource(call);
            }
        }

        // An `acc`-free subtree is one pure fact: constrain it whole, so each
        // of its nodes gets a key. A quantified permission's pure leaf (e.g. a
        // pure `c ==> e` or `a && b`) is lowered whole by `flatten_qp`, not
        // walked like the spatial `==>` / `&&` below.
        // A pair `[A, B]` is an assertion even when both sides are pure.
        let pure = !mentions_acc(exp) && !mentions_pair(exp);
        match exp.kind.as_mut() {
            _ if pure => {
                let pure_key = self.constrain_pure(exp)?;
                self.tc
                    .impose(pure_key.concretizes_explicit(ViperTcType::Bool))?;
                Ok(())
            }
            ExpKind::Acc(acc_exp) => {
                self.constrain_resource(&mut acc_exp.loc)?;
                // Viper's `acc(loc, Perm)`: a permission amount is a `Perm`.
                // An `Int` subterm reaches it only through `*` or `/`, which
                // promote it (`resolve_arith`).
                let perm_key = self.constrain_pure(&mut acc_exp.perm)?;
                self.tc
                    .impose(perm_key.concretizes_explicit(ViperTcType::Real))?;
                Ok(())
            }
            ExpKind::BinOp(viper::BinOp::And | viper::BinOp::InhaleExhale, l, r) => {
                self.constrain_spatial(l)?;
                self.constrain_spatial(r)
            }
            ExpKind::BinOp(viper::BinOp::Implies, l, r) => {
                let cond_key = self.constrain_pure(l)?;
                self.tc
                    .impose(cond_key.concretizes_explicit(ViperTcType::Bool))?;
                self.constrain_spatial(r)
            }
            ExpKind::Ternary(cond, then, else_) => {
                let cond_key = self.constrain_pure(cond)?;
                self.tc
                    .impose(cond_key.concretizes_explicit(ViperTcType::Bool))?;
                self.constrain_spatial(then)?;
                self.constrain_spatial(else_)
            }
            // A quantified permission: the body is spatial (it holds the `acc`),
            // constrained inside the binder scope. An `acc`-free `forall` is a
            // pure fact and falls through to `constrain_pure`, which also gives
            // the quantifier node itself the `Bool` key its lowering reads.
            ExpKind::Quantifier(QuantifierKind::Forall, bound_vars, triggers, body)
                if mentions_acc(body) =>
            {
                if mentions_pair(body) {
                    return Err(TypeError::Unsupported(
                        "inhale-exhale expression `[A, B]` inside a quantifier",
                    ));
                }
                self.with_binders(bound_vars, triggers, |this| this.constrain_spatial(body))
            }
            _ => {
                let pure_key = self.constrain_pure(exp)?;
                self.tc
                    .impose(pure_key.concretizes_explicit(ViperTcType::Bool))?;
                Ok(())
            }
        }
    }
}

// ==========================================
// 8. Phase 3 — lowering to typed
// ==========================================

impl<'a, 'g> LoweringCtx<'a, 'g> {
    fn lower_pure<Ext: PureExt>(&self, exp: &viper::Exp) -> Result<TypedPureExp<Ext>, TypeError> {
        let ty = self.resolved_ty(exp)?;
        let kind = self.lower_pure_kind::<Ext>(exp)?;
        Ok(TypedPureExp {
            ty,
            exp: Box::new(kind),
        })
    }

    fn lower_pure_kind<Ext: PureExt>(
        &self,
        exp: &viper::Exp,
    ) -> Result<PureExpKind<Ext>, TypeError> {
        use viper::ExpKind;

        match &*exp.kind {
            ExpKind::Const(c) => Ok(PureExpKind::Const(lower_const_literal(c))),

            ExpKind::Ident(ident) => Ok(PureExpKind::Ident(self.env.local_name(ident.id()))),

            // Typecheck admitted `result` only in a function postcondition,
            // where translation binds it like a parameter.
            ExpKind::Result => Ok(PureExpKind::Ident(Ident(
                self.env
                    .interner
                    .get("result")
                    .expect("interned by `finalize`"),
            ))),

            ExpKind::Old(label, inner) => {
                let inner_exp = self.lower_pure::<Ext>(inner)?;
                let label_spur = label.as_ref().map(|l| l.id());
                let ext = Ext::lower_old(
                    label_spur,
                    inner_exp,
                    &self.env.names.labels,
                    self.env.interner,
                )?;
                Ok(PureExpKind::Ext(ext))
            }

            // Ascription only guides inference; the typed AST carries the
            // resolved type on every node, so the wrapper is erased here.
            ExpKind::Ascribe(inner, _ascribed_ty) => {
                let inner_exp = self.lower_pure::<Ext>(inner)?;
                Ok(*inner_exp.exp)
            }

            ExpKind::UnOp(op, inner) => self.lower_unop::<Ext>(op, inner),

            ExpKind::BinOp(op, left, right) => {
                let le = self.lower_pure::<Ext>(left)?;
                let re = self.lower_pure::<Ext>(right)?;
                Ok(PureExpKind::Binary(lower_bin_op(op), le, re))
            }

            ExpKind::Ternary(cond, then, else_) => Ok(PureExpKind::Ternary {
                if_: self.lower_pure::<Ext>(cond)?,
                then: self.lower_pure::<Ext>(then)?,
                else_: self.lower_pure::<Ext>(else_)?,
            }),

            ExpKind::LetIn(binder, value, body) => Ok(PureExpKind::LetIn {
                binder: Ident(binder.0.id()),
                value: self.lower_pure::<Ext>(value)?,
                exp: self.lower_pure::<Ext>(body)?,
            }),

            ExpKind::Call(call) => self.lower_call::<Ext>(call),

            ExpKind::Field(base, field_name) => {
                let base_exp = self.lower_pure::<Ext>(base)?;
                let node = typed::HeapNode::Field(base_exp, Ident(field_name.id()));
                Ok(PureExpKind::Ext(Ext::lower_heap(node)?))
            }

            ExpKind::HeapUpdate(viper::HeapUpdateOp::Unfold, acc_exp, body) => {
                let resource = self.lower_resource::<Ext>(&acc_exp.loc)?;
                let perm = self.lower_pure::<Ext>(&acc_exp.perm)?;
                let pred_call = match *resource.0 {
                    ResourceExpKind::PredicateCall(call) => call,
                    ResourceExpKind::Field(..) => {
                        return Err(TypeError::Other("cannot unfold a field".to_string()));
                    }
                };
                check_predicate_foldable(self.env.globals, self.env.interner, pred_call.name.0)?;
                let body_exp = self.lower_pure::<Ext>(body)?;
                let node =
                    typed::HeapNode::Unfolding(PredicateWithPerm { pred_call, perm }, body_exp);
                Ok(PureExpKind::Ext(Ext::lower_heap(node)?))
            }

            ExpKind::AdtDestructor(base, field) => {
                let base_exp = self.lower_pure::<Ext>(base)?;
                Ok(PureExpKind::AdtDestructor(base_exp, Ident(field.id())))
            }

            ExpKind::AdtDiscriminator(base, variant) => {
                let base_exp = self.lower_pure::<Ext>(base)?;
                Ok(PureExpKind::AdtDiscriminator(base_exp, Ident(variant.id())))
            }

            // A quantifier is a first-class term only in a `LOWER_FORALL`
            // context (axioms, contracts, predicate bodies, method statements);
            // elsewhere (`!`) it is erased to `true` without recursing into the
            // body (so unsupported forms like quantified permissions stay
            // silently erased). Triggers and body are lowered with the host's
            // own extension: a quantifier body allows what its host allows
            // (see `typed::Forall`).
            ExpKind::Quantifier(kind, bound_vars, triggers, body) => {
                if !Ext::LOWER_FORALL {
                    return Ok(PureExpKind::Const(Literal::Bool(true)));
                }
                let bound: Vec<TypedIdent> = bound_vars
                    .iter()
                    .map(|bv| TypedIdent {
                        name: Ident(bv.idn.0.id()),
                        ty: type_with_generics(&bv.ty, &self.rigid),
                    })
                    .collect();
                let lowered_triggers = self.lower_triggers::<Ext>(triggers)?;
                let lowered_body = self.lower_pure::<Ext>(body)?;
                // Triggers are validated for `forall` only — `build_forall`
                // rejects `exists` outright, and that is the error worth showing.
                if matches!(kind, viper::QuantifierKind::Forall) {
                    check_triggers(&bound, &lowered_triggers, self.env.interner)?;
                }
                let depths = annotations::inst_depths(&exp.annotations, triggers.len())?;
                Ext::build_forall(*kind, bound, lowered_triggers, depths, lowered_body)
            }

            ExpKind::Index(base, op) => {
                let base = self.lower_pure::<Ext>(base)?;
                // A map lookup or update: typecheck made the base a `Map`.
                if matches!(base.ty, Type::Collection(BuiltinCollection::Map(..))) {
                    let op = match op {
                        viper::IndexOp::Index(k) => MapIndexOp::Lookup(self.lower_pure::<Ext>(k)?),
                        viper::IndexOp::Assign(k, v) => MapIndexOp::Update(
                            self.lower_pure::<Ext>(k)?,
                            self.lower_pure::<Ext>(v)?,
                        ),
                        other => unreachable!("typecheck made `{other:?}`'s base a sequence"),
                    };
                    return Ok(PureExpKind::MapIndex(base, op));
                }
                let op = match op {
                    viper::IndexOp::Index(i) => SeqIndexOp::Index(self.lower_pure::<Ext>(i)?),
                    viper::IndexOp::UpperBound(n) => SeqIndexOp::Take(self.lower_pure::<Ext>(n)?),
                    viper::IndexOp::LowerBound(n) => SeqIndexOp::Drop(self.lower_pure::<Ext>(n)?),
                    viper::IndexOp::Range(a, b) => {
                        SeqIndexOp::Slice(self.lower_pure::<Ext>(a)?, self.lower_pure::<Ext>(b)?)
                    }
                    viper::IndexOp::Assign(i, v) => {
                        SeqIndexOp::Update(self.lower_pure::<Ext>(i)?, self.lower_pure::<Ext>(v)?)
                    }
                };
                Ok(PureExpKind::SeqIndex(base, op))
            }
            // The element type is not stored: it is the resolved `Seq[T]` of
            // this node, which `lower_pure` attaches.
            ExpKind::SeqLit(_, elems) => Ok(PureExpKind::SeqLit(
                elems
                    .iter()
                    .map(|e| self.lower_pure::<Ext>(e))
                    .collect::<Result<_, _>>()?,
            )),
            // Likewise for a set literal and its `Set[T]`.
            ExpKind::SetLit(_, elems) => Ok(PureExpKind::SetLit(
                elems
                    .iter()
                    .map(|e| self.lower_pure::<Ext>(e))
                    .collect::<Result<_, _>>()?,
            )),
            // And for a multiset literal and its `Multiset[T]`.
            ExpKind::MultisetLit(_, elems) => Ok(PureExpKind::MultisetLit(
                elems
                    .iter()
                    .map(|e| self.lower_pure::<Ext>(e))
                    .collect::<Result<_, _>>()?,
            )),
            // And for a map literal and its `Map[K, V]`.
            ExpKind::MapLit(_, entries) => Ok(PureExpKind::MapLit(
                entries
                    .iter()
                    .map(|e| {
                        Ok((
                            self.lower_pure::<Ext>(&e.key)?,
                            self.lower_pure::<Ext>(&e.value)?,
                        ))
                    })
                    .collect::<Result<_, TypeError>>()?,
            )),
            ExpKind::MapDomain(m) => Ok(PureExpKind::MapDomain(self.lower_pure::<Ext>(m)?)),
            ExpKind::MapRange(m) => Ok(PureExpKind::MapRange(self.lower_pure::<Ext>(m)?)),

            // Everything that has no pure lowering. `scan_declaration` names
            // most of these before typechecking runs; this is the backstop, and
            // it reports the construct rather than dumping the AST node.
            other => Err(TypeError::Unsupported(describe_exp(other))),
        }
    }

    fn lower_unop<Ext: PureExt>(
        &self,
        op: &viper::UnOp,
        inner: &viper::Exp,
    ) -> Result<PureExpKind<Ext>, TypeError> {
        match op {
            viper::UnOp::Not => Ok(PureExpKind::Unary(
                UnOp::Not,
                self.lower_pure::<Ext>(inner)?,
            )),
            viper::UnOp::Neg => Ok(PureExpKind::Unary(
                UnOp::Neg,
                self.lower_pure::<Ext>(inner)?,
            )),
            viper::UnOp::Perm => {
                let resource = self.lower_resource::<Ext>(inner)?;
                Ok(PureExpKind::Ext(Ext::lower_perm(resource)?))
            }
            viper::UnOp::Cardinality => Ok(PureExpKind::Unary(
                UnOp::Cardinality,
                self.lower_pure::<Ext>(inner)?,
            )),
        }
    }

    fn lower_call<Ext: PureExt>(
        &self,
        call: &viper::Call<viper::ExpCallKind>,
    ) -> Result<PureExpKind<Ext>, TypeError> {
        use viper::ExpCallKind;
        let call_name = call.name.id();
        match call.kind.as_ref().expect("call kind must be resolved") {
            ExpCallKind::Predicate => Err(TypeError::PredicateInPureContext(
                self.env.interner.resolve(&call_name).to_string(),
            )),
            kind @ (ExpCallKind::Function
            | ExpCallKind::DomainFunction
            | ExpCallKind::AdtConstructor) => {
                let mut args = Vec::with_capacity(call.args.len());
                for arg in call.args.iter() {
                    args.push(self.lower_pure::<Ext>(arg)?);
                }
                let call = Call {
                    name: Ident(call_name),
                    args,
                };
                match kind {
                    ExpCallKind::AdtConstructor => Ok(PureExpKind::AdtConstructor(call)),
                    // A domain function call is pure — it lands in the pure node
                    // directly (no heap dependence).
                    ExpCallKind::DomainFunction => Ok(PureExpKind::DomainFunctionCall(call)),
                    // A Viper `function` call is heap-dependent — supplied via the
                    // context's `Ext` (rejected in a pure context).
                    _ => Ok(PureExpKind::Ext(Ext::lower_heap(
                        typed::HeapNode::FunctionCall(call),
                    )?)),
                }
            }
            ExpCallKind::Macro => Err(TypeError::Other(
                "macro in expression (should have been inlined)".to_string(),
            )),
        }
    }

    /// Lower a quantifier's trigger groups (shared by the pure `forall` and the
    /// quantified permission). Their shape is checked by [`check_triggers`].
    fn lower_triggers<Ext: PureExt>(
        &self,
        triggers: &[viper::Trigger],
    ) -> Result<Vec<Vec<TriggerTerm<Ext>>>, TypeError> {
        triggers
            .iter()
            .map(|trig| {
                trig.exp
                    .iter()
                    .map(|e| self.lower_trigger_term::<Ext>(e))
                    .collect::<Result<Vec<_>, _>>()
            })
            .collect()
    }

    /// Lower one trigger term. A field read or a predicate instance at the root
    /// is a [`TriggerTerm::Location`] where the host has a heap. Without one, a
    /// field read is lowered as an expression, which rejects it with its usual
    /// error (`FieldAccessInAxiom`, ...), and a predicate instance is rejected
    /// here: it has no type key to lower as an expression
    /// (`ConstraintCtx::with_binders`).
    fn lower_trigger_term<Ext: PureExt>(
        &self,
        exp: &viper::Exp,
    ) -> Result<TriggerTerm<Ext>, TypeError> {
        match &*exp.kind {
            viper::ExpKind::Call(call)
                if matches!(call.kind, Some(viper::ExpCallKind::Predicate)) =>
            {
                if !Ext::HAS_HEAP {
                    return Err(TypeError::PredicateInPureContext(
                        self.env.interner.resolve(&call.name.id()).to_string(),
                    ));
                }
                Ok(TriggerTerm::Location(
                    self.lower_predicate_resource::<Ext>(call)?,
                ))
            }
            viper::ExpKind::Field(..) if Ext::HAS_HEAP => {
                Ok(TriggerTerm::Location(self.lower_resource::<Ext>(exp)?))
            }
            _ => Ok(TriggerTerm::Exp(self.lower_pure::<Ext>(exp)?)),
        }
    }

    fn lower_resource<Ext: PureExt>(
        &self,
        exp: &viper::Exp,
    ) -> Result<ResourceExp<Ext>, TypeError> {
        match &*exp.kind {
            viper::ExpKind::Field(base, field_name) => {
                let base_exp = self.lower_pure::<Ext>(base)?;
                Ok(ResourceExp(Box::new(ResourceExpKind::Field(
                    base_exp,
                    Ident(field_name.id()),
                ))))
            }
            viper::ExpKind::Call(call) => match call.kind.as_ref().expect("call kind resolved") {
                viper::ExpCallKind::Predicate => self.lower_predicate_resource::<Ext>(call),
                _ => Err(TypeError::Other(
                    "resource position requires field or predicate call".to_string(),
                )),
            },
            _ => Err(TypeError::Other(
                "resource position requires field or predicate call".to_string(),
            )),
        }
    }

    fn lower_predicate_resource<Ext: PureExt>(
        &self,
        call: &viper::Call<viper::ExpCallKind>,
    ) -> Result<ResourceExp<Ext>, TypeError> {
        let mut args = Vec::with_capacity(call.args.len());
        for arg in call.args.iter() {
            args.push(self.lower_pure::<Ext>(arg)?);
        }
        Ok(ResourceExp(Box::new(ResourceExpKind::PredicateCall(
            Call {
                name: Ident(call.name.id()),
                args,
            },
        ))))
    }

    /// Flatten the body of a quantified permission into its leaves, each
    /// paired with the conjunction of the guards on its path. This is Silver's
    /// `desugarSourceQuantifiedPermissionSyntax` (its `&&`, `==>` and `? :`
    /// cases):
    ///
    /// | body | action |
    /// |---|---|
    /// | `acc`-free `e` | one [`QpLeaf::Pure`], `⋀conds ==> e` (just `e` if none) |
    /// | `c ==> r` | push `c`, recurse into `r` |
    /// | `c ? t : e` | push `c` for `t`, push `!c` for `e` |
    /// | `l && r` | recurse into both |
    /// | `acc(R, p)` / bare `P(..)` | one [`QpLeaf::Perm`], `cond = ⋀conds` (`true` if none) |
    /// | anything else | rejected (e.g. a nested quantified permission) |
    ///
    /// Leaves come out in source order, so a pure leaf that reads a location
    /// follows the leaf that grants it, as in `acc(x.f) && x.f == 1`.
    ///
    /// Everything is lowered with the host's extension `A`, so a heap read in
    /// the condition, receiver or amount (e.g. `n.next.f`) is legal wherever
    /// the host allows one; translation decides whether it can be lowered.
    fn flatten_qp<A: PureExt>(
        &self,
        exp: &viper::Exp,
        conds: &mut Vec<TypedPureExp<A>>,
        out: &mut Vec<QpLeaf<A>>,
    ) -> Result<(), TypeError> {
        use viper::ExpKind;
        let conj = |conds: &[TypedPureExp<A>]| -> TypedPureExp<A> {
            conds
                .iter()
                .cloned()
                .reduce(|l, r| TypedPureExp {
                    ty: Type::Bool,
                    exp: Box::new(PureExpKind::Binary(BinOp::And, l, r)),
                })
                .unwrap_or(TypedPureExp {
                    ty: Type::Bool,
                    exp: Box::new(PureExpKind::Const(Literal::Bool(true))),
                })
        };
        if !mentions_acc(exp) {
            let body = self.lower_pure::<A>(exp)?;
            let body = if conds.is_empty() {
                body
            } else {
                TypedPureExp {
                    ty: Type::Bool,
                    exp: Box::new(PureExpKind::Binary(BinOp::Implies, conj(conds), body)),
                }
            };
            out.push(QpLeaf::Pure(body));
            return Ok(());
        }
        if let ExpKind::Call(call) = &*exp.kind
            && matches!(call.kind, Some(viper::ExpCallKind::Predicate))
        {
            let res = self.lower_predicate_resource::<A>(call)?;
            out.push(QpLeaf::Perm(conj(conds), res, write_perm()));
            return Ok(());
        }
        match &*exp.kind {
            ExpKind::Acc(acc_exp) => {
                let res = self.lower_resource::<A>(&acc_exp.loc)?;
                let perm = self.lower_pure::<A>(&acc_exp.perm)?;
                out.push(QpLeaf::Perm(conj(conds), res, perm));
                Ok(())
            }
            ExpKind::BinOp(viper::BinOp::And, l, r) => {
                self.flatten_qp(l, conds, out)?;
                self.flatten_qp(r, conds, out)
            }
            ExpKind::BinOp(viper::BinOp::Implies, c, r) => {
                conds.push(self.lower_pure::<A>(c)?);
                let res = self.flatten_qp(r, conds, out);
                conds.pop();
                res
            }
            ExpKind::Ternary(c, then, else_) => {
                let c = self.lower_pure::<A>(c)?;
                conds.push(c.clone());
                let res = self.flatten_qp(then, conds, out);
                conds.pop();
                res?;
                conds.push(TypedPureExp {
                    ty: Type::Bool,
                    exp: Box::new(PureExpKind::Unary(UnOp::Not, c)),
                });
                let res = self.flatten_qp(else_, conds, out);
                conds.pop();
                res
            }
            _ => Err(TypeError::Unsupported(
                "this `acc`-holding shape inside a quantified permission",
            )),
        }
    }

    fn lower_spatial<Ext: PureExt>(&self, exp: &viper::Exp) -> Result<SpatialExp<Ext>, TypeError> {
        use viper::ExpKind;

        if let ExpKind::Call(call) = &*exp.kind {
            if matches!(call.kind, Some(viper::ExpCallKind::Predicate)) {
                let resource = self.lower_predicate_resource::<Ext>(call)?;
                return Ok(SpatialExp(Box::new(SpatialExpKind::Acc(
                    resource,
                    write_perm(),
                ))));
            }
        }

        match &*exp.kind {
            ExpKind::Acc(acc_exp) => {
                let resource = self.lower_resource::<Ext>(&acc_exp.loc)?;
                let perm_exp = self.lower_pure::<Ext>(&acc_exp.perm)?;
                Ok(SpatialExp(Box::new(SpatialExpKind::Acc(
                    resource, perm_exp,
                ))))
            }

            ExpKind::BinOp(viper::BinOp::And, l, r) => {
                let ls = self.lower_spatial::<Ext>(l)?;
                let rs = self.lower_spatial::<Ext>(r)?;
                Ok(SpatialExp(Box::new(SpatialExpKind::Conj(ls, rs))))
            }

            ExpKind::BinOp(viper::BinOp::InhaleExhale, l, r) => {
                let ls = self.lower_spatial::<Ext>(l)?;
                let rs = self.lower_spatial::<Ext>(r)?;
                Ok(SpatialExp(Box::new(SpatialExpKind::InhaleExhale(ls, rs))))
            }

            ExpKind::BinOp(viper::BinOp::Implies, l, r) => {
                let cond_exp = self.lower_pure::<Ext>(l)?;
                let rs = self.lower_spatial::<Ext>(r)?;
                Ok(SpatialExp(Box::new(SpatialExpKind::Implies(cond_exp, rs))))
            }

            ExpKind::Ternary(cond, then, else_) => {
                let cond_exp = self.lower_pure::<Ext>(cond)?;
                let then_s = self.lower_spatial::<Ext>(then)?;
                let else_s = self.lower_spatial::<Ext>(else_)?;
                Ok(SpatialExp(Box::new(SpatialExpKind::Ternary {
                    if_: cond_exp,
                    then: then_s,
                    else_: else_s,
                })))
            }
            // A quantified permission. Binders and triggers lower exactly as
            // for a pure `forall` (innards in the host's `Ext`); the body is flattened
            // into one `QuantPerm` per `acc` (see `flatten_qp`), joined by
            // `Conj`. Unlike a pure `forall`, an empty trigger list is legal.
            ExpKind::Quantifier(QuantifierKind::Forall, bound_vars, triggers, body)
                if mentions_acc(body) =>
            {
                let bound: Vec<TypedIdent> = bound_vars
                    .iter()
                    .map(|bv| TypedIdent {
                        name: Ident(bv.idn.0.id()),
                        ty: type_with_generics(&bv.ty, &self.rigid),
                    })
                    .collect();
                let lowered_triggers = self.lower_triggers::<Ext>(triggers)?;
                if !lowered_triggers.is_empty() {
                    check_triggers(&bound, &lowered_triggers, self.env.interner)?;
                }
                // Its instances are those of the axioms the heap states for it,
                // which the annotation has no trigger sets of to name,
                // so `annotations::check_depths` leaves this case to here.
                if exp.annotations.has(annotations::DEPTH) {
                    return Err(TypeError::Unsupported(
                        "@helium.depth on a quantified permission",
                    ));
                }
                let mut leaves = Vec::new();
                self.flatten_qp(body, &mut Vec::new(), &mut leaves)?;
                let parts = leaves
                    .into_iter()
                    .map(|leaf| match leaf {
                        QpLeaf::Perm(cond, res, perm) => Ok(SpatialExp(Box::new(
                            SpatialExpKind::Forall(Box::new(typed::QuantPerm {
                                bound: bound.clone(),
                                location_trigger: lowered_triggers.is_empty()
                                    && location_can_trigger(&bound, &res),
                                triggers: lowered_triggers.clone(),
                                cond,
                                res,
                                perm,
                            })),
                        ))),
                        // A pure leaf is a pure `forall` over the same binders
                        // and triggers. Like any pure `forall` it needs an
                        // explicit trigger: the QP's location is not borrowed.
                        QpLeaf::Pure(body) => {
                            check_triggers(&bound, &lowered_triggers, self.env.interner)?;
                            let forall = Ext::build_forall(
                                QuantifierKind::Forall,
                                bound.clone(),
                                lowered_triggers.clone(),
                                vec![InstDepth::Default; lowered_triggers.len()],
                                body,
                            )?;
                            Ok(SpatialExp(Box::new(SpatialExpKind::Pure(TypedPureExp {
                                ty: Type::Bool,
                                exp: Box::new(forall),
                            }))))
                        }
                    })
                    .collect::<Result<Vec<_>, TypeError>>()?;
                // `mentions_acc(body)` held, so a leaf without an `acc` means
                // the `acc` hid in a shape `flatten_qp` rejects; it never gets
                // here. `ok_or` keeps the old error should that change.
                parts
                    .into_iter()
                    .tree_reduce(|l, r| SpatialExp(Box::new(SpatialExpKind::Conj(l, r))))
                    .ok_or(TypeError::Unsupported(
                        "quantified permission without an `acc`",
                    ))
            }

            _ => {
                let pure_exp = self.lower_pure::<Ext>(exp)?;
                Ok(SpatialExp(Box::new(SpatialExpKind::Pure(pure_exp))))
            }
        }
    }
}

/// One leaf of a quantified permission's body (see `LoweringCtx::flatten_qp`).
enum QpLeaf<A> {
    /// `cond ==> acc(res, perm)`: becomes a [`typed::QuantPerm`].
    Perm(TypedPureExp<A>, ResourceExp<A>, TypedPureExp<A>),
    /// An `acc`-free conjunct, already guarded by its path's conditions:
    /// becomes a pure `forall` over the QP's binders and triggers.
    Pure(TypedPureExp<A>),
}

// ==========================================
// 9. Constant lowering helpers
// ==========================================

/// Type of a literal, used during constraint generation (no `typed` produced).
fn const_type(c: &viper::ConstKind) -> Type {
    match c {
        viper::ConstKind::Bool(_) => Type::Bool,
        viper::ConstKind::Int(_) => Type::Int,
        viper::ConstKind::Real(_) | viper::ConstKind::Wildcard | viper::ConstKind::Epsilon => {
            Type::Real
        }
        viper::ConstKind::Null => Type::Ref,
    }
}

/// A name for an expression form that has no lowering, for the error message.
fn describe_exp(exp: &viper::ExpKind) -> &'static str {
    match exp {
        viper::ExpKind::Unsupported(what) => what,
        viper::ExpKind::MagicWand(..) => "magic wand `--*`",
        viper::ExpKind::ForPerm(..) => "forperm",
        viper::ExpKind::Index(..) => "collection indexing",
        viper::ExpKind::Acc(..) => "a permission in a pure expression",
        viper::ExpKind::HeapUpdate(..) => "folding/applying/packaging",
        _ => "this expression",
    }
}

fn lower_const_literal(c: &viper::ConstKind) -> Literal {
    match c {
        viper::ConstKind::Bool(b) => Literal::Bool(*b),
        viper::ConstKind::Int(i) => Literal::Int(i.clone()),
        viper::ConstKind::Real(r) => Literal::Real(r.clone()),
        viper::ConstKind::Null => Literal::Null,
        viper::ConstKind::Wildcard => Literal::Wildcard,
        viper::ConstKind::Epsilon => Literal::Real(num::BigRational::new(
            num::BigInt::from(0),
            num::BigInt::from(1),
        )),
    }
}

fn lower_bin_op(op: &viper::BinOp) -> BinOp {
    use viper::BinOp as S;
    match op {
        S::And => BinOp::And,
        S::Or => BinOp::Or,
        S::Implies => BinOp::Implies,
        S::Iff => BinOp::Iff,
        S::Eq => BinOp::Eq,
        S::Neq => BinOp::Neq,
        S::Lt => BinOp::Lt,
        S::Le => BinOp::Le,
        S::Gt => BinOp::Gt,
        S::Ge => BinOp::Ge,
        S::Plus => BinOp::Plus,
        S::Minus => BinOp::Minus,
        S::Mult => BinOp::Mult,
        S::Div => BinOp::Div,
        S::IntDiv => BinOp::IntDiv,
        S::Mod => BinOp::Mod,
        S::Concat => BinOp::Concat,
        S::In => BinOp::In,
        S::Range => BinOp::Range,
        S::Union => BinOp::Union,
        S::SetMinus => BinOp::SetMinus,
        S::Intersection => BinOp::Intersection,
        S::Subset => BinOp::Subset,
        // No pure lowering: `constrain_binop` rejects it before lowering runs.
        S::InhaleExhale => unreachable!("`[A, B]` is rejected by constrain_binop"),
    }
}

// ==========================================
// 10. Statement lowering
// ==========================================

/// Collect labels and allocate flat CFG names after macro expansion, which
/// can introduce multiple copies of a local declaration.
#[derive(Default)]
struct MethodNames {
    labels: HashSet<Spur>,
    // The first declaration keeps its spelling. The queue holds later names in declaration order.
    reused: HashMap<Spur, std::collections::VecDeque<Spur>>,
}

impl MethodNames {
    fn collect(
        &mut self,
        stmts: &[viper::Statement],
        globals: &Globals,
        interner: &mut Interner,
    ) -> Result<(), TypeError> {
        use viper::StatementKind as S;
        for stmt in stmts {
            match &stmt.kind {
                S::Label(decl, _) => {
                    let id = decl.0.id();
                    if !self.labels.insert(id) || globals.resolve(id).is_some() {
                        return Err(TypeError::ShadowedName(interner.resolve(&id).to_string()));
                    }
                }
                S::Var(decls, _) => {
                    for decl in decls {
                        let name = decl.idn.0.id();
                        self.reused
                            .entry(name)
                            .and_modify(|ids| {
                                let alias =
                                    format!("{}#{}", interner.resolve(&name), ids.len() + 2);
                                ids.push_back(interner.get_or_intern(alias));
                            })
                            .or_default();
                    }
                }
                S::Block(block) | S::While(_, _, _, block) => {
                    self.collect(&block.0, globals, interner)?
                }
                S::If(_, then_blk, else_blk) => {
                    self.collect(&then_blk.0, globals, interner)?;
                    if let Some(b) = else_blk {
                        self.collect(&b.0, globals, interner)?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
}

fn lower_statement(
    stmt: &mut viper::Statement,
    ctx: &mut LocalEnv,
) -> Result<typed::Statement, TypeError> {
    use viper::StatementKind as S;
    match &mut stmt.kind {
        // Parsed only so the enclosing declaration survives to be reported;
        // `scan_unsupported` normally rejects the declaration before we get
        // here, so this is the backstop.
        S::Unsupported(what) => Err(TypeError::Unsupported(what)),
        S::Assume(e) => Ok(typed::Statement::Assume(ctx.typecheck_spatial(e)?)),
        S::Assert(e) => Ok(typed::Statement::Assert(ctx.typecheck_spatial(e)?)),
        S::Refute(e) => Ok(typed::Statement::Refute(ctx.typecheck_spatial(e)?)),
        S::Inhale(e) => Ok(typed::Statement::Inhale(ctx.typecheck_spatial(e)?)),
        S::Exhale(e) => Ok(typed::Statement::Exhale(ctx.typecheck_spatial(e)?)),

        S::Fold(acc) => Ok(typed::Statement::Fold(ctx.typecheck_pred_with_perm(acc)?)),
        S::Unfold(acc) => Ok(typed::Statement::Unfold(ctx.typecheck_pred_with_perm(acc)?)),

        S::Var(decls, init) => {
            let mut typed_decls = Vec::with_capacity(decls.len());
            for d in decls.iter() {
                ctx.check_type(&d.ty)?;
                typed_decls.push(ctx.add_local(d.idn.0.id(), Type::from(&d.ty))?.clone());
            }
            let lhs_types: Vec<Type> = typed_decls.iter().map(|d| d.ty.clone()).collect();
            let lowered_rhs = init
                .as_mut()
                .map(|rhs| lower_rhs_against_lhs(rhs, ctx, &lhs_types))
                .transpose()?;
            Ok(typed::Statement::Var(typed_decls, lowered_rhs))
        }

        S::Assign(lhs_list, rhs) => {
            let mut targets = HashSet::default();
            for lhs in lhs_list.iter() {
                if let viper::AssignLhs::Ident(ident) = lhs
                    && !targets.insert(ident.id())
                {
                    return Err(TypeError::DuplicateTarget(
                        ctx.interner.resolve(&ident.id()).to_string(),
                    ));
                }
            }
            // Lower LHS first — concrete types, never generic
            let lowered_lhs_typed: Vec<(typed::AssignLhs, Type)> = lhs_list
                .iter_mut()
                .map(|lhs| lower_assign_lhs_typed(lhs, ctx))
                .collect::<Result<_, _>>()?;
            let lhs_types: Vec<Type> = lowered_lhs_typed.iter().map(|(_, ty)| ty.clone()).collect();
            let lowered_rhs = lower_rhs_against_lhs(rhs, ctx, &lhs_types)?;
            let lowered_lhs = lowered_lhs_typed.into_iter().map(|(lhs, _)| lhs).collect();
            Ok(typed::Statement::Assign(lowered_lhs, lowered_rhs))
        }

        S::Block(block) => {
            let stmts = lower_scoped_block(&mut block.0, ctx)?;
            Ok(typed::Statement::Block(typed::StmtBlock(stmts)))
        }

        // A `label L` marks the current heap state; its name was already
        // collected by `MethodNames` for `old[L]` validation. Invariants
        // attached to the label (`label L invariant A`) are loop invariants;
        // they are assertions in the scope at the label, so they typecheck
        // exactly like a method's `requires`/`ensures` clauses do — except that
        // they are kept apart rather than conjoined, since a later pass exhales
        // and inhales them individually.
        S::Label(decl, invs) => {
            let invs = invs
                .iter_mut()
                .map(|inv| ctx.typecheck_spatial::<MethodBodyExt>(&mut inv.0))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(typed::Statement::Label(decl.0.id(), invs))
        }

        S::If(cond, then_blk, else_blk) => {
            let cond = ctx.typecheck_pure::<MethodBodyExt>(cond, &Type::Bool, None)?;
            let then_s = lower_scoped_block(&mut then_blk.0, ctx)?;
            let else_s = else_blk
                .as_mut()
                .map(|b| lower_scoped_block(&mut b.0, ctx))
                .transpose()?;
            Ok(typed::Statement::If(
                cond,
                typed::StmtBlock(then_s),
                else_s.map(typed::StmtBlock),
            ))
        }
        S::Goto(idn) => Ok(typed::Statement::Goto(idn.id())),
        // `while (c) invariant A { .. }`: condition and body typecheck exactly
        // like an `if`'s; the invariants are assertions in the scope at the loop
        // head, so they go through the same path as a label's. Kept structured —
        // `viper::cfg` builds the head/body/back-edge blocks, which is where the
        // single downstream loop shape is established.
        //
        // `decreases` is accepted and dropped.
        // TODO(loops): termination.
        S::While(cond, invs, _decreases, body) => {
            let cond = ctx.typecheck_pure::<MethodBodyExt>(cond, &Type::Bool, None)?;
            let invs = invs
                .iter_mut()
                .map(|inv| ctx.typecheck_spatial::<MethodBodyExt>(&mut inv.0))
                .collect::<Result<Vec<_>, _>>()?;
            let body = lower_scoped_block(&mut body.0, ctx)?;
            Ok(typed::Statement::While(cond, invs, typed::StmtBlock(body)))
        }
    }
}

fn lower_assign_lhs_typed(
    lhs: &mut viper::AssignLhs,
    ctx: &mut LocalEnv,
) -> Result<(typed::AssignLhs, Type), TypeError> {
    match lhs {
        viper::AssignLhs::Ident(ident) => {
            let spur = ident.id();
            if ctx.params.contains(&spur) {
                return Err(TypeError::NotAssignable(
                    ctx.interner.resolve(&spur).to_string(),
                ));
            }
            let local = ctx.locals.get(&spur).ok_or_else(|| {
                TypeError::UndefinedVariable(ctx.interner.resolve(&spur).to_string())
            })?;
            Ok((typed::AssignLhs::Var(local.name), local.ty.clone()))
        }
        viper::AssignLhs::Field(base, field) => {
            let field_id = field.id();
            let field_ty = ctx
                .globals
                .resolve(field_id)
                .and_then(|s| s.as_field())
                .cloned()
                .ok_or_else(|| TypeError::Other("undefined field".to_string()))?;
            let base_exp = ctx.typecheck_pure::<MethodBodyExt>(base, &Type::Ref, None)?;
            Ok((typed::AssignLhs::Field(base_exp, Ident(field_id)), field_ty))
        }
    }
}

/// Lower an assignment/var-init RHS, validating and constraining against `lhs_types`.
/// Expression RHS: constrained to `lhs_types[0]` (must be single).
/// New RHS: requires single `Ref` LHS.
/// Method call RHS: arg and return types checked against signature.
fn lower_rhs_against_lhs(
    rhs: &mut viper::AssignRhs,
    ctx: &mut LocalEnv,
    lhs_types: &[Type],
) -> Result<typed::AssignRhs, TypeError> {
    match rhs {
        viper::AssignRhs::Exp(e) => {
            if lhs_types.len() != 1 {
                return Err(TypeError::WrongReturnCount {
                    expected: 1,
                    found: lhs_types.len(),
                });
            }
            let exp = ctx.typecheck_pure::<MethodBodyExt>(e, &lhs_types[0], None)?;
            Ok(typed::AssignRhs::Exp(exp))
        }

        viper::AssignRhs::New(fields) => {
            if lhs_types.len() != 1 {
                return Err(TypeError::WrongReturnCount {
                    expected: 1,
                    found: lhs_types.len(),
                });
            }
            if lhs_types[0] != Type::Ref {
                return Err(TypeError::Other(format!(
                    "new(..) requires a Ref target, found {:?}",
                    lhs_types[0]
                )));
            }
            // `new(*)` is write access to every field the program declares.
            let fields = match fields {
                viper::StarOrNames::Star => {
                    ctx.globals.field_names().into_iter().map(Ident).collect()
                }
                viper::StarOrNames::Names(names) => names.iter().map(|n| Ident(n.id())).collect(),
            };
            Ok(typed::AssignRhs::New(fields))
        }

        viper::AssignRhs::Call(call) => {
            let call_name = call.name.id();
            // Clone sig to release borrow on ctx.globals before calling typecheck_pure.
            let sig = ctx
                .globals
                .resolve(call_name)
                .and_then(|s| s.as_method())
                .cloned()
                .ok_or_else(|| {
                    TypeError::Other(format!(
                        "method `{}` not found",
                        ctx.interner.resolve(&call_name)
                    ))
                })?;

            if sig.params.len() != call.args.len() {
                return Err(TypeError::WrongArgCount {
                    name: ctx.interner.resolve(&call_name).to_string(),
                    expected: sig.params.len(),
                    found: call.args.len(),
                });
            }
            if sig.rets.len() != lhs_types.len() {
                return Err(TypeError::WrongReturnCount {
                    expected: sig.rets.len(),
                    found: lhs_types.len(),
                });
            }
            // Each LHS type must match the corresponding return type from the signature.
            for (i, lhs_ty) in lhs_types.iter().enumerate() {
                let ret_ty = sig.rets[i].clone();
                if *lhs_ty != ret_ty {
                    return Err(TypeError::Other(format!(
                        "return {} of `{}`: expected {:?}, found {:?}",
                        i,
                        ctx.interner.resolve(&call_name),
                        ret_ty,
                        lhs_ty
                    )));
                }
            }
            // Each arg is constrained by the corresponding parameter type from the signature.
            let mut lowered_args = Vec::with_capacity(call.args.len());
            for (arg, param_ty) in call.args.iter_mut().zip(sig.params.iter()) {
                lowered_args.push(ctx.typecheck_pure::<MethodBodyExt>(arg, param_ty, None)?);
            }
            Ok(typed::AssignRhs::MethodCall(Call {
                name: Ident(call_name),
                args: lowered_args,
            }))
        }
    }
}

/// Block numbers increase in preorder. A local that went out of scope
/// before this block began belongs to a disjoint scope.
fn lower_scoped_block(
    stmts: &mut [viper::Statement],
    ctx: &mut LocalEnv,
) -> Result<Vec<typed::Statement>, TypeError> {
    ctx.next_scope += 1;
    let outer = std::mem::replace(&mut ctx.scope, ctx.next_scope);
    let mark = ctx.declared_order.len();
    let lowered = lower_stmt_block(stmts, ctx)?;
    for name in ctx.declared_order.drain(mark..) {
        ctx.locals.remove(&name);
        ctx.retired.insert(name, ctx.scope);
    }
    ctx.scope = outer;
    Ok(lowered)
}

fn lower_stmt_block(
    stmts: &mut [viper::Statement],
    ctx: &mut LocalEnv,
) -> Result<Vec<typed::Statement>, TypeError> {
    stmts.iter_mut().map(|s| lower_statement(s, ctx)).collect()
}

// ==========================================
// 11. Declaration-level functions
// ==========================================

fn typecheck_field(
    field: &viper::Field,
    globals: &Globals,
    interner: &Interner,
) -> Result<typed::Declaration, TypeError> {
    check_type(&field.0.ty, globals, interner, &|_| false)?;
    Ok(typed::Declaration::Field(typed::Field(TypedIdent {
        name: Ident(field.0.idn.0.id()),
        ty: Type::from(&field.0.ty),
    })))
}

/// Lower a parsed type, resolving a bare `Domain(p, [])` whose head is one of
/// `type_params` to `Generic(p)` (the parser emits every named type as a
/// `Domain`, so a type-parameter use arrives erased). Used for ADT variant field
/// types, which may mention the owning ADT's parameters.
fn type_with_generics(ty: &viper::Type, type_params: &[lasso::Spur]) -> Type {
    use crate::viper::parsed::ast::Type as P;
    match ty {
        P::Bool => Type::Bool,
        P::Int => Type::Int,
        P::Real => Type::Real,
        P::Ref => Type::Ref,
        P::Generic(id) => Type::Generic(Ident(id.id())),
        P::Domain(id, args) if args.is_empty() && type_params.contains(&id.id()) => {
            Type::Generic(Ident(id.id()))
        }
        P::Domain(id, args) => Type::Domain(
            Ident(id.id()),
            args.iter()
                .map(|a| type_with_generics(a, type_params))
                .collect(),
        ),
        P::Seq(t) => Type::Collection(BuiltinCollection::Seq(Box::new(type_with_generics(
            t,
            type_params,
        )))),
        P::Set(t) => Type::Collection(BuiltinCollection::Set(Box::new(type_with_generics(
            t,
            type_params,
        )))),
        P::Map(k, v) => Type::Collection(BuiltinCollection::Map(
            Box::new(type_with_generics(k, type_params)),
            Box::new(type_with_generics(v, type_params)),
        )),
        P::Multiset(t) => Type::Collection(BuiltinCollection::MultiSet(Box::new(
            type_with_generics(t, type_params),
        ))),
    }
}

/// Convert a parsed ADT into its typed declaration. Variant field types are
/// lowered with the ADT's type parameters in scope; anonymous fields are
/// rejected — the read-only interner cannot mint a destructor name for them.
fn typecheck_adt(
    adt: &viper::Adt,
    globals: &Globals,
    interner: &Interner,
) -> Result<typed::Declaration, TypeError> {
    let type_params: Vec<lasso::Spur> = adt.params.iter().map(|p| p.0.id()).collect();
    let mut variants = Vec::with_capacity(adt.variants.len());
    for v in &adt.variants {
        let mut params = Vec::with_capacity(v.fields.len());
        for field in &v.fields {
            let idn = field.idn().ok_or_else(|| {
                TypeError::Other("anonymous ADT variant field is unsupported".to_string())
            })?;
            check_type(field.ty(), globals, interner, &|p| type_params.contains(&p))?;
            params.push(TypedIdent {
                name: Ident(idn.0.id()),
                ty: type_with_generics(field.ty(), &type_params),
            });
        }
        variants.push(typed::AdtVariant {
            name: Ident(v.name.0.id()),
            params,
        });
    }
    Ok(typed::Declaration::Adt(typed::Adt {
        name: Ident(adt.name.0.id()),
        type_params: adt.params.iter().map(|p| Ident(p.0.id())).collect(),
        variants,
    }))
}

/// A domain function's typed signature. Argument and result types are lowered
/// with the owning domain's `type_params` in scope, so a type-parameter use
/// (`f1(x: T): Int`) becomes `Generic(T)` rather than an opaque `Domain(T, [])`.
fn domain_function_to_typed(
    df: &viper::DomainFunction,
    type_params: &[lasso::Spur],
) -> typed::DomainFunction {
    let params = df
        .signature
        .args
        .iter()
        .filter_map(|p| {
            p.idn().map(|idn| TypedIdent {
                name: Ident(idn.0.id()),
                ty: type_with_generics(p.ty(), type_params),
            })
        })
        .collect();
    typed::DomainFunction {
        unique: df.unique,
        name: Ident(df.signature.name.0.id()),
        params,
        ret: type_with_generics(df.signature.ret[0].ty(), type_params),
    }
}

/// A domain function's signature: well-formed types (the domain's parameters
/// in scope) and distinct parameter names.
fn check_domain_function(
    df: &viper::DomainFunction,
    type_params: &[Spur],
    globals: &Globals,
    interner: &Interner,
) -> Result<(), TypeError> {
    let is_param = |p| type_params.contains(&p);
    if df.unique && !df.signature.args.is_empty() {
        return Err(TypeError::UniqueFunctionWithParams(
            interner.resolve(&df.signature.name.0.id()).to_string(),
        ));
    }
    let mut names = HashSet::default();
    for arg in df.signature.args.iter().chain(&df.signature.ret) {
        check_type(arg.ty(), globals, interner, &is_param)?;
        if let Some(idn) = arg.idn()
            && !names.insert(idn.0.id())
        {
            return Err(TypeError::ShadowedName(
                interner.resolve(&idn.0.id()).to_string(),
            ));
        }
    }
    Ok(())
}

fn collect_params(args: &[viper::ArgOrType]) -> Vec<TypedIdent> {
    args.iter()
        .filter_map(|p| {
            p.idn().map(|idn| TypedIdent {
                name: Ident(idn.0.id()),
                ty: Type::from(p.ty()),
            })
        })
        .collect()
}

fn add_arg_locals(ctx: &mut LocalEnv, args: &[viper::ArgOrType]) -> Result<(), TypeError> {
    for arg in args {
        ctx.check_type(arg.ty())?;
        if let viper::ArgOrType::Arg(decl) = arg {
            ctx.add_local(decl.idn.0.id(), Type::from(&decl.ty))?;
        }
    }
    Ok(())
}

fn typecheck_predicate(
    pred: &mut viper::Predicate,
    globals: &Globals,
    interner: &Interner,
) -> Result<typed::Declaration, TypeError> {
    let name = Ident(pred.signature.name.0.id());
    let params = collect_params(&pred.signature.args);

    let mut ctx = LocalEnv::new(globals, interner);
    add_arg_locals(&mut ctx, &pred.signature.args)?;

    // `fold` and `unfold` share one snapshot, so the two sides of a pair could
    // not be told apart by it (Silicon issue #271).
    if pred.body.as_ref().is_some_and(|b| mentions_pair(&b.0)) {
        return Err(TypeError::Unsupported(
            "inhale-exhale expression `[A, B]` in a predicate body",
        ));
    }

    let body = pred
        .body
        .as_mut()
        .map(|b| ctx.typecheck_spatial::<typed::HeapExt>(&mut b.0))
        .transpose()?;

    Ok(typed::Declaration::Predicate(typed::Predicate {
        name,
        params,
        body,
    }))
}

fn typecheck_function(
    func: &mut viper::Function,
    globals: &Globals,
    interner: &Interner,
) -> Result<typed::Declaration, TypeError> {
    let func_spur = func.signature.name.0.id();
    let name = Ident(func_spur);
    let params = collect_params(&func.signature.args);
    let ret_ty = globals
        .resolve(func_spur)
        .and_then(|s| s.as_function())
        .map(|sig| sig.ret.clone())
        .ok_or_else(|| {
            TypeError::Other(format!(
                "internal: function `{}` not in globals",
                interner.resolve(&func_spur)
            ))
        })?;

    let mut ctx = LocalEnv::new(globals, interner);
    add_arg_locals(&mut ctx, &func.signature.args)?;
    ctx.check_type(func.signature.ret[0].ty())?;

    // The caller fills the precondition's snapshot and the unfolded body reads
    // it, so both sides of a pair must hold the same permissions: none (Silicon
    // issue #271).
    if func.contract.precondition.iter().any(mentions_acc_in_pair) {
        return Err(TypeError::Unsupported(
            "permission in an inhale-exhale expression `[A, B]` of a function precondition",
        ));
    }

    let requires = combine_spatial::<typed::HeapExt>(&mut func.contract.precondition, &ctx)?;

    // Body cannot mention `result` (only postconditions can): pass None.
    let body = func
        .body
        .as_mut()
        .map(|b| ctx.typecheck_pure::<typed::HeapExt>(&mut b.0, &ret_ty, None))
        .transpose()?;

    // Postconditions enable `result`, typed as the return type.
    let clauses = func
        .contract
        .postcondition
        .iter_mut()
        .map(|e| ctx.typecheck_function_post(e, &ret_ty))
        .collect::<Result<Vec<_>, _>>()?;
    // Balanced, like `combine_spatial`. Clauses without a pair stay one pure
    // expression.
    let ensures = clauses.into_iter().tree_reduce(|l, r| {
        SpatialExp(Box::new(match (*l.0, *r.0) {
            (SpatialExpKind::Pure(l), SpatialExpKind::Pure(r)) => {
                SpatialExpKind::Pure(TypedPureExp {
                    ty: Type::Bool,
                    exp: Box::new(PureExpKind::Binary(BinOp::And, l, r)),
                })
            }
            (l, r) => SpatialExpKind::Conj(SpatialExp(Box::new(l)), SpatialExp(Box::new(r))),
        }))
    });

    Ok(typed::Declaration::Function(typed::Function {
        name,
        params,
        ret: ret_ty,
        requires,
        ensures,
        body,
    }))
}

fn typecheck_method(
    method: &mut viper::Method,
    globals: &Globals,
    interner: &mut Interner,
) -> Result<typed::Declaration, TypeError> {
    let name = Ident(method.signature.name.0.id());
    let params = collect_params(&method.signature.args);
    let rets = collect_params(&method.signature.ret);

    let mut names = MethodNames::default();
    if let Some(body) = &method.body {
        names.collect(&body.0, globals, interner)?;
    }
    let mut ctx = LocalEnv::new(globals, interner);
    ctx.names = names;

    add_arg_locals(&mut ctx, &method.signature.args)?;
    ctx.params = method
        .signature
        .args
        .iter()
        .filter_map(|a| a.idn().map(|idn| idn.0.id()))
        .collect();

    let requires = combine_spatial::<typed::HeapExt>(&mut method.contract.precondition, &ctx)?;

    add_arg_locals(&mut ctx, &method.signature.ret)?;

    let ensures = combine_spatial::<MethodEnsuresExt>(&mut method.contract.postcondition, &ctx)?;

    let body = method
        .body
        .as_mut()
        .map(|b| lower_stmt_block(&mut b.0, &mut ctx))
        .transpose()?
        .map(typed::StmtBlock);

    Ok(typed::Declaration::Method(typed::Method {
        name,
        params,
        rets,
        requires,
        ensures,
        body,
    }))
}

/// Validate a `forall`'s triggers. Triggers are **never inferred**: a quantifier
/// with no trigger group is rejected, and so is a group we could not match on.
/// Every group must be usable (none is silently dropped) — the verifier mints one
/// instantiation rule per group, so all of them reach VMIR.
///
/// A group is a conjunctive multi-pattern and must mention every binder.
/// A term can be an application, a supported collection operation or a
/// location (`e.f`, `P(args)`). An unlabelled `old` may wrap a function or
/// domain function call at the root if its arguments contain no field reads.
fn check_triggers<Ext: PureExt>(
    bound: &[TypedIdent],
    triggers: &[Vec<TriggerTerm<Ext>>],
    interner: &Interner,
) -> Result<(), TypeError> {
    if triggers.is_empty() || triggers.iter().any(|g| g.is_empty()) {
        return Err(TypeError::MissingTrigger);
    }
    for group in triggers {
        let mut covered: HashSet<Spur> = HashSet::default();
        for term in group {
            let (args, reads) = match term {
                TriggerTerm::Location(res) => (location_args(res), Reads::Allowed),
                TriggerTerm::Exp(e)
                    if let PureExpKind::Ext(ext) = e.exp.as_ref()
                        && let TrigNode::OldCall(call) = ext.trig_node() =>
                {
                    // A field read in a pattern would use the current heap.
                    (call.args.as_slice(), Reads::Rejected)
                }
                TriggerTerm::Exp(e) if is_trigger_application(e) => {
                    check_trigger_subterms(e, Reads::Allowed, &mut covered)?;
                    continue;
                }
                TriggerTerm::Exp(_) => return Err(TypeError::TriggerNotAnApplication),
            };
            for arg in args {
                check_trigger_subterms(arg, reads, &mut covered)?;
            }
        }
        if let Some(bv) = bound.iter().find(|bv| !covered.contains(&bv.name.0)) {
            return Err(TypeError::TriggerNotCovering(
                interner.resolve(&bv.name.0).to_string(),
            ));
        }
    }
    Ok(())
}

/// Whether a quantified permission's location `f(e(xs))` can serve as its
/// trigger (used when it has none, see `translate::spatial::lower_quant_chunks`):
/// its arguments are matchable and cover every binder, as a trigger's must.
/// Not an error when it cannot: e.g. a constant receiver must still reach the
/// verifier's injectivity check. A receiver that reads the heap does not
/// qualify: the verifier derives its pattern from the compiled location
/// instead (`Canonical::pattern_of`), which also knows when a read resolved
/// to a single value and so binds no binder.
fn location_can_trigger<Ext: PureExt>(bound: &[TypedIdent], res: &ResourceExp<Ext>) -> bool {
    let mut covered: HashSet<Spur> = HashSet::default();
    location_args(res)
        .iter()
        .all(|a| check_trigger_subterms(a, Reads::Rejected, &mut covered).is_ok())
        && bound.iter().all(|bv| covered.contains(&bv.name.0))
}

/// The arguments of a location's term: `e` of `f(e)`, `args` of `P(args)`.
fn location_args<Ext>(res: &ResourceExp<Ext>) -> &[TypedPureExp<Ext>] {
    match &*res.0 {
        ResourceExpKind::Field(e, _) => std::slice::from_ref(e),
        ResourceExpKind::PredicateCall(c) => &c.args,
    }
}

/// Ordinary trigger applications. Locations and old calls have their own
/// argument checks in [`check_triggers`].
fn is_trigger_application<Ext: PureExt>(term: &TypedPureExp<Ext>) -> bool {
    use PureExpKind as P;
    match term.exp.as_ref() {
        P::DomainFunctionCall(_)
        | P::AdtConstructor(_)
        | P::AdtDestructor(..)
        | P::AdtDiscriminator(..) => true,
        P::Ext(ext) => matches!(ext.trig_node(), TrigNode::Call(_)),
        _ => coll_trigger_operands(term).is_some(),
    }
}

/// The operands of a collection operation that Silicon accepts as a trigger
/// term (`s[i]`, `|s|`, `s ++ t`, `x in s`, `Seq(..)`, take/drop/slice/update,
/// `[a..b)`; `Set(..)`, `Multiset(..)`, `union`, `intersection`,
/// `setminus`, `subset`; `Map(..)`, `m[k]`, `m[k := v]`, `domain(m)`,
/// `range(m)`), or `None` if `term` is not one.
fn coll_trigger_operands<Ext>(term: &TypedPureExp<Ext>) -> Option<Vec<&TypedPureExp<Ext>>> {
    use PureExpKind as P;
    match term.exp.as_ref() {
        P::SeqLit(elems) | P::SetLit(elems) | P::MultisetLit(elems) => Some(elems.iter().collect()),
        P::SeqIndex(base, op) => {
            let mut v = vec![base];
            v.extend(op.operands());
            Some(v)
        }
        P::MapLit(entries) => Some(entries.iter().flat_map(|(k, v)| [k, v]).collect()),
        P::MapIndex(base, op) => {
            let mut v = vec![base];
            v.extend(op.operands());
            Some(v)
        }
        P::MapDomain(m) | P::MapRange(m) => Some(vec![m]),
        P::Unary(UnOp::Cardinality, e) => Some(vec![e]),
        P::Binary(
            BinOp::Concat
            | BinOp::In
            | BinOp::Range
            | BinOp::Union
            | BinOp::Intersection
            | BinOp::SetMinus
            | BinOp::Subset,
            l,
            r,
        ) => Some(vec![l, r]),
        _ => None,
    }
}

/// Whether [`check_trigger_subterms`] admits a field read (`x.r` in
/// `{ f(x.r) }`, standing for the read's value).
#[derive(Clone, Copy)]
enum Reads {
    Allowed,
    Rejected,
}

/// Walk a trigger term, rejecting any subterm that is not a variable, a literal,
/// an application or (if `reads` allows) a field read, and recording every
/// variable it mentions in `seen` (the bound ones among these are what the
/// group covers).
fn check_trigger_subterms<Ext: PureExt>(
    term: &TypedPureExp<Ext>,
    reads: Reads,
    seen: &mut HashSet<Spur>,
) -> Result<(), TypeError> {
    use PureExpKind as P;
    match term.exp.as_ref() {
        P::Ident(id) => {
            seen.insert(id.0);
            Ok(())
        }
        P::Const(_) => Ok(()),
        _ if let Some(operands) = coll_trigger_operands(term) => {
            for e in operands {
                check_trigger_subterms(e, reads, seen)?;
            }
            Ok(())
        }
        P::AdtDestructor(e, _) | P::AdtDiscriminator(e, _) => {
            check_trigger_subterms(e, reads, seen)
        }
        P::DomainFunctionCall(call) | P::AdtConstructor(call) => {
            for a in &call.args {
                check_trigger_subterms(a, reads, seen)?;
            }
            Ok(())
        }
        P::Ext(ext) => match ext.trig_node() {
            TrigNode::Call(call) => {
                for a in &call.args {
                    check_trigger_subterms(a, reads, seen)?;
                }
                Ok(())
            }
            TrigNode::Read(base, _) if matches!(reads, Reads::Allowed) => {
                check_trigger_subterms(base, reads, seen)
            }
            TrigNode::Read(..) | TrigNode::OldCall(_) | TrigNode::NotMatchable => {
                Err(TypeError::TriggerBadSubterm)
            }
        },
        P::Unary(..)
        | P::Binary(..)
        | P::Ternary { .. }
        | P::LetIn { .. }
        | P::SeqLit(_)
        | P::SetLit(_)
        | P::MultisetLit(_)
        | P::SeqIndex(..)
        | P::MapLit(_)
        | P::MapIndex(..)
        | P::MapDomain(_)
        | P::MapRange(_) => Err(TypeError::TriggerBadSubterm),
    }
}

/// Reject calls to Viper functions with a precondition anywhere in an axiom —
/// Viper's one restriction on normal functions in axioms (a precondition-free
/// function is also heap-free, so no snapshot argument is needed downstream).
fn check_axiom_function_calls(
    exp: &TypedPureExp<typed::AxiomExt>,
    fns_with_precond: &HashSet<Spur>,
    interner: &Interner,
) -> Result<(), TypeError> {
    use PureExpKind as P;
    let check_call = |call: &Call<typed::AxiomExt>| -> Result<(), TypeError> {
        for arg in &call.args {
            check_axiom_function_calls(arg, fns_with_precond, interner)?;
        }
        Ok(())
    };
    match exp.exp.as_ref() {
        P::Ident(_) | P::Const(_) => Ok(()),
        P::Unary(_, e) | P::AdtDestructor(e, _) | P::AdtDiscriminator(e, _) => {
            check_axiom_function_calls(e, fns_with_precond, interner)
        }
        P::Binary(_, l, r) => {
            check_axiom_function_calls(l, fns_with_precond, interner)?;
            check_axiom_function_calls(r, fns_with_precond, interner)
        }
        P::Ternary { if_, then, else_ } => {
            check_axiom_function_calls(if_, fns_with_precond, interner)?;
            check_axiom_function_calls(then, fns_with_precond, interner)?;
            check_axiom_function_calls(else_, fns_with_precond, interner)
        }
        P::LetIn { value, exp, .. } => {
            check_axiom_function_calls(value, fns_with_precond, interner)?;
            check_axiom_function_calls(exp, fns_with_precond, interner)
        }
        P::DomainFunctionCall(call) | P::AdtConstructor(call) => check_call(call),
        P::SeqLit(elems) | P::SetLit(elems) | P::MultisetLit(elems) => elems
            .iter()
            .try_for_each(|e| check_axiom_function_calls(e, fns_with_precond, interner)),
        P::SeqIndex(base, op) => {
            check_axiom_function_calls(base, fns_with_precond, interner)?;
            op.operands()
                .into_iter()
                .try_for_each(|e| check_axiom_function_calls(e, fns_with_precond, interner))
        }
        P::MapLit(entries) => entries.iter().try_for_each(|(k, v)| {
            check_axiom_function_calls(k, fns_with_precond, interner)?;
            check_axiom_function_calls(v, fns_with_precond, interner)
        }),
        P::MapIndex(base, op) => {
            check_axiom_function_calls(base, fns_with_precond, interner)?;
            op.operands()
                .into_iter()
                .try_for_each(|e| check_axiom_function_calls(e, fns_with_precond, interner))
        }
        P::MapDomain(m) | P::MapRange(m) => {
            check_axiom_function_calls(m, fns_with_precond, interner)
        }
        P::Ext(typed::AxiomExt::FunctionCall(call)) => {
            if fns_with_precond.contains(&call.name.0) {
                return Err(TypeError::PreconditionedFunctionInAxiom(
                    interner.resolve(&call.name.0).to_string(),
                ));
            }
            check_call(call)
        }
        P::Ext(typed::AxiomExt::Forall(q)) => {
            for t in q.triggers.iter().flatten() {
                match t {
                    TriggerTerm::Exp(e) => {
                        check_axiom_function_calls(e, fns_with_precond, interner)?
                    }
                    // An axiom has no heap (`HAS_HEAP`), so no location.
                    TriggerTerm::Location(_) => unreachable!("location trigger in an axiom"),
                }
            }
            check_axiom_function_calls(&q.body, fns_with_precond, interner)
        }
    }
}

// ==========================================
// 12. Entry point
// ==========================================

/// Type-check `program`, consuming `interner` into the returned typed program
/// (every `Spur` it holds resolves through that interner).
/// Typecheck every declaration, returning what typechecked *and* what did not.
/// A failing declaration is dropped from the returned program and reported by
/// name; the rest is still lowered, so one unsupported method does not cost the
/// file its other members. [`typecheck_program`] is the all-or-nothing wrapper.
pub fn typecheck_program_reporting(
    program: &mut viper::Program,
    mut interner: Interner,
    globals: &Globals,
) -> (typed::Program, Vec<(String, TypeError)>) {
    let mut decls = Vec::new();
    let mut errors: Vec<(String, TypeError)> = Vec::new();

    // Silver's `wildcard` placement rules come first, and those of
    // `@helium.depth`: a declaration that breaks them is malformed, whatever
    // else typechecking would say about it.
    let mut misplaced: HashSet<usize> = HashSet::default();
    for (i, decl) in program.0.iter().enumerate() {
        let placed = wildcard::check_wildcard_usage(decl)
            .and_then(|()| Ok(annotations::check_depths(decl)?));
        if let Err(e) = placed {
            errors.push((decl_name(decl, &interner), e));
            misplaced.insert(i);
        }
    }

    // Domain functions/axioms are separate `DomainElement` decls; gather the
    // functions and axioms per owning domain so each `Domain` can carry them.
    let mut domain_fns: crate::dhash::HashMap<lasso::Spur, Vec<typed::DomainFunction>> =
        crate::dhash::HashMap::default();
    // Each domain's type parameters, so a function signature that mentions one
    // (`f1(x: T): Int`) lowers it to `Generic(T)` rather than an opaque domain.
    let domain_params: crate::dhash::HashMap<lasso::Spur, Vec<lasso::Spur>> = program
        .0
        .iter()
        .filter_map(|decl| match decl {
            viper::Declaration::Domain(d) => {
                Some((d.name.0.id(), d.params.iter().map(|p| p.0.id()).collect()))
            }
            _ => None,
        })
        .collect();
    for decl in &program.0 {
        if let viper::Declaration::DomainElement(de) = decl
            && let viper::DomainElementKind::Function(df) = &de.kind
        {
            let params = domain_params.get(&de.domain.id()).map_or(&[][..], |v| v);
            if let Err(e) = check_domain_function(df, params, globals, &interner) {
                errors.push((interner.resolve(&de.domain.id()).to_string(), e));
                continue;
            }
            domain_fns
                .entry(de.domain.id())
                .or_default()
                .push(domain_function_to_typed(df, params));
        }
    }

    // Viper functions with a precondition — barred from axioms.
    let fns_with_precond: HashSet<Spur> = program
        .0
        .iter()
        .filter_map(|decl| match decl {
            viper::Declaration::Function(f) if !f.contract.precondition.is_empty() => {
                Some(f.signature.name.0.id())
            }
            _ => None,
        })
        .collect();

    // Typecheck each axiom against its owning domain's params (in scope as
    // rigid types), then enforce the no-precondition restriction on any Viper
    // function it calls.
    let mut domain_axioms: crate::dhash::HashMap<lasso::Spur, Vec<typed::Axiom>> =
        crate::dhash::HashMap::default();
    for (i, decl) in program.0.iter_mut().enumerate() {
        if let viper::Declaration::DomainElement(de) = decl
            && let viper::DomainElementKind::Axiom(ax) = &mut de.kind
            && !misplaced.contains(&i)
        {
            let params = domain_params
                .get(&de.domain.id())
                .cloned()
                .unwrap_or_default();
            let env = LocalEnv::new(globals, &interner);
            let result = env.typecheck_axiom(&mut ax.exp.0, &params).and_then(|exp| {
                check_axiom_function_calls(&exp, &fns_with_precond, &interner)?;
                Ok(typed::Axiom {
                    name: ax.name.as_ref().map(|n| Ident(n.0.id())),
                    exp,
                })
            });
            match result {
                Ok(a) => domain_axioms.entry(de.domain.id()).or_default().push(a),
                Err(e) => errors.push((interner.resolve(&de.domain.id()).to_string(), e)),
            }
        }
    }

    for (i, decl) in program.0.iter_mut().enumerate() {
        if misplaced.contains(&i) {
            continue;
        }
        let result = match decl {
            viper::Declaration::Field(field) => {
                typecheck_field(field, globals, &interner).map(Some)
            }
            viper::Declaration::Predicate(pred) => {
                typecheck_predicate(pred, globals, &interner).map(Some)
            }
            viper::Declaration::Function(func) => {
                typecheck_function(func, globals, &interner).map(Some)
            }
            viper::Declaration::Method(method) => {
                typecheck_method(method, globals, &mut interner).map(Some)
            }
            viper::Declaration::Adt(adt) => typecheck_adt(adt, globals, &interner).map(Some),
            viper::Declaration::Domain(domain) => {
                let functions = domain_fns.remove(&domain.name.0.id()).unwrap_or_default();
                Ok(Some(typed::Declaration::Domain(typed::Domain {
                    name: Ident(domain.name.0.id()),
                    type_params: domain.params.iter().map(|p| Ident(p.0.id())).collect(),
                    functions,
                    axioms: domain_axioms
                        .remove(&domain.name.0.id())
                        .unwrap_or_default(),
                })))
            }
            _ => Ok(None),
        };

        match result {
            Ok(Some(d)) => decls.push(d),
            Ok(None) => {}
            Err(e) => errors.push((decl_name(decl, &interner), e)),
        }
    }

    let errors = errors
        .into_iter()
        .map(|(name, e)| (name, e.with_names(&interner)))
        .collect();
    (typed::Program { decls, interner }, errors)
}

/// The name a declaration is reported under, matching `viper::units::unit_name`
/// (a domain member is reported under its domain).
fn decl_name(decl: &viper::Declaration, interner: &Interner) -> String {
    let spur = match decl {
        viper::Declaration::Import(i) => return format!("import {}", i.path),
        viper::Declaration::Define(d) => d.name.0.id(),
        viper::Declaration::Domain(d) => d.name.0.id(),
        viper::Declaration::DomainElement(de) => de.domain.id(),
        viper::Declaration::Field(f) => f.0.idn.0.id(),
        viper::Declaration::Function(f) => f.signature.name.0.id(),
        viper::Declaration::Predicate(p) => p.signature.name.0.id(),
        viper::Declaration::Method(m) => m.signature.name.0.id(),
        viper::Declaration::Adt(a) => a.name.0.id(),
        viper::Declaration::AdtConstructor(c) => c.signature.name.0.id(),
    };
    interner.resolve(&spur).to_string()
}

/// All-or-nothing typechecking: the whole program, or every error it found.
/// Kept for callers that have no per-declaration reporting to do.
pub fn typecheck_program(
    program: &mut viper::Program,
    interner: Interner,
    globals: &Globals,
) -> Result<typed::Program, Vec<TypeError>> {
    let (typed, errors) = typecheck_program_reporting(program, interner, globals);
    if errors.is_empty() {
        Ok(typed)
    } else {
        Err(errors.into_iter().map(|(_, e)| e).collect())
    }
}

// ==========================================
// 13. Tests
// ==========================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::viper::{
        GlobalsCollector, IdentCollector, disambiguate, inline_macros, viper_parser,
        walk::AstWalkable,
    };

    fn run_pipeline(input: &str) -> Result<typed::Program, Vec<TypeError>> {
        let mut program = viper_parser::vpr_program(input).expect("parse failed");
        let mut ident_collector = IdentCollector::default();
        program.walk_mut(&mut ident_collector);
        let interner = ident_collector.finalize();
        let mut globals_collector = GlobalsCollector::new(&interner);
        program.walk(&mut globals_collector);
        let globals = globals_collector.finalize().expect("globals error");
        disambiguate(&mut program, &interner, &globals).expect("disambiguation failed");
        inline_macros(&mut program, &interner).expect("macro inline failed");
        typecheck_program(&mut program, interner, &globals)
    }

    #[test]
    fn axiom_ground_with_domain_function() {
        let program = run_pipeline(
            r#"
domain D { function size(): Int axiom sz { size() == 0 } }
"#,
        )
        .expect("expected Ok");
        let dom = program
            .decls
            .iter()
            .find_map(|d| match d {
                typed::Declaration::Domain(dom) => Some(dom),
                _ => None,
            })
            .expect("domain missing");
        assert_eq!(dom.axioms.len(), 1);
        assert_eq!(dom.axioms[0].exp.ty, Type::Bool);
    }

    #[test]
    fn axiom_generic_defaults_to_domain_param() {
        // `len(nil())` leaves the instantiation unconstrained; Silver's
        // `ground()` rule defaults it to the domain's own `T`.
        let program = run_pipeline(
            r#"
domain List[T] {
    function nil(): List[T]
    function len(xs: List[T]): Int
    axiom { len(nil()) == 0 }
}
"#,
        )
        .expect("expected Ok");
        let dom = program
            .decls
            .iter()
            .find_map(|d| match d {
                typed::Declaration::Domain(dom) => Some(dom),
                _ => None,
            })
            .expect("domain missing");
        assert_eq!(dom.axioms.len(), 1);
        // The inner `nil()` must have type `List[Generic(T)]`.
        let exp = &dom.axioms[0].exp;
        let PureExpKind::Binary(BinOp::Eq, l, _) = exp.exp.as_ref() else {
            panic!("expected ==, got {:?}", exp.exp);
        };
        let PureExpKind::DomainFunctionCall(call) = l.exp.as_ref() else {
            panic!("expected len call, got {:?}", l.exp);
        };
        let nil_ty = &call.args[0].ty;
        assert!(
            matches!(nil_ty, Type::Domain(_, args)
                if matches!(args.as_slice(), [Type::Generic(_)])),
            "expected List[Generic(T)], got {nil_ty:?}"
        );
    }

    #[test]
    fn axiom_normal_function_without_precond_ok() {
        let result = run_pipeline(
            r#"
function one(): Int ensures result == 1 { 1 }
domain D { axiom o { one() == 1 } }
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    #[test]
    fn axiom_function_with_precond_rejected() {
        let result = run_pipeline(
            r#"
function pos(x: Int): Int requires x > 0 { x }
domain D { axiom p { pos(1) == 1 } }
"#,
        );
        assert!(
            result.as_ref().is_err_and(|es| es
                .iter()
                .any(|e| matches!(e, TypeError::PreconditionedFunctionInAxiom(_)))),
            "expected PreconditionedFunctionInAxiom, got: {result:?}"
        );
    }

    #[test]
    fn axiom_field_access_rejected() {
        let result = run_pipeline(
            r#"
field f: Int
domain D { axiom a { null.f == 0 } }
"#,
        );
        assert!(
            result.as_ref().is_err_and(|es| es
                .iter()
                .any(|e| matches!(e, TypeError::FieldAccessInAxiom))),
            "expected FieldAccessInAxiom, got: {result:?}"
        );
    }

    #[test]
    fn axiom_forall_typechecks() {
        let result = run_pipeline(
            r#"
domain D { function f(i: Int): Bool  axiom q { forall x: Int :: {f(x)} f(x) } }
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    #[test]
    fn forall_without_trigger_rejected() {
        // Triggers are never inferred.
        let result = run_pipeline(
            r#"
domain D { function f(i: Int): Bool  axiom q { forall x: Int :: f(x) } }
"#,
        );
        assert!(
            result
                .as_ref()
                .is_err_and(|es| es.iter().any(|e| matches!(e, TypeError::MissingTrigger))),
            "expected MissingTrigger, got: {result:?}"
        );
    }

    #[test]
    fn trigger_must_be_an_application() {
        let result = run_pipeline(
            r#"
domain D { function f(i: Int): Bool  axiom q { forall x: Int :: {x == x} f(x) } }
"#,
        );
        assert!(
            result.as_ref().is_err_and(|es| es
                .iter()
                .any(|e| matches!(e, TypeError::TriggerNotAnApplication))),
            "expected TriggerNotAnApplication, got: {result:?}"
        );
    }

    #[test]
    fn old_call_triggers_keep_context_and_pattern_restrictions() {
        let check = |clause: &str, trigger: &str| {
            run_pipeline(&format!(
                "field f: Int
                 function g(i: Int): Int
                 function k(i: Int, j: Int): Int
                 method m(r: Ref) {clause} forall i: Int :: {{ {trigger} }} g(i) > 0"
            ))
            .unwrap_err()
        };
        assert!(matches!(
            check("requires", "old(g(i))").as_slice(),
            [TypeError::IllegalOldUsage]
        ));
        assert!(matches!(
            check("ensures", "old(g(0))").as_slice(),
            [TypeError::TriggerNotCovering(_)]
        ));
        for trigger in ["old(k(i, r.f))", "old(g(i + 1))", "g(old(g(i)))"] {
            assert!(matches!(
                check("ensures", trigger).as_slice(),
                [TypeError::TriggerBadSubterm]
            ));
        }
    }

    #[test]
    fn trigger_with_arithmetic_subterm_rejected() {
        // Interpreted operators cannot be e-matched, at any depth.
        let result = run_pipeline(
            r#"
domain D { function f(i: Int): Bool  axiom q { forall x: Int :: {f(x + 1)} f(x) } }
"#,
        );
        assert!(
            result
                .as_ref()
                .is_err_and(|es| es.iter().any(|e| matches!(e, TypeError::TriggerBadSubterm))),
            "expected TriggerBadSubterm, got: {result:?}"
        );
    }

    #[test]
    fn predicate_trigger_accepted_where_there_is_a_heap() {
        // In a function precondition (a quantified permission), a method
        // precondition (a pure `forall`) and a method statement.
        let result = run_pipeline(
            r#"
predicate P(x: Ref)
predicate Q(x: Ref, i: Int)
function f(s: Set[Ref]): Int
  requires forall x: Ref :: {P(x)} x in s ==> acc(P(x), wildcard)
method m(s: Set[Ref])
  requires forall x: Ref, i: Int :: {Q(x, i)} x in s ==> i == i
{ assert forall x: Ref :: {P(x)} {x in s} x in s ==> x == x }
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    #[test]
    fn predicate_trigger_rejected_in_axiom() {
        // An axiom has no heap, so no predicate instance to match.
        let result = run_pipeline(
            r#"
predicate P(x: Ref)
domain D { function h(x: Ref): Bool axiom a { forall x: Ref :: {P(x)} h(x) } }
"#,
        );
        assert!(
            result.as_ref().is_err_and(|es| es
                .iter()
                .any(|e| matches!(e, TypeError::PredicateInPureContext(_)))),
            "expected PredicateInPureContext, got: {result:?}"
        );
    }

    #[test]
    fn location_below_trigger_root() {
        // A predicate is no value, so it cannot be an argument. A field read
        // below the root stands for the read's value, which the verifier
        // resolves as it resolves the body's read of that location.
        let pred = run_pipeline(
            r#"
predicate P(x: Ref)
function g(b: Bool): Bool
method m(s: Set[Ref]) { assert forall x: Ref :: {g(P(x))} x in s ==> true }
"#,
        );
        assert!(
            pred.as_ref().is_err_and(|es| es
                .iter()
                .any(|e| matches!(e, TypeError::PredicateInPureContext(_)))),
            "expected PredicateInPureContext, got: {pred:?}"
        );
        let field = run_pipeline(
            r#"
field f: Int
function g(i: Int): Bool
method m(s: Set[Ref]) { assert forall x: Ref :: {g(x.f)} x in s ==> true }
"#,
        );
        assert!(
            field.is_ok(),
            "expected a field-read trigger argument, got: {field:?}"
        );
    }

    #[test]
    fn predicate_trigger_arguments_are_typed() {
        // `P(true)` does not fit `P(x: Ref)`; and the arguments must still
        // cover the binders.
        let ill_typed = run_pipeline(
            r#"
predicate P(x: Ref)
method m(s: Set[Ref]) { assert forall x: Ref :: {P(true)} x in s ==> true }
"#,
        );
        assert!(
            ill_typed.is_err(),
            "expected a type error, got: {ill_typed:?}"
        );
        let uncovering = run_pipeline(
            r#"
predicate P(x: Ref)
method m(s: Set[Ref], y: Ref) { assert forall x: Ref :: {P(y)} x in s ==> true }
"#,
        );
        assert!(
            uncovering.as_ref().is_err_and(|es| es
                .iter()
                .any(|e| matches!(e, TypeError::TriggerNotCovering(_)))),
            "expected TriggerNotCovering, got: {uncovering:?}"
        );
    }

    #[test]
    fn trigger_not_covering_all_binders_rejected() {
        // `f(x)` leaves `y` uninstantiated — and every group must cover, so an
        // alternative group that does cover is no excuse.
        let result = run_pipeline(
            r#"
domain D {
    function f(i: Int): Bool
    function g(i: Int, j: Int): Bool
    axiom q { forall x: Int, y: Int :: {g(x, y)}{f(x)} g(x, y) }
}
"#,
        );
        assert!(
            result.as_ref().is_err_and(|es| es
                .iter()
                .any(|e| matches!(e, TypeError::TriggerNotCovering(v) if v == "y"))),
            "expected TriggerNotCovering(y), got: {result:?}"
        );
    }

    #[test]
    fn nested_and_multi_term_triggers_typecheck() {
        let result = run_pipeline(
            r#"
domain D {
    function h(i: Int): Int
    function f(i: Int): Bool
    function g(i: Int): Bool
    axiom nested { forall x: Int :: {f(h(x))} f(h(x)) }
    axiom both { forall x: Int :: {f(x), g(x)} f(x) == g(x) }
    axiom alt { forall x: Int :: {f(x)}{g(x)} f(x) == g(x) }
}
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    #[test]
    fn axiom_exists_rejected() {
        let result = run_pipeline(
            r#"
domain D { axiom e { exists x: Int :: x == x } }
"#,
        );
        assert!(
            result
                .as_ref()
                .is_err_and(|es| es.iter().any(|e| matches!(e, TypeError::ExistsUnsupported))),
            "expected ExistsUnsupported, got: {result:?}"
        );
    }

    #[test]
    fn forall_typechecks_in_all_host_positions() {
        // v3: `forall` is a first-class term in contracts, predicate bodies,
        // and method statements — with captures of enclosing params/locals.
        let result = run_pipeline(
            r#"
domain D { function f(i: Int): Bool }
predicate P(i: Int) { i != 0 && forall x: Int :: {f(x)} f(x) == (i > 0) }
function g(i: Int): Int
    requires forall x: Int :: {f(x)} f(x)
    ensures forall x: Int :: {f(x)} f(x)
{ i }
method m(i: Int) returns (r: Int)
    requires forall x: Int :: {f(x)} f(x)
    ensures forall x: Int :: {f(x)} f(x)
{
    var l: Int := i
    inhale forall x: Int :: {f(x)} f(x) == (l > 0)
    assert forall x: Int :: {f(x)} f(x)
    exhale forall x: Int :: {f(x)} f(x)
    r := i
}
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    #[test]
    fn forall_body_allows_what_its_host_allows() {
        // Quantifier innards are typed with the host's extension: field reads,
        // `old` / `old[L]` and `result` are legal exactly where the host allows
        // them, including in a quantified permission and in a trigger (`x.f`).
        let ok = run_pipeline(
            r#"
field f: Int
function g(i: Int): Int ensures forall x: Int :: {h(x)} h(x) ==> result == i { i }
function h(x: Int): Bool
method m(r: Ref, s: Set[Ref])
    requires acc(r.f, write)
    requires forall x: Ref :: x in s ==> acc(x.f)
    ensures forall x: Int :: {h(x)} h(x) ==> old(r.f) == r.f
{
    inhale forall x: Int :: {h(x)} h(x) ? true : r.f == 0
    label L
    assert forall x: Ref :: {x.f} x in s ==> old[L](x.f) == x.f
}
"#,
        );
        assert!(ok.is_ok(), "expected Ok, got: {ok:?}");
    }

    #[test]
    fn forall_body_keeps_host_restrictions() {
        // A domain axiom's quantifier still cannot read the heap.
        let axiom = run_pipeline(
            r#"
field f: Int
domain D { function h(x: Ref): Bool axiom a { forall x: Ref :: {h(x)} h(x) ==> x.f == 0 } }
"#,
        );
        assert!(
            axiom.as_ref().is_err_and(|es| es
                .iter()
                .any(|e| matches!(e, TypeError::FieldAccessInAxiom))),
            "expected FieldAccessInAxiom, got: {axiom:?}"
        );

        // `old` is illegal in a precondition, quantified or not.
        let old = run_pipeline(
            r#"
method m(i: Int) requires forall x: Int :: old(i) == x { }
"#,
        );
        assert!(
            old.as_ref()
                .is_err_and(|es| es.iter().any(|e| matches!(e, TypeError::IllegalOldUsage))),
            "expected IllegalOldUsage, got: {old:?}"
        );

        // A labelled `old` is illegal in a postcondition, quantified or not.
        let labelled = run_pipeline(
            r#"
method m(i: Int) ensures forall x: Int :: old[L](i) == x { label L }
"#,
        );
        assert!(
            labelled.as_ref().is_err_and(|es| es
                .iter()
                .any(|e| matches!(e, TypeError::IllegalLabeledOldUsage))),
            "expected IllegalLabeledOldUsage, got: {labelled:?}"
        );

        // `result` is illegal outside a function postcondition.
        let res = run_pipeline(
            r#"
function g(i: Int): Int requires forall x: Int :: result == x { i }
"#,
        );
        assert!(
            res.as_ref().is_err_and(|es| es
                .iter()
                .any(|e| matches!(e, TypeError::IllegalResultUsage))),
            "expected IllegalResultUsage, got: {res:?}"
        );
    }

    #[test]
    fn axiom_rejects_result() {
        // Only a function postcondition binds `result`; a domain axiom, bare or
        // inside a `forall`, still rejects it.
        for axiom in ["result == 0", "forall x: Int :: {foo(x)} foo(x) == result"] {
            let res = run_pipeline(&format!(
                "domain D {{ function foo(x: Int): Int  axiom {{ {axiom} }} }}"
            ));
            assert!(
                res.as_ref().is_err_and(|es| es
                    .iter()
                    .any(|e| matches!(e, TypeError::IllegalResultUsage))),
                "expected IllegalResultUsage for `{axiom}`, got: {res:?}"
            );
        }
    }

    #[test]
    fn exists_rejected_in_method_body() {
        let result = run_pipeline(
            r#"
method m() { inhale exists x: Int :: x == 0 }
"#,
        );
        assert!(
            result
                .as_ref()
                .is_err_and(|es| es.iter().any(|e| matches!(e, TypeError::ExistsUnsupported))),
            "expected ExistsUnsupported, got: {result:?}"
        );
    }

    #[test]
    fn axiom_foreign_unconstrained_param_rejected() {
        // `emp()`'s `U` (from another domain) is never pinned inside `D`'s
        // axiom — an error, not a silent default.
        let result = run_pipeline(
            r#"
domain Box[U] { function emp(): Box[U] function full(b: Box[U]): Bool }
domain D { axiom b { full(emp()) } }
"#,
        );
        assert!(
            result.as_ref().is_err_and(|es| es
                .iter()
                .any(|e| matches!(e, TypeError::UnconstrainedTypeParamInAxiom(_)))),
            "expected UnconstrainedTypeParamInAxiom, got: {result:?}"
        );
    }

    #[test]
    fn adt_destructor_classified_and_typed() {
        // `l.head` is classified as a destructor (disambiguation succeeds) and
        // typed to the field's type (`Int`), so the function body type-checks.
        let result = run_pipeline(
            r#"
adt List { Cons(head: Int, tail: List) Nil() }
function f(l: List): Int { l.head }
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    #[test]
    fn generic_adt_constructor_infers_type_arg() {
        // `Some(3)` infers `Option[Int]`, matching the declared return type.
        let result = run_pipeline(
            r#"
adt Option[T] { Some(value: T) None() }
function f(): Option[Int] { Some(3) }
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    #[test]
    fn generic_adt_constructor_type_arg_mismatch_fails() {
        // `Some(3) : Option[Int]` cannot satisfy a declared `Option[Bool]`.
        let result = run_pipeline(
            r#"
adt Option[T] { Some(value: T) None() }
function f(): Option[Bool] { Some(3) }
"#,
        );
        assert!(result.is_err(), "expected type mismatch, got Ok");
    }

    #[test]
    fn generic_adt_none_infers_from_context() {
        // `None()` has no argument to pin `T`; the return type provides it.
        let result = run_pipeline(
            r#"
adt Option[T] { Some(value: T) None() }
function f(): Option[Int] { None() }
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    #[test]
    fn generic_adt_destructor_resolves_type_arg() {
        // `o.value` on `Option[Int]` resolves the generic field type `T` to Int.
        let result = run_pipeline(
            r#"
adt Option[T] { Some(value: T) None() }
function f(o: Option[Int]): Int { o.value }
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    #[test]
    fn generic_adt_destructor_type_arg_mismatch_fails() {
        // `o.value` on `Option[Bool]` is Bool, not the declared Int return.
        let result = run_pipeline(
            r#"
adt Option[T] { Some(value: T) None() }
function f(o: Option[Bool]): Int { o.value }
"#,
        );
        assert!(result.is_err(), "expected type mismatch, got Ok");
    }

    #[test]
    fn generic_adt_two_params_pinned_independently() {
        let result = run_pipeline(
            r#"
adt Pair[A, B] { mk(fst: A, snd: B) }
function f(): Pair[Int, Bool] { mk(1, true) }
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    #[test]
    fn domain_generic_signatures_are_genericized_and_calls_infer() {
        // A generic domain's function signatures must carry `Generic(T)` for a
        // type-parameter use (not an opaque `Domain(T, [])`), and calls in a
        // method body must infer the instantiation: `f2(2): U => Bool`,
        // `f1(g): Int` with `T` pinned by `g`'s type.
        let program = run_pipeline(
            r#"
domain Generic[T, U] {
    function f1(x: T): Int
    function f2(x: Int): U
}
domain Normal {
    function f3(x: Int): Int
}
method client() {
    var b: Bool := f2(2)
    var g: Generic[Ref, Ref]
    var i: Int := f1(g)
    var n: Normal
}
"#,
        )
        .expect("expected Ok");

        // The two-parameter domain's functions carry genericized signatures.
        let generic = program
            .decls
            .iter()
            .find_map(|d| match d {
                typed::Declaration::Domain(dom) if dom.type_params.len() == 2 => Some(dom),
                _ => None,
            })
            .expect("Generic domain missing");
        // f1(x: T): Int — generic param, concrete return.
        assert!(
            generic.functions.iter().any(|f| {
                matches!(f.params.as_slice(), [p] if matches!(p.ty, Type::Generic(_)))
                    && f.ret == Type::Int
            }),
            "f1 should be `Generic -> Int`, got {:?}",
            generic.functions
        );
        // f2(x: Int): U — concrete param, generic return.
        assert!(
            generic.functions.iter().any(|f| {
                matches!(f.params.as_slice(), [p] if p.ty == Type::Int)
                    && matches!(f.ret, Type::Generic(_))
            }),
            "f2 should be `Int -> Generic`, got {:?}",
            generic.functions
        );
    }

    #[test]
    fn generic_adt_two_params_swapped_fails() {
        let result = run_pipeline(
            r#"
adt Pair[A, B] { mk(fst: A, snd: B) }
function f(): Pair[Int, Bool] { mk(true, 1) }
"#,
        );
        assert!(result.is_err(), "expected type mismatch, got Ok");
    }

    #[test]
    fn adt_discriminator_on_adt_ok() {
        let result = run_pipeline(
            r#"
adt MyAdt { one() two() }
function h(x: MyAdt): Bool { x.istwo }
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    #[test]
    fn adt_discriminator_on_non_adt_base_fails() {
        // Soundness: the base must be the variant's ADT, not an arbitrary type.
        let result = run_pipeline(
            r#"
adt MyAdt { one() two() }
function g(n: Int): Bool { n.istwo }
"#,
        );
        assert!(result.is_err(), "expected type error for Int base, got Ok");
    }

    #[test]
    fn predicate_in_requires_desugars_to_acc() {
        let result = run_pipeline(
            r#"
predicate P(x: Ref)
method m(x: Ref)
  requires P(x)
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
        let prog = result.unwrap();
        let method = prog
            .decls
            .iter()
            .find_map(|d| {
                if let typed::Declaration::Method(m) = d {
                    Some(m)
                } else {
                    None
                }
            })
            .expect("method not found");
        let req = method.requires.as_ref().expect("requires missing");
        assert!(
            matches!(req.0.as_ref(), typed::SpatialExpKind::Acc(_, _)),
            "P(x) in requires should desugar to acc, got: {:?}",
            req.0
        );
    }

    #[test]
    fn forall_with_predicate_shorthand_is_quantified_permission() {
        // `P(x)` asserts `acc(P(x), write)`, so the `forall` is a QP.
        let qp = run_pipeline(
            r#"
predicate P(x: Ref)
method m(s: Set[Ref]) requires forall x: Ref :: x in s ==> P(x) { }
"#,
        );
        assert!(qp.is_ok(), "expected a quantified permission, got: {qp:?}");

        // The predicate an `unfolding` or `perm` names is a pure use: the
        // `forall` stays a pure fact.
        let pure = run_pipeline(
            r#"
field f: Int
predicate P(x: Ref) { acc(x.f) }
function g(x: Ref): Bool
method m(s: Set[Ref])
  requires forall x: Ref :: {g(x)} g(x) ==> (unfolding P(x) in x.f == 0)
{ assert forall x: Ref :: {g(x)} g(x) ==> perm(P(x)) == write }
"#,
        );
        assert!(pure.is_ok(), "expected pure facts, got: {pure:?}");
    }

    #[test]
    fn predicate_in_pure_function_body_is_error() {
        let result = run_pipeline(
            r#"
predicate P(x: Ref)
function f(x: Ref): Bool
{ P(x) }
"#,
        );
        assert!(
            result.as_ref().is_err_and(|errs| errs
                .iter()
                .any(|e| matches!(e, TypeError::PredicateInPureContext(_)))),
            "expected PredicateInPureContext error, got: {result:?}"
        );
    }

    #[test]
    fn result_in_function_body_is_error() {
        let result = run_pipeline(
            r#"
function f(x: Int): Int
{ result }
"#,
        );
        assert!(
            result.as_ref().is_err_and(|errs| errs
                .iter()
                .any(|e| matches!(e, TypeError::IllegalResultUsage))),
            "expected IllegalResultUsage, got: {result:?}"
        );
    }

    #[test]
    fn int_arithmetic_resolves_to_int() {
        let result = run_pipeline(
            r#"
function add(a: Int, b: Int): Int
{ a + b }
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    #[test]
    fn type_mismatch_in_arithmetic_is_error() {
        let result = run_pipeline(
            r#"
function bad(a: Int, b: Bool): Int
{ a + b }
"#,
        );
        // Rusttyc catches this as a constraint error (Bool cannot meet Numeric).
        assert!(
            result
                .as_ref()
                .is_err_and(|errs| errs.iter().any(|e| matches!(e, TypeError::Mismatch(..)))),
            "expected type constraint error, got: {result:?}"
        );
    }

    #[test]
    fn undefined_variable_is_error() {
        let result = run_pipeline(
            r#"
function f(x: Int): Int
{ y }
"#,
        );
        assert!(
            result.as_ref().is_err_and(|errs| errs
                .iter()
                .any(|e| matches!(e, TypeError::UndefinedVariable(_)))),
            "expected UndefinedVariable, got: {result:?}"
        );
    }

    #[test]
    fn result_in_function_ensures_is_ok() {
        let result = run_pipeline(
            r#"
function f(x: Int): Int
  ensures result == x
{ x }
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    #[test]
    fn labeled_old_in_function_ensures_is_error() {
        let result = run_pipeline(
            r#"
function f(x: Int): Int
  ensures old[lbl](result) == x
{ x }
"#,
        );
        assert!(
            result.as_ref().is_err_and(|errs| errs
                .iter()
                .any(|e| matches!(e, TypeError::IllegalLabeledOldUsage))),
            "expected IllegalLabeledOldUsage, got: {result:?}"
        );
    }

    #[test]
    fn labeled_old_in_method_ensures_is_error() {
        let result = run_pipeline(
            r#"
method m(x: Int) returns (r: Int)
  ensures old[lbl](r) == x
"#,
        );
        assert!(
            result.as_ref().is_err_and(|errs| errs
                .iter()
                .any(|e| matches!(e, TypeError::IllegalLabeledOldUsage))),
            "expected IllegalLabeledOldUsage, got: {result:?}"
        );
    }

    #[test]
    fn let_in_sibling_scopes_same_name_ok() {
        let result = run_pipeline(
            r#"
function f(x: Int): Int
{ (let a == (3) in a) + (let a == (3) in a) }
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    #[test]
    fn let_in_nested_same_name_is_error() {
        let result = run_pipeline(
            r#"
function f(x: Int): Int
{ let a == (3) in (let a == (3) in a) }
"#,
        );
        assert!(
            result
                .as_ref()
                .is_err_and(|errs| errs.iter().any(|e| matches!(e, TypeError::ShadowedName(_)))),
            "expected ShadowedName, got: {result:?}"
        );
    }

    #[test]
    fn unique_nullary_domain_function_is_ok() {
        let result = run_pipeline(
            r#"
domain Color {
  unique function red(): Color
  function other(): Color
}
"#,
        );
        let program = result.expect("unique nullary function must typecheck");
        let fns: Vec<bool> = program
            .decls
            .iter()
            .filter_map(|d| match d {
                typed::Declaration::Domain(d) => Some(d.functions.iter().map(|f| f.unique)),
                _ => None,
            })
            .flatten()
            .collect();
        assert_eq!(fns, [true, false], "the flag must survive typechecking");
    }

    #[test]
    fn unique_domain_function_with_params_is_error() {
        let result = run_pipeline(
            r#"
domain D {
  unique function u(x: Int): Int
}
"#,
        );
        assert!(
            result.as_ref().is_err_and(|errs| errs
                .iter()
                .any(|e| matches!(e, TypeError::UniqueFunctionWithParams(n) if n == "u"))),
            "expected UniqueFunctionWithParams, got: {result:?}"
        );
    }

    #[test]
    fn let_in_shadows_param_is_error() {
        let result = run_pipeline(
            r#"
function f(x: Int): Int
{ let x == (3) in x }
"#,
        );
        assert!(
            result
                .as_ref()
                .is_err_and(|errs| errs.iter().any(|e| matches!(e, TypeError::ShadowedName(_)))),
            "expected ShadowedName, got: {result:?}"
        );
    }

    #[test]
    fn expr_rhs_multi_lhs_is_error() {
        let result = run_pipeline(
            r#"
method test()
{
  var x: Int
  var y: Int
  x, y := 1
}
"#,
        );
        assert!(
            result
                .as_ref()
                .is_err_and(|errs| errs.iter().any(|e| matches!(
                    e,
                    TypeError::WrongReturnCount {
                        expected: 1,
                        found: 2
                    }
                ))),
            "expected WrongReturnCount, got: {result:?}"
        );
    }

    #[test]
    fn new_rhs_multi_lhs_is_error() {
        let result = run_pipeline(
            r#"
method test()
{
  var x: Ref
  var y: Ref
  x, y := new(*)
}
"#,
        );
        assert!(
            result
                .as_ref()
                .is_err_and(|errs| errs.iter().any(|e| matches!(
                    e,
                    TypeError::WrongReturnCount {
                        expected: 1,
                        found: 2
                    }
                ))),
            "expected WrongReturnCount, got: {result:?}"
        );
    }

    #[test]
    fn method_call_too_few_returns_is_error() {
        let result = run_pipeline(
            r#"
method m(x: Int) returns (r: Int)

method test(a: Int)
{
  var x: Int
  var y: Int
  x, y := m(a)
}
"#,
        );
        assert!(
            result
                .as_ref()
                .is_err_and(|errs| errs.iter().any(|e| matches!(
                    e,
                    TypeError::WrongReturnCount {
                        expected: 1,
                        found: 2
                    }
                ))),
            "expected WrongReturnCount, got: {result:?}"
        );
    }

    #[test]
    fn method_call_multi_return_correct_count_is_ok() {
        let result = run_pipeline(
            r#"
method m(x: Int) returns (r: Int, s: Int)

method test(a: Int)
{
  var x: Int
  var y: Int
  x, y := m(a)
}
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    #[test]
    fn ascription_pins_unconstrained_type_argument() {
        // Without ascription, `nil()`'s type argument is unconstrained.
        let result = run_pipeline(
            r#"
domain List[T] {
    function nil(): List[T]
    function len(xs: List[T]): Int
}
method client() { assert len(nil()) == 0 }
"#,
        );
        assert!(result.is_err(), "expected Err, got: {result:?}");

        // Ascribing the call pins the instantiation.
        let result = run_pipeline(
            r#"
domain List[T] {
    function nil(): List[T]
    function len(xs: List[T]): Int
}
method client() { assert len((nil(): List[Int])) == 0 }
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    // ---- Programs Silicon rejects at type checking ----

    /// Assert `input` fails typechecking with an error matching `pred`, and
    /// that the error counts as ill-typed input rather than unsupported.
    fn assert_rejected(input: &str, pred: impl Fn(&TypeError) -> bool) {
        let result = run_pipeline(input);
        let errs = result.as_ref().expect_err("expected a type error");
        assert!(
            errs.iter().any(|e| pred(e) && !e.is_unsupported()),
            "unexpected errors: {errs:?}"
        );
    }

    #[test]
    fn adt_constructor_argument_of_wrong_domain_rejected() {
        // tracing-core: an `s_Dyn` passed where the constructor wants `s_Param`.
        assert_rejected(
            r#"
domain s_Param {}
domain s_Dyn {}
adt s_Ref { s_Ref_cons(s_Ref_0: Ref, s_Ref_1: s_Param) }
function p_Dyn_snap(self: Ref): s_Dyn
method m(x: Ref) { var r: s_Ref := s_Ref_cons(x, p_Dyn_snap(x)) }
"#,
            |e| {
                matches!(e, TypeError::Mismatch(..))
                    && e.to_string() == "type mismatch: cannot unify `s_Dyn` and `s_Param`"
            },
        );
    }

    #[test]
    fn type_mismatch_names_viper_types() {
        for (src, msg) in [
            (
                "method m() { var p: Perm := 1/2; var i: Int := p }",
                "type mismatch: cannot unify `Perm` and `Int`",
            ),
            (
                "function f(b: Bool): Int { b + 1 }",
                "type mismatch: cannot unify `Bool` and a number (`Int` or `Perm`)",
            ),
            (
                "adt A[T] { A1(x: T) }\nmethod m(a: A[Int]) { var r: Ref := a }",
                "type mismatch: cannot unify `A[_]` and `Ref`",
            ),
        ] {
            let errs = run_pipeline(src).expect_err("expected a type error");
            assert!(
                errs.iter().any(|e| e.to_string() == msg),
                "{src}: expected `{msg}`, got {:?}",
                errs.iter().map(|e| e.to_string()).collect::<Vec<_>>()
            );
        }
    }

    #[test]
    fn undeclared_identifier_in_postcondition_disjunct_rejected() {
        // zerocopy: an impl generic no `let` binds, in one disjunct of a
        // bodyless function's postcondition. It is not a fresh constant.
        assert_rejected(
            r#"
domain Type {
    function s_Option_type(t: Type): Type
    function s_FnPtr_type(): Type
}
function Sized_impl(t: Type): Bool
function TryFromBytes_impl(Self$0_trait: Type): Bool
  ensures result ==
    ((let O$0_impl == (Self$0_trait) in Sized_impl(O$0_impl)) ||
     Self$0_trait == s_Option_type(s_FnPtr_type()) && Sized_impl(M$0_impl))
"#,
            |e| matches!(e, TypeError::UndefinedVariable(n) if n == "M$0_impl"),
        );
    }

    #[test]
    fn undeclared_type_rejected() {
        for decl in [
            "field f: Foo",
            "function f(x: Foo): Int",
            "function f(): Foo",
            "predicate p(x: Foo)",
            "method m(x: Foo)",
            "method m() returns (r: Foo)",
            "method m() { var x: Foo }",
            "adt A { A1(a: Foo) }",
            "domain D { function d(x: Foo): Int }",
            "function h(x: Int): Bool\nmethod m() { inhale forall x: Foo :: { h(1) } h(1) }",
            // A type parameter is not in scope outside its ADT.
            "adt A[T] { A1(a: T) }\nmethod m(x: T)",
            // Names of other kinds are not types.
            "adt A { Foo(a: Int) }\nmethod m(x: Foo)",
        ] {
            let result = run_pipeline(decl);
            assert!(
                result
                    .as_ref()
                    .is_err_and(|errs| errs.iter().any(|e| matches!(
                        e,
                        TypeError::UndeclaredType(n) if n == "Foo" || n == "T"
                    ))),
                "{decl}: expected an undeclared type, got {result:?}"
            );
        }
    }

    #[test]
    fn wrong_type_argument_count_rejected() {
        for decl in [
            "domain D {}\nmethod m(x: D[Int])",
            "adt A { A1(a: Int) }\nmethod m(x: A[Int])",
            "adt A[T] { A1(a: T) }\nmethod m(x: A)",
        ] {
            assert_rejected(decl, |e| matches!(e, TypeError::WrongTypeArgCount { .. }));
        }
    }

    #[test]
    fn seq_with_wrong_type_argument_count_rejected() {
        for decl in ["method m(x: Seq)", "method m(x: Seq[Int, Int])"] {
            assert_rejected(
                decl,
                |e| matches!(e, TypeError::WrongTypeArgCount { name, expected: 1, .. } if name == "Seq"),
            );
        }
    }

    #[test]
    fn uninferable_empty_seq_rejected() {
        assert_rejected("method m() { assert |Seq()| == 0 }", |e| {
            matches!(e, TypeError::CannotInferType)
        });
    }

    #[test]
    fn set_with_wrong_type_argument_count_rejected() {
        for decl in ["method m(x: Set)", "method m(x: Set[Int, Int])"] {
            assert_rejected(
                decl,
                |e| matches!(e, TypeError::WrongTypeArgCount { name, expected: 1, .. } if name == "Set"),
            );
        }
    }

    #[test]
    fn uninferable_empty_set_rejected() {
        assert_rejected("method m() { assert |Set()| == 0 }", |e| {
            matches!(e, TypeError::CannotInferType)
        });
    }

    /// `|c|` and `x in c` take either collection; the set operators take sets
    /// only, of one element type.
    #[test]
    fn set_operations_accepted() {
        let result = run_pipeline(
            r#"
method m(s: Set[Int], q: Seq[Int], x: Int, b: Bool) returns (r: Set[Int])
{
  r := (s union Set(x)) intersection (s setminus Set[Int]())
  assert |s| >= 0 && |q| >= 0
  assert (x in s) == (x in q)
  assert s subset r || b
  var n: Set[Set[Bool]] := Set(Set(b), Set())
}
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    #[test]
    fn set_operator_on_sequences_rejected() {
        for exp in [
            "q union q",
            "q intersection q",
            "q setminus q",
            "q subset q",
            "s union q",
        ] {
            let src = format!("method m(s: Set[Int], q: Seq[Int]) {{ assert |{exp}| >= 0 }}");
            let ok = run_pipeline(&src);
            assert!(ok.is_err(), "`{exp}` must not typecheck");
            assert_rejected(&src, |e| matches!(e, TypeError::Mismatch(..)));
        }
    }

    #[test]
    fn set_element_type_mismatch_rejected() {
        for src in [
            "method m(s: Set[Int]) { assert true in s }",
            "method m(s: Set[Int]) { assert s subset Set(true) }",
            "method m(s: Set[Int]) { assert Set(1, true) == s }",
            "method m() { assert |5| == 1 }",
        ] {
            assert_rejected(src, |e| matches!(e, TypeError::Mismatch(..)));
        }
    }

    #[test]
    fn map_with_wrong_type_argument_count_rejected() {
        assert_rejected(
            "method m(x: Map[Int])",
            |e| matches!(e, TypeError::WrongTypeArgCount { name, expected: 2, .. } if name == "Map"),
        );
    }

    #[test]
    fn uninferable_empty_map_rejected() {
        assert_rejected("method m() { assert |Map()| == 0 }", |e| {
            matches!(e, TypeError::CannotInferType)
        });
    }

    /// `m[k]` is a map lookup or a sequence index by the type of `m`, decided
    /// only once inference is done: the key and value types come from the
    /// map, the index type from the sequence. Each expression has exactly the
    /// written type, and not another one.
    #[test]
    fn index_resolves_to_lookup_or_seq_index() {
        let params = "a: Map[Int, Bool], mm: Map[Int, Map[Int, Bool]], q: Seq[Ref], r: Int";
        for (exp, ty, wrong) in [
            ("a[r]", "Bool", "Int"),
            ("a[r := true]", "Map[Int, Bool]", "Seq[Bool]"),
            ("q[0]", "Ref", "Int"),
            ("q[0 := null]", "Seq[Ref]", "Map[Int, Ref]"),
            ("domain(a)", "Set[Int]", "Set[Bool]"),
            ("range(a)", "Set[Bool]", "Set[Int]"),
            ("Map(r := true)", "Map[Int, Bool]", "Map[Bool, Int]"),
            ("Map[Int, Bool]()", "Map[Int, Bool]", "Map[Int, Int]"),
            // A map of maps, indexed twice.
            ("mm[r][r]", "Bool", "Int"),
            // A literal indexed directly.
            ("Map(1 := q)[r]", "Seq[Ref]", "Ref"),
        ] {
            let src = |t: &str| format!("method m({params}) {{ var x: {t} := {exp} }}");
            let ok = run_pipeline(&src(ty));
            assert!(ok.is_ok(), "`{exp}`: {ty}: {ok:?}");
            assert_rejected(&src(wrong), |e| matches!(e, TypeError::Mismatch(..)));
        }
    }

    /// The map operations, and the overloaded ones on a map: `|m|`, `k in m`,
    /// `==`, a literal whose types come from the context.
    #[test]
    fn map_operations_accepted() {
        let result = run_pipeline(
            r#"
method m(a: Map[Ref, Int], k: Ref, b: Bool) returns (r: Map[Ref, Int])
  requires k in a
{
  r := a[k := a[k] + 1]
  assert |a| >= 0 && (k in r)
  assert domain(a) subset domain(r)
  assert a[k] in range(a) || b
  var e: Map[Ref, Set[Int]] := Map()
  var lit: Map[Int, Bool] := Map(1 := b, 2 := !b)
  assert a == r || a != r
}
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    #[test]
    fn map_type_mismatch_rejected() {
        for src in [
            // A key of the wrong type, in a lookup, an update, `in` and a literal.
            "method m(a: Map[Int, Bool]) { assert a[true] }",
            "method m(a: Map[Int, Bool]) { assert a[true := true] == a }",
            "method m(a: Map[Int, Bool]) { assert true in a }",
            "method m(a: Map[Int, Bool]) { assert Map(1 := true, false := true) == a }",
            // A value of the wrong type.
            "method m(a: Map[Int, Bool]) { assert a[1 := 2] == a }",
            "method m(a: Map[Int, Bool]) { assert a[1] == 2 }",
            // `domain` is a set of keys, `range` of values.
            "method m(a: Map[Int, Bool]) { assert true in domain(a) }",
            "method m(a: Map[Int, Bool]) { assert 1 in range(a) }",
            // Neither applies to a sequence, a set or a multiset.
            "method m(q: Seq[Int]) { assert 1 in domain(q) }",
            "method m(s: Set[Int]) { assert 1 in range(s) }",
            // A set has no index; a map has no take, drop or slice.
            "method m(s: Set[Int]) { assert s[0] == 0 }",
            "method m(a: Map[Int, Int]) { assert a[..1] == a }",
            "method m(a: Map[Int, Int]) { assert a[1..] == a }",
            // A map is not a sequence, a set or a multiset.
            "method m(a: Map[Int, Int]) { assert a ++ a == a }",
            "method m(a: Map[Int, Int]) { assert a union a == a }",
        ] {
            assert_rejected(src, |e| matches!(e, TypeError::Mismatch(..)));
        }
    }

    #[test]
    fn multiset_with_wrong_type_argument_count_rejected() {
        for decl in ["method m(x: Multiset)", "method m(x: Multiset[Int, Int])"] {
            assert_rejected(
                decl,
                |e| matches!(e, TypeError::WrongTypeArgCount { name, expected: 1, .. } if name == "Multiset"),
            );
        }
    }

    #[test]
    fn uninferable_empty_multiset_rejected() {
        assert_rejected("method m() { assert |Multiset()| == 0 }", |e| {
            matches!(e, TypeError::CannotInferType)
        });
    }

    /// The multiset operations, and the ones it shares with sets and the other
    /// collections: `|m|`, `x in m` (a count), the set operators, `==`, and a
    /// literal whose type comes from the context.
    #[test]
    fn multiset_operations_accepted() {
        let result = run_pipeline(
            r#"
method m(a: Multiset[Int], x: Int, b: Bool) returns (r: Multiset[Int])
  requires (x in a) > 0
{
  r := (a union Multiset(x)) intersection (a setminus Multiset[Int]())
  assert |a| >= 0 && (x in r) + 1 >= 1
  assert a subset r || b
  var e: Multiset[Set[Ref]] := Multiset()
  var n: Multiset[Multiset[Bool]] := Multiset(Multiset(b, b), Multiset())
  assert a == r || a != r
}
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    /// `x in c` is an `Int` count on a multiset and a `Bool` on every other
    /// collection, decided only once inference is done. Each expression has
    /// exactly the written type, and not another one.
    #[test]
    fn membership_is_a_count_on_a_multiset_only() {
        let params = "ms: Multiset[Ref], s: Set[Ref], q: Seq[Ref], a: Map[Ref, Int], r: Ref";
        for (exp, ty, wrong) in [
            ("r in ms", "Int", "Bool"),
            ("r in s", "Bool", "Int"),
            ("r in q", "Bool", "Int"),
            ("r in a", "Bool", "Int"),
            ("r in Multiset(r, r)", "Int", "Bool"),
            ("r in Set(r)", "Bool", "Int"),
            ("ms union ms", "Multiset[Ref]", "Set[Ref]"),
            ("s union s", "Set[Ref]", "Multiset[Ref]"),
            ("ms subset ms", "Bool", "Int"),
            ("Multiset(r)", "Multiset[Ref]", "Set[Ref]"),
            ("Multiset[Int]()", "Multiset[Int]", "Multiset[Ref]"),
            // A multiset of multisets, tested twice.
            (
                "(Multiset(ms) union Multiset(ms)) intersection Multiset(ms)",
                "Multiset[Multiset[Ref]]",
                "Multiset[Ref]",
            ),
        ] {
            let src = |t: &str| format!("method m({params}) {{ var x: {t} := {exp} }}");
            let ok = run_pipeline(&src(ty));
            assert!(ok.is_ok(), "`{exp}`: {ty}: {ok:?}");
            assert_rejected(&src(wrong), |e| matches!(e, TypeError::Mismatch(..)));
        }
    }

    #[test]
    fn multiset_type_mismatch_rejected() {
        for src in [
            // `x in m` is a count, not a condition.
            "method m(a: Multiset[Int]) { assert 1 in a }",
            "method m(a: Multiset[Int]) { assert (1 in a) && true }",
            // An element of the wrong type, in `in`, a literal and an operator.
            "method m(a: Multiset[Int]) { assert (true in a) == 0 }",
            "method m(a: Multiset[Int]) { assert Multiset(1, true) == a }",
            "method m(a: Multiset[Int]) { assert a subset Multiset(true) }",
            // A set and a multiset do not mix.
            "method m(a: Multiset[Int], s: Set[Int]) { assert a union s == a }",
            "method m(a: Multiset[Int], s: Set[Int]) { assert s subset a }",
            "method m(a: Multiset[Int], s: Set[Int]) { assert a == s }",
            // A multiset has no index, no concatenation, no domain.
            "method m(a: Multiset[Int]) { assert a[0] == 0 }",
            "method m(a: Multiset[Int]) { assert a ++ a == a }",
            "method m(a: Multiset[Int]) { assert 1 in domain(a) }",
            // The set operators take no sequence or map.
            "method m(q: Seq[Int]) { assert q union q == q }",
        ] {
            assert_rejected(src, |e| matches!(e, TypeError::Mismatch(..)));
        }
    }

    /// The multiset terms Silicon accepts in a trigger are accepted here too.
    #[test]
    fn multiset_triggers_accepted() {
        let result = run_pipeline(
            r#"
domain D {
  function f(m: Multiset[Int]): Bool
  axiom count { forall m: Multiset[Int], x: Int :: { x in m } f(m) }
  axiom card { forall m: Multiset[Int] :: { |m| } f(m) }
  axiom unions { forall m: Multiset[Int], n: Multiset[Int] :: { m union n } f(m) }
  axiom inter { forall m: Multiset[Int], n: Multiset[Int] :: { m intersection n } f(m) }
  axiom diff { forall m: Multiset[Int], n: Multiset[Int] :: { m setminus n } f(m) }
  axiom sub { forall m: Multiset[Int], n: Multiset[Int] :: { m subset n } f(m) }
  axiom lit { forall x: Int :: { Multiset(x) } f(Multiset(x)) }
}
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    /// The map terms Silicon accepts in a trigger are accepted here too.
    #[test]
    fn map_triggers_accepted() {
        let result = run_pipeline(
            r#"
domain D {
  function f(m: Map[Int, Int]): Bool
  axiom look { forall m: Map[Int, Int], k: Int :: { m[k] } f(m) }
  axiom upd { forall m: Map[Int, Int], k: Int, v: Int :: { m[k := v] } f(m) }
  axiom dom { forall m: Map[Int, Int] :: { domain(m) } f(m) }
  axiom ran { forall m: Map[Int, Int] :: { range(m) } f(m) }
  axiom card { forall m: Map[Int, Int] :: { |m| } f(m) }
  axiom mem { forall m: Map[Int, Int], k: Int :: { k in m } f(m) }
}
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    #[test]
    fn declared_types_accepted() {
        let result = run_pipeline(
            r#"
domain D {}
adt A[T] { A1(a: T, d: D) }
field f: A[Int]
method m(x: A[A[Bool]], p: Perm) returns (r: D)
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    #[test]
    fn assignment_to_method_parameter_rejected() {
        for body in [
            "x := 1",
            "x := n()",
            "var y: Int; y, x := n2()",
            "while (x > 0) { x := x - 1 }",
        ] {
            let src = format!(
                "method n() returns (a: Int)\n\
                 method n2() returns (a: Int, b: Int)\n\
                 method m(x: Int) returns (r: Int) {{ r := 0; {body} }}"
            );
            assert_rejected(
                &src,
                |e| matches!(e, TypeError::NotAssignable(n) if n == "x"),
            );
        }
    }

    #[test]
    fn duplicate_call_targets_rejected() {
        assert_rejected(
            r#"
method n() returns (a: Int, b: Int)
method m() { var x: Int; x, x := n() }
"#,
            |e| matches!(e, TypeError::DuplicateTarget(n) if n == "x"),
        );
    }

    #[test]
    fn label_name_clashes_rejected() {
        for src in [
            "method m() { label l; label l }",
            "method m() { label l; while (true) { label l } }",
            "function f(): Int\nmethod m() { label f }",
        ] {
            assert_rejected(src, |e| matches!(e, TypeError::ShadowedName(_)));
        }
        // Labels are per method.
        let result = run_pipeline("method m() { label l }\nmethod n() { label l }");
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    #[test]
    fn binder_shadowing_rejected() {
        for src in [
            // A quantifier binder shadowing a local, a global, an enclosing
            // binder, or a sibling.
            "function h(x: Int): Bool\nmethod m(x: Int) { inhale forall x: Int :: { h(x) } h(x) }",
            "function h(x: Int): Bool\nmethod m() { inhale forall h: Int :: { h(h) } true }",
            "function h(x: Int): Bool\nmethod m() { inhale forall x: Int :: { h(x) } (forall x: Int :: { h(x) } h(x)) }",
            "function h(x: Int): Bool\nmethod m() { inhale forall x: Int, x: Int :: { h(x) } h(x) }",
            "domain D { function d(x: Int): Bool  axiom { forall d: Int :: { d(d) } d(d) } }",
            // A `let` binder shadowing a global.
            "function f(): Int\nmethod m() { assert (let f == (1) in f) == 1 }",
            // Duplicate domain-function parameters.
            "domain D { function d(x: Int, x: Int): Int }",
        ] {
            assert_rejected(src, |e| matches!(e, TypeError::ShadowedName(_)));
        }
    }

    #[test]
    fn shared_adt_field_resolves_through_receiver_type() {
        // Legal Viper: two ADTs may declare `f`; each `e.f` is the receiver's.
        let result = run_pipeline(
            r#"
adt A { A1(f: Int) }
adt B { B1(f: Int) }
function g(a: A): Int { a.f }
function h(b: B): Int { b.f }
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");

        // Receivers of every kind: let binder, quantifier binder, call result,
        // and a chain whose inner receiver is itself shared (`a.f.f`, resolved
        // in a second round).
        let result = run_pipeline(
            r#"
adt A { A1(f: B) }
adt B { B1(f: Int) }
function k(): B
function chain(a: A): Int { a.f.f }
method m() {
  assert (let x == (k()) in x.f) == k().f
  inhale forall b: B :: { b.f } b.f == 0
}
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    #[test]
    fn shared_adt_field_gets_receivers_field_type() {
        let program = run_pipeline(
            r#"
adt A { A1(f: Int) }
adt B { B1(f: Bool) }
function h(b: B): Bool { b.f }
"#,
        )
        .expect("B's `f` is a Bool");
        let Some(typed::Declaration::Function(h)) = program.decls.iter().find(|d| {
            matches!(d, typed::Declaration::Function(f) if program.interner.resolve(&f.name.0) == "h")
        }) else {
            panic!("no function h");
        };
        let body = h.body.as_ref().expect("h has a body");
        assert!(matches!(*body.exp, PureExpKind::AdtDestructor(..)));
        assert_eq!(body.ty, Type::Bool);

        // So reading it as an Int is a type error, naming both types.
        assert_rejected(
            "adt A { A1(f: Int) }\nadt B { B1(f: Bool) }\nfunction h(b: B): Int { b.f }",
            |e| {
                let msg = e.to_string();
                matches!(e, TypeError::Mismatch(..))
                    && msg.contains("`Bool`")
                    && msg.contains("`Int`")
            },
        );
    }

    #[test]
    fn shared_adt_field_on_undetermined_receiver_is_ambiguous() {
        // Silicon: "found incompatible receiver type `T#2` when destructing
        // adt field `f`".
        assert_rejected(
            r#"
adt P[T] { P1(p: T) P0() }
adt A { A1(f: Int) }
adt B { B1(f: Int) }
method m() { assume P0().p.f == 0 }
"#,
            |e| matches!(e, TypeError::AmbiguousAdtField(n) if n == "f"),
        );
    }

    #[test]
    fn block_local_not_visible_after_block() {
        for body in [
            "if (b) { var x: Int := 1 } assert x == 1",
            "while (b) { var x: Int := 1 } assert x == 1",
            "{ var x: Int := 1 } assert x == 1",
        ] {
            let src = format!("method m(b: Bool) {{ {body} }}");
            assert_rejected(
                &src,
                |e| matches!(e, TypeError::UndefinedVariable(n) if n == "x"),
            );
        }
        // Still visible inside its block, nested blocks included.
        let result =
            run_pipeline("method m(b: Bool) { if (b) { var x: Int := 1; if (b) { x := 2 } } }");
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
        // Silicon also rejects reusing the name in the enclosing block.
        assert_rejected(
            "method m(b: Bool) { if (b) { var x: Int } var x: Int }",
            |e| matches!(e, TypeError::ShadowedName(n) if n == "x"),
        );
    }

    #[test]
    fn binders_may_reuse_sibling_and_adt_field_names() {
        let result = run_pipeline(
            r#"
adt A { A1(f: Int) }
function h(x: Int): Bool
method m(a: A) {
  inhale (forall x: Int :: { h(x) } h(x)) && (forall x: Int :: { h(x) } h(x))
  inhale forall f: Int :: { h(f) } h(f)
  var y: Int := let f == (a.f) in f
}
"#,
        );
        assert!(result.is_ok(), "expected Ok, got: {result:?}");
    }

    /// Silver's `wildcard` placement rules (`Consistency.scala`): each source is
    /// paired with the error Silver reports, or `None` where it accepts.
    #[test]
    fn wildcard_placement_mirrors_silver() {
        const PRELUDE: &str =
            "field f: Int\npredicate P(x: Ref) { acc(x.f) }\nfunction g(p: Perm): Ref\n";
        let compound = Some("compound");
        let outside = Some("outside");
        let cases: &[(&str, Option<&str>)] = &[
            // The bare amount is fine everywhere.
            ("method m(x: Ref) { exhale acc(x.f, wildcard) }", None),
            ("method m(x: Ref) { unfold acc(P(x), wildcard) }", None),
            ("predicate Q(x: Ref) { acc(x.f, wildcard) }", None),
            (
                "method m(s: Set[Ref]) { exhale forall x: Ref :: { x.f } x in s ==> acc(x.f, wildcard) }",
                None,
            ),
            // Rule B: a compound amount outside a function.
            (
                "method m(s: Set[Ref], b: Bool) { exhale forall x: Ref :: { x.f } x in s ==> acc(x.f, b ? wildcard : none) }",
                compound,
            ),
            (
                "method m(s: Set[Ref]) { exhale forall x: Ref :: { x.f } x in s ==> acc(x.f, wildcard + 1/2) }",
                compound,
            ),
            (
                "method m(x: Ref) requires acc(x.f, 1/2 * wildcard)",
                compound,
            ),
            ("predicate Q(x: Ref) { acc(x.f, wildcard - 1/2) }", compound),
            (
                "method m(x: Ref) { unfold acc(P(x), wildcard / 2) }",
                compound,
            ),
            // ...which Silver skips in a function (silver#816).
            (
                "function h(x: Ref, b: Bool): Int requires acc(x.f, b ? wildcard : none) { 0 }",
                None,
            ),
            (
                "function h(x: Ref): Int requires acc(P(x), wildcard) { unfolding acc(P(x), wildcard + 1/2) in 0 }",
                None,
            ),
            // Rule A: outside every access predicate, in any declaration.
            (
                "method m(x: Ref) requires acc(x.f) { assert perm(x.f) >= wildcard }",
                outside,
            ),
            ("method m() { assert wildcard > none }", outside),
            ("method m() { var p: Perm := wildcard }", outside),
            ("function h(): Perm { wildcard }", outside),
            (
                "method m(x: Ref) { assert perm(P(g(wildcard))) == none }",
                outside,
            ),
            // Inside an access predicate but outside its amount: Silver accepts.
            ("method m() requires acc(g(wildcard).f, 1/2)", None),
        ];
        for (src, want) in cases {
            let res = run_pipeline(&format!("{PRELUDE}{src}"));
            let got = match &res {
                Err(es)
                    if es
                        .iter()
                        .any(|e| matches!(e, TypeError::WildcardInCompoundPermission)) =>
                {
                    compound
                }
                Err(es)
                    if es
                        .iter()
                        .any(|e| matches!(e, TypeError::WildcardOutsideAccessPredicate)) =>
                {
                    outside
                }
                Err(es) => panic!("{src}: unexpected errors {es:?}"),
                Ok(_) => None,
            };
            assert_eq!(&got, want, "{src}");
        }
    }
}
