use rusttyc::TcErr;

use super::lattice::{TcTypeErr, ViperTcType};
use crate::viper::interner::Interner;
use crate::viper::typed::{BuiltinCollection, Type};

#[derive(Debug, Clone)]
pub enum TypeError {
    UndefinedVariable(String),
    PredicateInPureContext(String),
    PermissionInPureContext,
    /// A `perm` in a method's contract or an invariant outside of a pair `[A, B]`. Silver
    /// rejects it except in the invariant of a `label`, where it forgets to check it. It is
    /// an error in the input for all of them.
    PermissionOutsidePair,
    WrongArgCount {
        name: String,
        expected: usize,
        found: usize,
    },
    IllegalOldUsage,
    IllegalLabeledOldUsage,
    IllegalResultUsage,
    UndefinedLabel(String),
    ShadowedName(String),
    /// A `unique` domain function with parameters. Viper admits only nullary
    /// unique functions: distinctness is stated between constants.
    UniqueFunctionWithParams(String),
    WrongReturnCount {
        expected: usize,
        found: usize,
    },
    /// A `Generic` type parameter occurred outside a scope that binds it.
    UnboundTypeParam(String),
    /// A type name that is no declared domain, ADT or type parameter in scope.
    UndeclaredType(String),
    /// A domain or ADT type applied to the wrong number of type arguments.
    WrongTypeArgCount {
        name: String,
        expected: usize,
        found: usize,
    },
    /// An assignment to a method parameter (only locals and return
    /// variables are assignable).
    NotAssignable(String),
    /// The same variable twice among a method call's targets.
    DuplicateTarget(String),
    /// `e.f` where several ADTs declare `f` and `e`'s type is not known to
    /// be one of them.
    AmbiguousAdtField(String),
    /// A Viper construct this verifier does not implement. Carries the
    /// construct's name as it is written in the source (`magic wand `--*``,
    /// `Seq`, `package`, ...). Kept apart from the genuine type errors so a
    /// caller can tell "we do not support this" from "this program is
    /// ill-typed" — see [`TypeError::is_unsupported`].
    Unsupported(&'static str),
    /// An annotation Helium gives a meaning to, misused on an expression. Per
    /// declaration this is reported before lowering
    /// ([`annotations::check_depths`]).
    ///
    /// [`annotations::check_depths`]: crate::viper::annotations::check_depths
    Annotation(crate::viper::annotations::AnnotationError),
    /// A quantifier with no trigger group (or an empty one). Triggers are never
    /// inferred — every quantifier must state how it is instantiated.
    MissingTrigger,
    /// A trigger term whose root is not an application (a function, domain
    /// function, ADT constructor/destructor/discriminator call).
    TriggerNotAnApplication,
    /// A subterm of a trigger that is neither a variable, a literal, nor a
    /// nested application — interpreted operators (`+`, `!`, `?:`, `let`) and
    /// nested quantifiers cannot be matched on.
    TriggerBadSubterm,
    /// A trigger group that does not mention every bound variable: matching it
    /// would leave a binder uninstantiated. Names the missing variable.
    TriggerNotCovering(String),
    /// A field dereference in a domain axiom.
    FieldAccessInAxiom,
    /// An `unfolding` expression in a domain axiom.
    UnfoldingInAxiom,
    /// `fold` / `unfold` / `unfolding` naming a bodyless (abstract) predicate.
    /// An abstract predicate is a bare location with no body to exchange for.
    AbstractPredicateNotFoldable(String),
    /// An axiom calls a Viper `function` that has a precondition.
    PreconditionedFunctionInAxiom(String),
    /// A call in an axiom left a type parameter of a *foreign* domain's
    /// function unconstrained (an enclosing-domain parameter would default to
    /// itself, Silver's `ground()` rule).
    UnconstrainedTypeParamInAxiom(String),
    /// A `wildcard` outside every access predicate (`perm(x.f) >= wildcard`).
    /// Silver's "\"wildcard\" can only be used in accessibility predicates".
    WildcardOutsideAccessPredicate,
    /// An access predicate amount that contains a `wildcard` but is not the bare
    /// `wildcard` (`acc(x.f, b ? wildcard : none)`), outside a function. Silver's
    /// "Wildcard occurs inside compound expression".
    WildcardInCompoundPermission,
    Tc(TcErr<ViperTcType>),
    /// A solver mismatch ([`TcTypeErr::Mismatch`]) with both types spelled as
    /// Viper types, made by [`TypeError::with_names`].
    Mismatch(String, String),
    /// Nothing constrains an expression's type, as in `|Seq()|`: the solver's
    /// [`TcTypeErr::Abstract`], made readable by [`TypeError::with_names`].
    CannotInferType,
    /// `adt Void { }`. Silver rejects it, too.
    AdtWithoutConstructor(String),
    /// See `adts`. `constructor` has a field of type `field`, which has no value either.
    AdtWithoutValue {
        adt: String,
        constructor: String,
        field: String,
    },
    /// An ADT that needs endlessly many types, among them those of the field of `owner` that has
    /// type `field` (see `adts`).
    GrowingAdt {
        adt: String,
        owner: String,
        field: String,
    },
    Other(String),
}

impl TypeError {
    /// Whether this is "we do not implement that construct" rather than "this
    /// program is ill-typed". The distinction is what lets a caller report an
    /// unsupported declaration as such instead of as a type error.
    ///
    /// The test is what Viper itself would say. A program Silver accepts and we
    /// refuse is our limitation, whatever phase catches it: an inferred trigger,
    /// a labelled `old` in a postcondition, an axiom over a function with a
    /// precondition, a call in an axiom that leans on Silver's `ground()` rule, an ADT
    /// without a finite value. A
    /// program Silver also rejects — `old` where there is no pre-state, a field
    /// read in an axiom, `unfold` of a bodyless predicate — is an error in the
    /// input and stays one.
    pub fn is_unsupported(&self) -> bool {
        matches!(
            self,
            TypeError::Unsupported(_)
                | TypeError::MissingTrigger
                | TypeError::TriggerNotAnApplication
                | TypeError::TriggerBadSubterm
                | TypeError::TriggerNotCovering(_)
                | TypeError::PermissionInPureContext
                | TypeError::IllegalLabeledOldUsage
                | TypeError::PreconditionedFunctionInAxiom(_)
                | TypeError::UnconstrainedTypeParamInAxiom(_)
                | TypeError::AdtWithoutValue { .. }
                | TypeError::GrowingAdt { .. }
        )
    }
}

impl TypeError {
    /// Replace a solver mismatch by a [`TypeError::Mismatch`] naming both
    /// types. The solver's own error carries only interned identifiers, so
    /// this runs where the interner is in scope. Anything else is unchanged.
    pub(super) fn with_names(self, interner: &Interner) -> Self {
        match self {
            TypeError::Tc(
                TcErr::Bound(_, _, TcTypeErr::Mismatch(t1, t2))
                | TcErr::KeyEquation(_, _, TcTypeErr::Mismatch(t1, t2)),
            ) => TypeError::Mismatch(viper_name(&t1, interner), viper_name(&t2, interner)),
            TypeError::Tc(
                TcErr::Construction(_, _, TcTypeErr::Abstract)
                | TcErr::ChildConstruction(_, _, _, TcTypeErr::Abstract),
            ) => TypeError::CannotInferType,
            other => other,
        }
    }
}

/// `ty` as Viper spells it.
pub(super) fn type_name(ty: &Type, interner: &Interner) -> String {
    use BuiltinCollection::*;
    let name = |ty| type_name(ty, interner);
    match ty {
        Type::Bool => "Bool".to_string(),
        Type::Int => "Int".to_string(),
        Type::Real => "Perm".to_string(),
        Type::Ref => "Ref".to_string(),
        Type::Generic(id) => interner.resolve(&id.0).to_string(),
        Type::Collection(Seq(ty)) => format!("Seq[{}]", name(ty)),
        Type::Collection(Set(ty)) => format!("Set[{}]", name(ty)),
        Type::Collection(MultiSet(ty)) => format!("Multiset[{}]", name(ty)),
        Type::Collection(Map(key, value)) => format!("Map[{}, {}]", name(key), name(value)),
        Type::Domain(id, args) if args.is_empty() => interner.resolve(&id.0).to_string(),
        Type::Domain(id, args) => {
            let args: Vec<String> = args.iter().map(name).collect();
            format!("{}[{}]", interner.resolve(&id.0), args.join(", "))
        }
    }
}

/// A solver type variant as Viper spells it, in backticks. Only the head is
/// known (type arguments are separate solver keys), so a generic ADT or domain
/// shows its arguments as `_`.
fn viper_name(ty: &ViperTcType, interner: &Interner) -> String {
    match ty {
        ViperTcType::Bool => "`Bool`".to_string(),
        ViperTcType::Int => "`Int`".to_string(),
        ViperTcType::Real => "`Perm`".to_string(),
        ViperTcType::Ref => "`Ref`".to_string(),
        ViperTcType::Numeric(_) => "a number (`Int` or `Perm`)".to_string(),
        ViperTcType::Domain(id, 0) => format!("`{}`", interner.resolve(&id.0)),
        ViperTcType::Domain(id, n) => format!(
            "`{}[{}]`",
            interner.resolve(&id.0),
            vec!["_"; *n].join(", ")
        ),
        ViperTcType::Generic(id) => format!("`{}`", interner.resolve(&id.0)),
        ViperTcType::Top => "`_`".to_string(),
        ViperTcType::Seq => "`Seq[_]`".to_string(),
        ViperTcType::Set => "`Set[_]`".to_string(),
        ViperTcType::Map => "`Map[_, _]`".to_string(),
        ViperTcType::Multiset => "`Multiset[_]`".to_string(),
        ViperTcType::Collection => {
            "a collection (`Seq[_]`, `Set[_]`, `Map[_, _]` or `Multiset[_]`)".to_string()
        }
        ViperTcType::AnySet => "a set or multiset (`Set[_]` or `Multiset[_]`)".to_string(),
        ViperTcType::Indexable => "an indexable collection (`Seq[_]` or `Map[_, _]`)".to_string(),
    }
}

impl From<TcErr<ViperTcType>> for TypeError {
    fn from(e: TcErr<ViperTcType>) -> Self {
        TypeError::Tc(e)
    }
}

impl std::fmt::Display for TypeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            TypeError::UndefinedVariable(name) => write!(f, "Undefined variable: {name}"),
            TypeError::PredicateInPureContext(name) => {
                write!(f, "Predicate `{name}` used in pure expression context")
            }
            TypeError::PermissionInPureContext => write!(f, "`perm` not allowed here"),
            TypeError::PermissionOutsidePair => write!(
                f,
                "`perm` in a contract or an invariant is only allowed inside an inhale-exhale assertion `[A, B]`"
            ),
            TypeError::WrongArgCount {
                name,
                expected,
                found,
            } => {
                write!(f, "`{name}` expects {expected} args, got {found}")
            }
            TypeError::IllegalOldUsage => write!(f, "`old` not allowed in this context"),
            TypeError::IllegalLabeledOldUsage => {
                write!(f, "labeled `old` not allowed in this context")
            }
            TypeError::IllegalResultUsage => write!(f, "`result` not allowed in this context"),
            TypeError::UndefinedLabel(name) => {
                write!(f, "label `{name}` is not defined in this method")
            }
            TypeError::ShadowedName(name) => {
                write!(f, "name `{name}` already declared in this scope")
            }
            TypeError::UniqueFunctionWithParams(name) => {
                write!(
                    f,
                    "unique domain function `{name}` must not have parameters"
                )
            }
            TypeError::WrongReturnCount { expected, found } => {
                write!(
                    f,
                    "assignment expects {expected} target(s) on LHS, found {found}"
                )
            }
            TypeError::UnboundTypeParam(name) => {
                write!(f, "unbound type parameter `{name}`")
            }
            TypeError::UndeclaredType(name) => write!(f, "undeclared type `{name}`"),
            TypeError::WrongTypeArgCount {
                name,
                expected,
                found,
            } => write!(
                f,
                "type `{name}` expects {expected} type argument(s), got {found}"
            ),
            TypeError::NotAssignable(name) => {
                write!(f, "`{name}` is a method parameter and cannot be assigned")
            }
            TypeError::AmbiguousAdtField(name) => write!(
                f,
                "ambiguous ADT field `{name}`: several ADTs declare it and the receiver's type is not known"
            ),
            TypeError::DuplicateTarget(name) => {
                write!(f, "`{name}` occurs more than once among the call's targets")
            }
            TypeError::Unsupported(what) => {
                write!(f, "unsupported construct: {what}")
            }
            TypeError::Annotation(e) => write!(f, "{e}"),
            TypeError::MissingTrigger => write!(
                f,
                "a quantifier needs an explicit trigger — triggers are never inferred, write `{{ f(x) }}`"
            ),
            TypeError::TriggerNotAnApplication => write!(
                f,
                "a trigger term must be a function, domain-function or ADT application"
            ),
            TypeError::TriggerBadSubterm => write!(
                f,
                "a trigger may only contain variables, literals, nested applications and field reads outside `old`"
            ),
            TypeError::TriggerNotCovering(name) => write!(
                f,
                "trigger does not mention bound variable `{name}`; every trigger group must cover all binders"
            ),
            TypeError::FieldAccessInAxiom => {
                write!(f, "field access not allowed in a domain axiom")
            }
            TypeError::UnfoldingInAxiom => {
                write!(f, "`unfolding` not allowed in a domain axiom")
            }
            TypeError::AbstractPredicateNotFoldable(name) => {
                write!(
                    f,
                    "predicate `{name}` has no body: it cannot be folded, unfolded, or used in `unfolding`"
                )
            }
            TypeError::PreconditionedFunctionInAxiom(name) => {
                write!(
                    f,
                    "cannot use function `{name}`, which has preconditions, inside a domain axiom"
                )
            }
            TypeError::UnconstrainedTypeParamInAxiom(name) => {
                write!(
                    f,
                    "unconstrained type parameter `{name}` in a domain axiom; annotate the call"
                )
            }
            TypeError::WildcardOutsideAccessPredicate => {
                write!(f, "`wildcard` can only be used in accessibility predicates")
            }
            TypeError::WildcardInCompoundPermission => write!(
                f,
                "`wildcard` occurs inside a compound expression (it may only be the whole amount of an accessibility predicate)"
            ),
            TypeError::Tc(e) => write!(f, "Constraint error: {e:?}"),
            TypeError::Mismatch(t1, t2) => {
                write!(f, "type mismatch: cannot unify {t1} and {t2}")
            }
            TypeError::CannotInferType => write!(
                f,
                "cannot infer the type of an expression; annotate it, e.g. `Seq[Int]()`"
            ),
            TypeError::AdtWithoutConstructor(adt) => {
                write!(f, "ADT `{adt}` must have at least one constructor")
            }
            TypeError::AdtWithoutValue {
                adt,
                constructor,
                field,
            } => write!(
                f,
                "ADT `{adt}` has no finite value: each of its constructors has a field of a type without one (`{constructor}` has one of type `{field}`)"
            ),
            TypeError::GrowingAdt { adt, owner, field } => write!(
                f,
                "ADT `{adt}` contains itself at ever larger types: `{owner}` has a field of type `{field}`"
            ),
            TypeError::Other(msg) => write!(f, "{msg}"),
        }
    }
}

impl From<crate::viper::annotations::AnnotationError> for TypeError {
    fn from(e: crate::viper::annotations::AnnotationError) -> Self {
        TypeError::Annotation(e)
    }
}
