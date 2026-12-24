use crate::vmir::display::VmirDisplay;
use crate::vmir::{CollKind, MemberId};
use lasso::{Key, Spur};
use std::fmt::{self, Display, Formatter};

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Type {
    Int,
    Bool,
    Real,
    Ref,

    /// A domain/ADT type: the **generic** member id of the domain/ADT plus its
    /// type arguments. VMIR keeps types parametric (un-monomorphized); the
    /// verifier mints distinct monomorphic member ids per `(id, args)` instance.
    Domain(MemberId, Box<[Type]>),
    /// The snapshot type of a predicate, identified by the predicate's own
    /// Resource id (the snapshot ADT head). A single-variant ADT whose fields are
    /// the predicate's footprint slot types (`Resource.snapshot.field_types`);
    /// the verifier mints its constructor/projection ids (see
    /// `verify::func_registry`). No `@snap` declaration is emitted — this is derived.
    Snap(MemberId),
    /// `Option[T]` — a builtin parametric type (like the collections, [`Type::Coll`]): a
    /// domain with axiomatized functions. The verifier resolves it to its `Option`
    /// ADT instance via the mono registry; it is never a user declaration.
    Option(Box<Type>),
    /// A heap address `&[group] value @ bound` — the type of a location. Self-
    /// describing: it carries the **held value type** `value`, the permission
    /// **bound** (`Bounded(1/1)` for fields, `Unbounded` for predicates), and a
    /// **grouping tag** `group` (an interned `Spur` in `Program.groups`, *not* a
    /// declaration) that distinguishes e.g. two `Int` fields and scopes
    /// non-aliasing. Because all of this lives in the type (not a side table keyed
    /// by a syntactic node), addresses can be **computed over** and still recover
    /// their metadata.
    Addr {
        group: Spur,
        value: Box<Type>,
        bound: Bound,
    },
    /// A type parameter of the enclosing generic declaration, by 0-based index
    /// (e.g. `Generic(0)` is the `Some` field type of the generic `Option` ADT).
    /// Substituted by the type arguments at monomorphization.
    Generic(usize),

    /// A built-in collection and its type arguments: `Seq[E]`, `Set[E]` and
    /// `Multiset[E]` have one, the element type `E`; `Map[K, V]` has two, the
    /// key and value types (see [`CollKind::arity`]).
    Coll(CollKind, Box<[Type]>),

    /// The value map for values of QPs. The contained type is the address type.
    ValueMap(Box<Type>),

    /// The locations of a quantified permission. The contained type is the address type.
    /// No `Set`: nothing is said of its elements, and each set type costs Z3 a copy of
    /// all set axioms.
    Locations(Box<Type>),

    /// What a quantifier has read of the heap so far, in the name that a certificate gives its
    /// value.
    Reads,
}

/// Permission bound of a heap location (cap on total permission per cell).
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Bound {
    /// At most this much total permission per cell (a real literal).
    Bounded(num::BigRational),
    /// No bound (predicates).
    Unbounded,
}

impl Type {
    /// A domain/ADT type with no type arguments.
    pub fn domain(id: MemberId) -> Self {
        Type::Domain(id, Box::new([]))
    }

    /// An address type holding `value`, grouped under `group`, capped at `bound`.
    pub fn addr(group: Spur, value: Type, bound: Bound) -> Self {
        Type::Addr {
            group,
            value: Box::new(value),
            bound,
        }
    }

    /// The collection type `kind[tys]`. Panics if `tys` is not as long as
    /// `kind` takes.
    pub fn coll(kind: CollKind, tys: impl Into<Box<[Type]>>) -> Self {
        let tys = tys.into();
        assert_eq!(
            tys.len(),
            kind.arity(),
            "`{}` takes {} type arguments, got {tys:?}",
            kind.name(),
            kind.arity()
        );
        Type::Coll(kind, tys)
    }

    /// `Seq[elem]`.
    pub fn seq(elem: Type) -> Self {
        Type::coll(CollKind::Seq, [elem])
    }

    /// `Set[elem]`.
    pub fn set(elem: Type) -> Self {
        Type::coll(CollKind::Set, [elem])
    }

    /// `Multiset[elem]`.
    pub fn multiset(elem: Type) -> Self {
        Type::coll(CollKind::Multiset, [elem])
    }

    /// `Map[key, value]`.
    pub fn map(key: Type, value: Type) -> Self {
        Type::coll(CollKind::Map, [key, value])
    }

    /// The kind and type arguments of a collection type, else `None`.
    pub fn as_coll(&self) -> Option<(CollKind, &[Type])> {
        match self {
            Type::Coll(kind, tys) => Some((*kind, tys)),
            _ => None,
        }
    }

    /// The held value type `T` of an address `&[g] T @ b`, else `None`.
    pub fn addr_value(&self) -> Option<&Type> {
        match self {
            Type::Addr { value, .. } => Some(value),
            _ => None,
        }
    }

    /// Record every `Generic(i)` index occurring in this type into `out`.
    pub fn collect_generics(&self, out: &mut crate::dhash::HashSet<usize>) {
        match self {
            Type::Generic(i) => {
                out.insert(*i);
            }
            Type::Domain(_, args) => {
                for a in args {
                    a.collect_generics(out);
                }
            }
            Type::Option(t) => t.collect_generics(out),
            Type::Addr { value, .. } => value.collect_generics(out),
            Type::Int | Type::Bool | Type::Real | Type::Ref | Type::Snap(_) | Type::Reads => {}
            Type::Coll(_, tys) => {
                for t in tys {
                    t.collect_generics(out);
                }
            }
            Type::ValueMap(t) | Type::Locations(t) => t.collect_generics(out),
        }
    }

    /// Substitute each `Generic(i)` with `args[i]`, recursing structurally.
    pub fn subst_generics(&self, args: &[Type]) -> Type {
        match self {
            Type::Generic(i) => args[*i].clone(),
            Type::Domain(id, tys) => {
                Type::Domain(*id, tys.iter().map(|t| t.subst_generics(args)).collect())
            }
            Type::Option(t) => Type::Option(Box::new(t.subst_generics(args))),
            Type::Addr {
                group,
                value,
                bound,
            } => Type::Addr {
                group: *group,
                value: Box::new(value.subst_generics(args)),
                bound: bound.clone(),
            },
            Type::Int | Type::Bool | Type::Real | Type::Ref | Type::Snap(_) | Type::Reads => {
                self.clone()
            }
            Type::Coll(kind, tys) => {
                Type::Coll(*kind, tys.iter().map(|t| t.subst_generics(args)).collect())
            }
            Type::ValueMap(t) => Type::ValueMap(Box::new(t.subst_generics(args))),
            Type::Locations(t) => Type::Locations(Box::new(t.subst_generics(args))),
        }
    }

    /// Structurally match this (possibly generic) type against a `ground` type,
    /// binding each `Generic(i)` in `out[i]`. Returns `false` on a structural
    /// mismatch or on conflicting bindings for the same parameter.
    pub fn match_generics(&self, ground: &Type, out: &mut [Option<Type>]) -> bool {
        match (self, ground) {
            (Type::Generic(i), g) => match &out[*i] {
                Some(prev) => prev == g,
                None => {
                    out[*i] = Some(g.clone());
                    true
                }
            },
            (Type::Domain(a, xs), Type::Domain(b, ys)) => {
                a == b
                    && xs.len() == ys.len()
                    && xs
                        .iter()
                        .zip(ys.iter())
                        .all(|(x, y)| x.match_generics(y, out))
            }
            (Type::Option(x), Type::Option(y)) => x.match_generics(y, out),
            (Type::Coll(k1, xs), Type::Coll(k2, ys)) => {
                k1 == k2
                    && xs.len() == ys.len()
                    && xs
                        .iter()
                        .zip(ys.iter())
                        .all(|(x, y)| x.match_generics(y, out))
            }
            (
                Type::Addr {
                    group: g1,
                    value: v1,
                    ..
                },
                Type::Addr {
                    group: g2,
                    value: v2,
                    ..
                },
            ) => g1 == g2 && v1.match_generics(v2, out),
            (a, b) => a == b,
        }
    }
}

impl Display for Type {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Type::Bool => write!(f, "Bool"),
            Type::Int => write!(f, "Int"),
            Type::Real => write!(f, "Real"),
            Type::Ref => write!(f, "Ref"),
            Type::Domain(id, args) => {
                write!(f, "d{}", id.0)?;
                fmt_args(f, args, |a, f| write!(f, "{a}"))
            }
            Type::Snap(id) => write!(f, "d{}@snap", id.0),
            Type::Option(ty) => write!(f, "Option<{ty}>"),
            Type::Addr {
                group,
                value,
                bound,
            } => write!(f, "&[g{}] {value} @ {bound}", group.into_usize()),
            Type::Generic(i) => write!(f, "?{i}"),
            Type::Coll(kind, tys) => {
                write!(f, "{}", kind.name())?;
                fmt_args(f, tys, |a, f| write!(f, "{a}"))
            }
            Type::ValueMap(t) => write!(f, "Vmap<{t}>"),
            Type::Locations(t) => write!(f, "Locs<{t}>"),
            Type::Reads => write!(f, "Reads"),
        }
    }
}

impl Display for Bound {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            // Match the permission-literal rendering (`1/1`, never reduced).
            Bound::Bounded(p) => write!(f, "{}/{}", p.numer(), p.denom()),
            Bound::Unbounded => write!(f, "*"),
        }
    }
}

impl<'a> Display for VmirDisplay<'a, &'a Type> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self.item {
            Type::Domain(id, args) => {
                write!(f, "{}", self.member(*id))?;
                fmt_args(f, args, |a, f| write!(f, "{}", self.with(a)))
            }
            Type::Snap(id) => write!(f, "{}@snap", self.member(*id)),
            Type::Option(ty) => write!(f, "Option<{}>", self.with(ty.as_ref())),
            Type::Addr {
                group,
                value,
                bound,
            } => write!(
                f,
                "&[{}] {} @ {bound}",
                self.groups.resolve(group),
                self.with(value.as_ref())
            ),
            Type::Coll(kind, tys) => {
                write!(f, "{}", kind.name())?;
                fmt_args(f, tys, |a, f| write!(f, "{}", self.with(a)))
            }
            ty => write!(f, "{ty}"),
        }
    }
}

/// Render `<a, b, …>` type-argument instantiation (nothing when empty). Angle
/// brackets denote a type **application**, distinct from a generic binder's
/// arity `[n]` and a heap's `[h]`.
fn fmt_args<T>(
    f: &mut Formatter<'_>,
    args: &[T],
    mut each: impl FnMut(&T, &mut Formatter<'_>) -> fmt::Result,
) -> fmt::Result {
    if args.is_empty() {
        return Ok(());
    }
    write!(f, "<")?;
    for (i, a) in args.iter().enumerate() {
        if i > 0 {
            write!(f, ", ")?;
        }
        each(a, f)?;
    }
    write!(f, ">")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A collection type pattern binds its element type only against a
    /// collection of the same kind.
    #[test]
    fn coll_generics_match_only_their_own_kind() {
        let pat = Type::set(Type::Generic(0));
        let mut out = [None];
        assert!(pat.match_generics(&Type::set(Type::Bool), &mut out));
        assert_eq!(out, [Some(Type::Bool)]);
        let mut out = [None];
        assert!(!pat.match_generics(&Type::seq(Type::Bool), &mut out));
        assert_eq!(
            Type::set(Type::Generic(0)).subst_generics(&[Type::seq(Type::Int)]),
            Type::set(Type::seq(Type::Int))
        );
        assert_eq!(Type::set(Type::Int).to_string(), "Set<Int>");
        assert_eq!(
            Type::set(Type::Int).as_coll(),
            Some((CollKind::Set, &[Type::Int][..]))
        );
    }

    /// A multiset type is a kind of its own: a set pattern does not bind it,
    /// and it prints under its Viper name.
    #[test]
    fn multiset_is_not_a_set() {
        let mut out = [None];
        assert!(!Type::set(Type::Generic(0)).match_generics(&Type::multiset(Type::Int), &mut out));
        let mut out = [None];
        assert!(
            Type::multiset(Type::Generic(0)).match_generics(&Type::multiset(Type::Int), &mut out)
        );
        assert_eq!(out, [Some(Type::Int)]);
        assert_eq!(Type::multiset(Type::Ref).to_string(), "Multiset<Ref>");
    }

    /// A map type binds its key and value types, each against its own
    /// argument, and prints both.
    #[test]
    fn map_generics_bind_key_and_value() {
        let pat = Type::map(Type::Generic(0), Type::set(Type::Generic(1)));
        let mut out = [None, None];
        assert!(pat.match_generics(&Type::map(Type::Ref, Type::set(Type::Bool)), &mut out));
        assert_eq!(out, [Some(Type::Ref), Some(Type::Bool)]);
        let mut out = [None, None];
        assert!(!pat.match_generics(&Type::set(Type::Ref), &mut out));
        assert_eq!(
            pat.subst_generics(&[Type::Int, Type::Int]),
            Type::map(Type::Int, Type::set(Type::Int))
        );
        assert_eq!(
            Type::map(Type::Int, Type::Bool).to_string(),
            "Map<Int, Bool>"
        );
        let mut gens = crate::dhash::HashSet::default();
        pat.collect_generics(&mut gens);
        assert_eq!(gens.len(), 2);
    }

    #[test]
    #[should_panic(expected = "takes 2 type arguments")]
    fn map_needs_two_type_arguments() {
        Type::coll(CollKind::Map, [Type::Int]);
    }
}
