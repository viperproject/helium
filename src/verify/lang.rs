use crate::verify::egraph::Id;
use crate::vmir::Literal;
use crate::vmir::Type;
use crate::vmir::{BinOp, CollKind, CollOp};
use std::fmt::{Display, Formatter};

/// A verifier-allocated function-application id in the e-graph. **Disconnected
/// from VMIR `MemberId`**: the verifier assigns these (see `verify::func_registry`) — a
/// plain function reuses its declaration's index, ADT constructor/projection/tester
/// ops get one freshly-minted index per *concept* (polymorphic; the type
/// instantiation rides in the `FuncApp` discriminant, not the id).
#[derive(Debug, Clone, Copy, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub struct FuncId(pub usize);

/// A compiled quantifier body, interned in the program-level
/// [`RecipeTable`](crate::verify::quant::RecipeTable). It is the *payload* of a
/// [`Symbolic::Forall`] node — the quantifier's "code", with the capture
/// children as its environment.
#[derive(
    Debug, Clone, Copy, Hash, PartialEq, Eq, PartialOrd, Ord, derive_more::From, derive_more::Into,
)]
pub struct RecipeId(pub usize);

#[derive(Debug, Clone, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub enum Symbolic {
    Fresh(u32),
    Lit(Literal),
    Binary(BinOp, [Id; 2]),
    Ite([Id; 3]),
    /// A function application `f[type_args](value_args)`. The e-graph is
    /// **polymorphic**: one `FuncId` per concept, with the **ground** type
    /// instantiation carried in the term. It is *not* a child: ground types never
    /// merge, so they want no e-class. `mk[Int]` and `mk[Bool]` are different
    /// terms because their type arguments are part of the row's key.
    ///
    /// Addresses are ordinary function applications too: a field/predicate's
    /// address function (its own `FuncId`) over its args, with the rich
    /// `Type::Addr{group,value,bound}` as its return type, which
    /// `types::type_of` reads from its signature. No dedicated location sort
    /// or sentinel id.
    FuncApp(FuncId, Box<[Type]>, Box<[Id]>),
    RealCast(Id),
    /// A pure `forall`: the compiled body (`RecipeId`, interned program-wide) as
    /// payload, the **captured** outer terms as children. The node *is* the
    /// occurrence — no opaque occurrence function, no capture arity to track: a
    /// capture is child `c`, canonicalized by congruence and deduped by hashcons
    /// (so two alpha-equivalent `forall`s with the same captures are one
    /// e-class).
    ///
    /// Triggers *are* part of a recipe's identity: they are validated, never
    /// inferred, so two `forall`s that denote the same proposition but were written
    /// with different patterns stay separate recipes — pooling their trigger sets
    /// would instantiate one on a pattern its author never wrote.
    /// Instantiation adds the guarded clause
    /// `Ite(forall, body[caps, σ], true) == true`, so the instance is released only
    /// once this node merges `true`.
    ///
    /// The type payload instantiates the recipe's type parameters (a generic
    /// axiom's `Generic(i)`), one entry per parameter: entry `i` is either ground
    /// (fixed by an enclosing instantiation) or `Generic(i)` itself (still open, to
    /// be fixed by the type arguments of the trigger terms an instantiation
    /// matches). Empty for a ground quantifier. Like `FuncApp`'s, it is payload,
    /// not a child.
    Forall(RecipeId, Box<[Type]>, Box<[Id]>),

    /// A collection operation on a collection of these type arguments (`[Int]`
    /// for a `Range`), operands in `PureInst::Coll` order. Like `FuncApp`'s,
    /// the types are payload, not children.
    Coll(Box<[Type]>, CollOp, Box<[Id]>),

    /// The singleton collection of one element, of this kind and element type
    /// (`PureInst::CollLit`).
    CollLit(CollKind, Box<Type>, Id),
}

impl Symbolic {
    /// The classes the term is built from.
    pub fn children(&self) -> &[Id] {
        use Symbolic::*;
        match self {
            Fresh(..) | Lit(..) => &[],
            Binary(_, ids) => ids,
            Ite(ids) => ids,
            RealCast(id) => std::slice::from_ref(id),
            // Type args are in the payload, not children — only value args.
            FuncApp(_, _, ids) => ids,
            // The recipe and types are payload; the captures are the children.
            Forall(_, _, caps) => caps,
            Coll(_, _, ids) => ids,
            CollLit(_, _, id) => std::slice::from_ref(id),
        }
    }

    /// The same term over `f` of each child.
    pub fn map_children(mut self, mut f: impl FnMut(Id) -> Id) -> Self {
        for c in self.children_mut() {
            *c = f(*c);
        }
        self
    }

    pub fn children_mut(&mut self) -> &mut [Id] {
        use Symbolic::*;
        match self {
            Fresh(..) | Lit(..) => &mut [],
            Binary(_, ids) => ids,
            Ite(ids) => ids,
            RealCast(id) => std::slice::from_mut(id),
            FuncApp(_, _, ids) => ids,
            Forall(_, _, caps) => caps,
            Coll(_, _, ids) => ids,
            CollLit(_, _, id) => std::slice::from_mut(id),
        }
    }
}

impl Display for Symbolic {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Symbolic::Fresh(id) => write!(f, "fresh{id}"),
            Symbolic::Lit(l) => write!(f, "{l}"),
            Symbolic::Binary(op, _) => write!(f, "{op}"),
            Symbolic::Ite(_) => write!(f, "ITE"),
            Symbolic::RealCast(_) => write!(f, "real"),
            // Id-only label, with the ground type instantiation folded in (so each
            // instantiation is a distinct, self-describing node). The viz resolves
            // the `fn{id}` token to the concept's source name when it renders the
            // dot (it holds the interner).
            Symbolic::FuncApp(id, tys, _) => {
                if tys.is_empty() {
                    write!(f, "fn{}", id.0)
                } else {
                    // Type-argument instantiation is rendered in angle brackets
                    // (`fn3<Int>`), matching VMIR Display — `[..]` is reserved for a
                    // generic binder's arity and for heaps.
                    let args: Vec<String> = tys.iter().map(|t| t.to_string()).collect();
                    write!(f, "fn{}<{}>", id.0, args.join(", "))
                }
            }
            Symbolic::Forall(r, tys, _) => {
                if tys.is_empty() {
                    write!(f, "forall#{}", r.0)
                } else {
                    let args: Vec<String> = tys.iter().map(|t| t.to_string()).collect();
                    write!(f, "forall#{}<{}>", r.0, args.join(", "))
                }
            }
            Symbolic::Coll(tys, op, _) => {
                let tys: Vec<String> = tys.iter().map(|t| t.to_string()).collect();
                write!(f, "{}<{}>", op.token(), tys.join(", "))
            }
            Symbolic::CollLit(kind, ty, _) => write!(f, "{}<{ty}>", kind.name()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dhash::HashMap;
    use crate::verify::egraph::EGraph;
    use crate::verify::func_registry::FuncRegistry;
    use crate::verify::types::type_of;
    use crate::vmir::{MapOp, MultisetOp, SeqOp, SetOp};

    fn graph() -> EGraph<'static> {
        EGraph::new(FuncRegistry::empty().symbols(), &[])
    }

    fn coll(g: &mut EGraph, elem: Type, op: impl Into<CollOp>, args: &[Id]) -> Id {
        g.add(Symbolic::Coll(Box::new([elem]), op.into(), args.into()))
    }

    fn ty_of(g: &EGraph, id: Id) -> Type {
        type_of(g, &HashMap::default(), |_, _| unreachable!(), id)
    }

    /// An `ite` has the type of its branches, through any number of them.
    #[test]
    fn ite_has_the_type_of_its_branches() {
        let mut g = graph();
        let c = g.add(Symbolic::Fresh(0));
        let (one, two) = [1, 2]
            .map(|n: i64| g.add(Symbolic::Lit(Literal::Int(n.into()))))
            .into();
        let inner = g.add(Symbolic::Ite([c, one, two]));
        let outer = g.add(Symbolic::Ite([c, inner, two]));
        assert_eq!(ty_of(&g, outer), Type::Int);
    }

    /// The same operands under a sequence and a set operation, or in a
    /// sequence and a set literal, are different terms: the kind is part of
    /// the node, so congruence never merges them.
    #[test]
    fn seq_and_set_nodes_of_one_shape_stay_apart() {
        let mut g = graph();
        let (s, x) = (g.add(Symbolic::Fresh(0)), g.add(Symbolic::Fresh(1)));
        let seq_in = coll(&mut g, Type::Int, SeqOp::Contains, &[s, x]);
        let set_in = coll(&mut g, Type::Int, SetOp::Contains, &[s, x]);
        let seq_lit = g.add(Symbolic::CollLit(CollKind::Seq, Box::new(Type::Int), x));
        let set_lit = g.add(Symbolic::CollLit(CollKind::Set, Box::new(Type::Int), x));
        g.rebuild();
        assert_ne!(g.find(seq_in), g.find(set_in));
        assert_ne!(g.find(seq_lit), g.find(set_lit));
    }

    /// Set operations are ordinary congruent nodes: equal operands make equal
    /// unions.
    #[test]
    fn set_operations_are_congruent() {
        let mut g = graph();
        let (a, a2, b) = (
            g.add(Symbolic::Fresh(0)),
            g.add(Symbolic::Fresh(1)),
            g.add(Symbolic::Fresh(2)),
        );
        let u1 = coll(&mut g, Type::Int, SetOp::Union, &[a, b]);
        let u2 = coll(&mut g, Type::Int, SetOp::Union, &[a2, b]);
        let i1 = coll(&mut g, Type::Int, SetOp::Intersection, &[a, b]);
        g.rebuild();
        assert_ne!(g.find(u1), g.find(u2));
        g.union(a, a2);
        g.rebuild();
        assert_eq!(g.find(u1), g.find(u2));
        assert_ne!(g.find(u1), g.find(i1), "union is not intersection");
    }

    /// Each set node's type is recovered from the node alone.
    #[test]
    fn set_nodes_have_types() {
        let mut g = graph();
        let (a, b, x) = (
            g.add(Symbolic::Fresh(0)),
            g.add(Symbolic::Fresh(1)),
            g.add(Symbolic::Fresh(2)),
        );
        let set_int = Type::set(Type::Int);
        let cases = [
            (coll(&mut g, Type::Int, SetOp::Empty, &[]), set_int.clone()),
            (coll(&mut g, Type::Int, SetOp::Card, &[a]), Type::Int),
            (
                coll(&mut g, Type::Int, SetOp::Contains, &[a, x]),
                Type::Bool,
            ),
            (
                coll(&mut g, Type::Int, SetOp::Union, &[a, b]),
                set_int.clone(),
            ),
            (
                coll(&mut g, Type::Int, SetOp::Intersection, &[a, b]),
                set_int.clone(),
            ),
            (
                coll(&mut g, Type::Int, SetOp::Difference, &[a, b]),
                set_int.clone(),
            ),
            (coll(&mut g, Type::Int, SetOp::Subset, &[a, b]), Type::Bool),
            (
                coll(&mut g, Type::Int, SetOp::Add, &[a, x]),
                set_int.clone(),
            ),
            (coll(&mut g, Type::Int, SetOp::Eq, &[a, b]), Type::Bool),
            (
                g.add(Symbolic::CollLit(CollKind::Set, Box::new(Type::Int), x)),
                set_int.clone(),
            ),
            (
                coll(&mut g, Type::set(Type::Bool), SetOp::Union, &[a, b]),
                Type::set(Type::set(Type::Bool)),
            ),
        ];
        g.rebuild();
        for (id, want) in cases {
            assert_eq!(ty_of(&g, id), want, "{}", g.term(id));
        }
    }

    /// Each map node's type is recovered from the node and its key and value
    /// types: a lookup is a value, `domain` a set of keys, `range` a set of
    /// values.
    #[test]
    fn map_nodes_have_types() {
        let mut g = graph();
        let (m, n, k, v) = (
            g.add(Symbolic::Fresh(0)),
            g.add(Symbolic::Fresh(1)),
            g.add(Symbolic::Fresh(2)),
            g.add(Symbolic::Fresh(3)),
        );
        let map = |g: &mut EGraph, op: MapOp, args: &[Id]| {
            g.add(Symbolic::Coll(
                Box::new([Type::Ref, Type::Bool]),
                op.into(),
                args.into(),
            ))
        };
        let ref_to_bool = Type::map(Type::Ref, Type::Bool);
        let cases = [
            (map(&mut g, MapOp::Empty, &[]), ref_to_bool.clone()),
            (map(&mut g, MapOp::Card, &[m]), Type::Int),
            (map(&mut g, MapOp::Lookup, &[m, k]), Type::Bool),
            (map(&mut g, MapOp::Update, &[m, k, v]), ref_to_bool.clone()),
            (map(&mut g, MapOp::Domain, &[m]), Type::set(Type::Ref)),
            (map(&mut g, MapOp::Range, &[m]), Type::set(Type::Bool)),
            (map(&mut g, MapOp::Eq, &[m, n]), Type::Bool),
        ];
        g.rebuild();
        for (id, want) in cases {
            assert_eq!(ty_of(&g, id), want, "{}", g.term(id));
        }
    }

    /// One map operation at two instantiations is two terms: the type
    /// arguments are part of the node.
    #[test]
    fn map_instantiations_stay_apart() {
        let mut g = graph();
        let (m, k) = (g.add(Symbolic::Fresh(0)), g.add(Symbolic::Fresh(1)));
        let at = |g: &mut EGraph, v: Type| {
            g.add(Symbolic::Coll(
                Box::new([Type::Int, v]),
                MapOp::Lookup.into(),
                Box::new([m, k]),
            ))
        };
        let int_val = at(&mut g, Type::Int);
        let bool_val = at(&mut g, Type::Bool);
        g.rebuild();
        assert_ne!(g.find(int_val), g.find(bool_val));
        assert_eq!(g.term(int_val).to_string(), "map.at<Int, Int>");
    }

    /// Each multiset node's type is recovered from the node and its element
    /// type: `x in m` is an `Int` count, not a `Bool`.
    #[test]
    fn multiset_nodes_have_types() {
        let mut g = graph();
        let (a, b, x) = (
            g.add(Symbolic::Fresh(0)),
            g.add(Symbolic::Fresh(1)),
            g.add(Symbolic::Fresh(2)),
        );
        let ms = |g: &mut EGraph, op: MultisetOp, args: &[Id]| {
            g.add(Symbolic::Coll(
                Box::new([Type::Ref]),
                op.into(),
                args.into(),
            ))
        };
        let ms_ref = Type::multiset(Type::Ref);
        let cases = [
            (ms(&mut g, MultisetOp::Empty, &[]), ms_ref.clone()),
            (ms(&mut g, MultisetOp::Card, &[a]), Type::Int),
            (ms(&mut g, MultisetOp::Count, &[a, x]), Type::Int),
            (ms(&mut g, MultisetOp::Union, &[a, b]), ms_ref.clone()),
            (
                ms(&mut g, MultisetOp::Intersection, &[a, b]),
                ms_ref.clone(),
            ),
            (ms(&mut g, MultisetOp::Difference, &[a, b]), ms_ref.clone()),
            (ms(&mut g, MultisetOp::Subset, &[a, b]), Type::Bool),
            (ms(&mut g, MultisetOp::Add, &[a, x]), ms_ref.clone()),
            (ms(&mut g, MultisetOp::Eq, &[a, b]), Type::Bool),
            (
                g.add(Symbolic::CollLit(
                    CollKind::Multiset,
                    Box::new(Type::Ref),
                    x,
                )),
                ms_ref,
            ),
        ];
        g.rebuild();
        for (id, want) in cases {
            assert_eq!(ty_of(&g, id), want, "{}", g.term(id));
        }
    }

    /// A multiset union and a set union of the same operands are two terms:
    /// the kind is part of the operation.
    #[test]
    fn multiset_and_set_ops_stay_apart() {
        let mut g = graph();
        let (a, b) = (g.add(Symbolic::Fresh(0)), g.add(Symbolic::Fresh(1)));
        let set_u = g.add(Symbolic::Coll(
            Box::new([Type::Int]),
            SetOp::Union.into(),
            Box::new([a, b]),
        ));
        let ms_u = g.add(Symbolic::Coll(
            Box::new([Type::Int]),
            MultisetOp::Union.into(),
            Box::new([a, b]),
        ));
        g.rebuild();
        assert_ne!(g.find(set_u), g.find(ms_u));
        assert_eq!(g.term(ms_u).to_string(), "mset.union<Int>");
    }
}
