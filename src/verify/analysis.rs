//! What is known about the value of an e-class: a lattice, whose meet is the
//! merge function of the e-graph's value table.

use std::collections::BTreeSet;

use crate::verify::lang::FuncId;
use crate::vmir::{BinOp, Literal, MemberId, Type};

/// What [`Data::Adt`] knows about an ADT value: the variants it may still be.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct AdtData {
    /// The ADT, e.g. `List`.
    pub head: MemberId,
    /// The ADT's generic instantiation.
    pub tys: Box<[Type]>,
    /// The variants still possible, by constructor id. Never empty: an empty set
    /// is [`Data::Inconsistent`].
    pub possible: BTreeSet<FuncId>,
}

/// A **unique constant**: an application of a `unique` domain function
/// (`vmir::Function::unique`) at one type instantiation. Two different unique
/// constants of one type denote different values (Silicon's `distinct`); that
/// is all `unique` promises. A unique constant may still equal a literal, a
/// constructor value or any other non-unique term.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct UniqueConst {
    pub func: FuncId,
    /// The instantiation. Part of the constant's identity: a generic unique
    /// function is a different constant at each instantiation, and since it is
    /// nullary its type args are fixed by its return type, so two instances of
    /// one function never share a type.
    pub tys: Box<[Type]>,
}

/// What is known about an e-class's value.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ClassValue {
    pub value: Data,
    /// The unique constant this class holds, if any. Kept **beside** `value`
    /// rather than as a [`Data`] variant, because it is independent of it: a
    /// class may hold both `k()` and `5`, and folding to `5` must not forget
    /// `k()` (or a later merge with `k2()`, also `5`, would miss that `k() ==
    /// k2()` is a contradiction). Merging two classes with *different* unique
    /// constants is a contradiction.
    pub unique: Option<UniqueConst>,
}

/// What a class's value may be. Only literals and ADT variant sets are tracked;
/// other types are reconstructed for visualization from the side oracle in
/// `verify::context`.
///
/// - `Unknown`: nothing known yet (for an ADT value: every variant possible).
/// - `Known(lit)`: equals `lit`.
/// - `Adt(data)`: the value is one of `data.possible`. A constructor application
///   `C(..)` starts at `{C}`; merging two classes intersects their sets, and a
///   decided tester shrinks its argument's. This gives **constructor
///   distinctness** with no tester term and no O(variants) axioms: a variant
///   clash is an empty intersection, detected even when the program never
///   mentions a discriminator.
/// - `Inconsistent`: two **same-typed** literals of differing value were merged
///   (`true == false`, `5 == 6`), or two variant sets of one ADT head at one
///   instantiation with no variant in common (constructors are free, so
///   `Cons(..) == Nil` is a contradiction). The e-class, and thus the whole
///   verification unit, is contradictory. Merging across *different* types is
///   instead a verifier panic: a type error, not a fact about the program.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Data {
    Unknown,
    Known(Literal),
    Adt(AdtData),
    Inconsistent,
}

/// Whether two literals are of the same VMIR type (so a value conflict is an
/// inconsistency rather than a type error).
fn same_type(a: &Literal, b: &Literal) -> bool {
    use Literal::*;
    matches!(
        (a, b),
        (Bool(_), Bool(_)) | (Int(_), Int(_)) | (Real(_), Real(_)) | (Null, Null)
    )
}

impl Data {
    /// What is known of a value both `self` and `other` describe.
    fn merge(self, other: Data) -> Data {
        use Data::{Adt, Inconsistent, Known, Unknown};
        match (self, other) {
            (Inconsistent, _) | (_, Inconsistent) => Inconsistent,
            (Unknown, x) | (x, Unknown) => x,
            (Adt(mut a), Adt(b)) => {
                // A variant both allow: intersect. Only comparable within one
                // instantiation: the type args are part of the operator's
                // identity, so a clash across instantiations is a type error, not
                // a contradiction.
                assert!(
                    a.head == b.head && a.tys == b.tys,
                    "type error: merged constructors of different ADTs or instantiations: \
                     {a:?} vs {b:?}"
                );
                a.possible.retain(|f| b.possible.contains(f));
                if a.possible.is_empty() {
                    Inconsistent
                } else {
                    Adt(a)
                }
            }
            (Known(x), Known(y)) if x == y => Known(x),
            (Known(x), Known(y)) if same_type(&x, &y) => Inconsistent,
            (x, y) => panic!("type error: merged {x:?} with {y:?}"),
        }
    }
}

impl ClassValue {
    /// `value`, and no unique constant.
    pub fn of(value: Data) -> Self {
        Self {
            value,
            unique: None,
        }
    }

    /// The literal the class equals.
    pub fn known(&self) -> Option<&Literal> {
        match &self.value {
            Data::Known(lit) => Some(lit),
            _ => None,
        }
    }

    pub fn is_inconsistent(&self) -> bool {
        self.value == Data::Inconsistent
    }

    /// What is known of a class both `self` and `other` describe. Contradictions
    /// are all one value, so the result does not depend on the order of merges.
    pub fn merge(self, other: Self) -> Self {
        let clash = matches!((&self.unique, &other.unique), (Some(a), Some(b)) if a != b);
        let value = self.value.merge(other.value);
        if clash || value == Data::Inconsistent {
            return Self::of(Data::Inconsistent);
        }
        Self {
            value,
            unique: self.unique.or(other.unique),
        }
    }

    /// What is known of a value that is one of the two, as of an `ite` with an
    /// open condition: any variant either may be. (Merging, by contrast,
    /// intersects: there both describe the same value.)
    pub fn join(&self, other: &Self) -> Option<Self> {
        let (Data::Adt(a), Data::Adt(b)) = (&self.value, &other.value) else {
            return None;
        };
        assert!(
            a.head == b.head && a.tys == b.tys,
            "type error: ite branches of different ADTs or instantiations"
        );
        Some(Self::of(Data::Adt(AdtData {
            head: a.head,
            tys: a.tys.clone(),
            possible: a.possible.union(&b.possible).copied().collect(),
        })))
    }

    /// Whether two values of one type are provably different: different literals,
    /// variant sets with no variant in common, or different unique constants.
    ///
    /// The variant half rests on **free constructors**, the premise
    /// [`Self::merge`] also calls an empty intersection a contradiction on. Sets
    /// are separated only within one head and instantiation: constructor ids are
    /// unique across ADTs, so two heads always look disjoint, and that would be a
    /// type error, for the merge to report. Overlapping sets are not separated,
    /// so `c(x)` and `c(y)` are not either, even when `x` and `y` differ: losing
    /// that is incomplete, never unsound.
    pub fn differs_from(&self, other: &Self) -> bool {
        let values = match (&self.value, &other.value) {
            (Data::Known(a), Data::Known(b)) => a != b,
            (Data::Adt(a), Data::Adt(b)) => {
                a.head == b.head && a.tys == b.tys && a.possible.is_disjoint(&b.possible)
            }
            _ => false,
        };
        let uniques = matches!((&self.unique, &other.unique), (Some(a), Some(b)) if a != b);
        values || uniques
    }

    /// The literal `l op r` folds to.
    pub fn fold_binary(op: BinOp, l: &Self, r: &Self) -> Option<Literal> {
        if op == BinOp::Eq && l.differs_from(r) {
            return Some(Literal::Bool(false));
        }
        eval_binary(op, l.known()?, r.known()?)
    }
}

/// Fold a binary op over two literals. The operator names its own operand sort,
/// so each arm matches exactly one literal pair; a mismatch means the operand
/// does not have the sort the operator claims, which is a lowering bug rather
/// than something to fold.
///
/// `None` for a literal division by zero: the term is unspecified (an
/// uninterpreted value, matching SMT semantics), not a fold-time panic —
/// well-definedness is a separate obligation, and never checked at all inside
/// an axiom body.
pub fn eval_binary(op: BinOp, l: &Literal, r: &Literal) -> Option<Literal> {
    use Literal::{Int, Real};
    /// Destructure the operands at the sort the operator declares, or panic.
    macro_rules! operands {
        ($variant:ident) => {
            match (l, r) {
                ($variant(a), $variant(b)) => (a, b),
                _ => unreachable!(
                    "operands are not {} for {op:?}: {l:?}, {r:?}",
                    stringify!($variant)
                ),
            }
        };
    }
    Some(match op {
        BinOp::AddI => {
            let (a, b) = operands!(Int);
            Int(a + b)
        }
        BinOp::AddR => {
            let (a, b) = operands!(Real);
            Real(a + b)
        }
        BinOp::SubI => {
            let (a, b) = operands!(Int);
            Int(a - b)
        }
        BinOp::SubR => {
            let (a, b) = operands!(Real);
            Real(a - b)
        }
        BinOp::MulI => {
            let (a, b) = operands!(Int);
            Int(a * b)
        }
        BinOp::MulR => {
            let (a, b) = operands!(Real);
            Real(a * b)
        }
        // Viper's `%` and `\` are SMT-LIB's `mod` and `div`: Euclidean, the
        // remainder always in `[0, |b|)`. Rust's (and BigInt's) operators
        // truncate toward zero instead, which differs on a negative dividend
        // (`-7 % 3`: 2 in Viper, -1 truncated).
        BinOp::Mod => {
            let (a, b) = operands!(Int);
            if *b == num::BigInt::ZERO {
                return None;
            }
            Int(euclid_mod(a, b))
        }
        BinOp::DivI => {
            let (a, b) = operands!(Int);
            if *b == num::BigInt::ZERO {
                return None;
            }
            Int((a - euclid_mod(a, b)) / b)
        }
        BinOp::DivR => {
            let (a, b) = operands!(Real);
            if *b == num::BigRational::from(num::BigInt::ZERO) {
                return None;
            }
            Real(a / b)
        }
        BinOp::LtI => {
            let (a, b) = operands!(Int);
            Literal::Bool(a < b)
        }
        BinOp::LtR => {
            let (a, b) = operands!(Real);
            Literal::Bool(a < b)
        }
        BinOp::Eq => Literal::Bool(l == r),
    })
}

/// SMT-LIB `mod`: the remainder of `a` by `b` (nonzero) in `[0, |b|)`.
fn euclid_mod(a: &num::BigInt, b: &num::BigInt) -> num::BigInt {
    use num::Signed as _;
    let r = a % b;
    if r.is_negative() { r + b.abs() } else { r }
}
