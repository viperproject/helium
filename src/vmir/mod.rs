mod adt;
mod analyze;
mod check;
mod domain;
mod function;
mod heap;
mod inst;
mod method;
mod pure;
mod quant;
mod resource;
mod ty;

pub mod display;
pub mod visit;

pub use ty::Type;

pub use heap::{Assign, Bind, ExhaleOutputs, HeapInst, HeapVal, PermInst, PermVal};
pub use pure::{
    BinOp, CollKind, CollOp, FALSE, Literal, MapOp, MultisetOp, NULL, PureInst, SeqOp, SetOp, TRUE,
    Val, none, write,
};

pub use adt::TyParams;
pub use adt::{Adt, AdtVariant};
pub use analyze::{AnalysisError, AnalyzedProgram, Cycle, DepGraph, analyze};
pub use check::IllFormed;
pub use domain::{Axiom, Domain};
pub use function::{
    Args, ContractArg, ContractCall, Function, FunctionBody, FunctionCall, Opening, Params,
};
pub use inst::{Inst, InstKind, Origin, PathConds, Polarity};
pub use method::{Block, BlockId, Method, Preds};
pub use quant::{
    Forall, HeapCall, HeapRead, InstDepth, QuantBody, QuantChunks, QuantTrigger, TrigHead,
    TrigTerm, TriggerTerm,
};
pub use resource::{Amounts, Precond, Resource, ResourceBody, ResourceCall};
pub use ty::Bound;

use crate::dhash::HashSet;
use crate::vmir::visit::VmirVisitable;
use derive_generic_visitor::{Drive, DriveMut};
use derive_more::{From, Into};
use lasso::{Rodeo, Spur};
use typed_index_collections::TiVec;

/// A dense index into [`Program::decls`]. Purely positional — it is **not** an
/// interner key; names are resolved through [`Program::name`].
#[derive(Debug, From, Into, Eq, PartialEq, PartialOrd, Ord, Hash, Clone, Copy)]
pub struct MemberId(pub usize);

#[derive(Debug, Clone)]
pub struct Program {
    pub decls: TiVec<MemberId, Declaration>,
    /// Cheap string repr for member (and constructor) names. Its `Spur` keys are
    /// independent of `MemberId`.
    pub interner: Rodeo,
    /// Location **group** tags (`Type::Addr.group`), interned separately — a group
    /// is just a name, never a declaration.
    pub groups: Rodeo<Spur>,
}

impl Program {
    /// The display name of a member.
    pub fn name(&self, id: MemberId) -> &str {
        display::member_name(&self.decls, &self.interner, id)
    }

    /// The member with the given name, if any. A linear scan — for tests/debug
    /// only; VMIR proper never looks a member up by string.
    pub fn id(&self, name: &str) -> Option<MemberId> {
        let s = self.interner.get(name)?;
        self.decls
            .iter_enumerated()
            .find(|(_, d)| d.name() == s)
            .map(|(id, _)| id)
    }

    /// What the amounts in the heaps of `id`'s body mean. A function is called by whoever
    /// holds a share of what it reads, so they are per share. A postcondition opens the
    /// precondition that it belongs to, so they are where those of that one are.
    pub fn amounts(&self, id: MemberId) -> Amounts {
        match &self.decls[id] {
            Declaration::Resource(Resource {
                amounts: Amounts::Exact,
                precond: Precond::Ctx(requires, _),
                ..
            }) => self.amounts(*requires),
            Declaration::Resource(r) => r.amounts,
            Declaration::Function(_) => Amounts::PerShare,
            _ => Amounts::Exact,
        }
    }

    /// The closed types with type arguments that the program writes: the types of all steps
    /// and declarations, all type arguments, and the parts of these types. Of a term in a
    /// trigger only the type arguments count, not the type that it has. What the translation
    /// leaves out, such as code that no path reaches or a method without body and contract,
    /// does not count.
    ///
    /// An open type, such as `L[T]` in a generic axiom or datatype, does not count, only its
    /// closed parts do. That the axiom is used at `Int` does not put `L[Int]` in the set:
    /// such types can grow without end.
    pub fn written_types(&self) -> HashSet<Type> {
        let mut types = HashSet::default();
        self.decls.for_each_type(|ty| {
            if !ty.args().is_empty() && !types.contains(ty) && !ty.is_open() {
                types.insert(ty.clone());
            }
        });
        types
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Drive, DriveMut)]
pub enum Declaration {
    Domain(Domain),
    Axiom(Axiom),
    Function(Function),
    Method(Method),
    Resource(Resource),
    Adt(Adt),
}

impl Declaration {
    pub fn name(&self) -> Spur {
        match self {
            Self::Domain(d) => d.name,
            Self::Axiom(a) => a.name.unwrap_or_default(),
            Self::Function(f) => f.name,
            Self::Method(m) => m.name,
            Self::Resource(r) => r.name,
            Self::Adt(a) => a.name,
        }
    }
}
