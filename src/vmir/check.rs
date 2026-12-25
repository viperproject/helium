//! What a well-formed VMIR program is.
//!
//! The rules say what can be said without any value and without knowing how the verifier
//! works: which names, types and arguments there are, what is defined before what, and
//! which instructions a body holds. What needs a value, such as whether an amount is held or
//! a whole, is proven. A program that breaks a rule means nothing, so [`check`] rejects
//! it before anything is verified, wherever it came from. The rules are the methods of
//! [`Scope`].
//!
//! What is not checked, and can prove what is false:
//! - whether somebody proved what a program assumes, and whether a recursion ends,
//! - whether the condition of a block says when the block is reached, and the condition of
//!   a join, from where,
//! - whether the condition of an instruction that makes a heap holds where that heap is
//!   used. Whether enough is held for a take or a write is proven only under its condition,
//!   but its heap can be used without the condition, too,
//! - whether what a loop starts with was taken out of the heap that is added behind it.
//!   Otherwise the sum has it twice,
//! - whether a function or resource opens the precondition that it declares, with its own
//!   arguments,
//! - triggers. One that does not fit the types of its quantifier instantiates it with a
//!   value of another type, or makes the verifier panic.
//!
//! Some programs that follow the rules still make the verifier panic, because it does not
//! support them yet: a heap read in a nested quantifier, or at an address that the
//! quantifier does not compute itself; `perm` in a quantifier; a choice between
//! `wildcard` and another amount; and a heap instruction in front of the instruction
//! that computes the condition of its block.

use std::borrow::Cow;

use lasso::Spur;

use crate::dhash::HashSet;
use crate::vmir::display::VmirDisplay;
use crate::vmir::{
    Amounts, BinOp, Bind, Block, BlockId, Bound, ContractArg, ContractCall, Declaration, Function,
    HeapInst, HeapVal, Inst, InstKind, Literal, MemberId, Method, Opening, PathConds, PermInst,
    PermVal, Precond, Preds, Program, PureInst, Resource, ResourceCall, TyParams, Type, Val,
};

/// A program is not well-formed: a member of it breaks a rule.
#[derive(Debug)]
pub struct IllFormed {
    pub member: String,
    /// The instruction, or the part of the member, that breaks it.
    pub at: String,
    pub rule: String,
}

impl std::fmt::Display for IllFormed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}, at `{}`", self.member, self.rule, self.at)
    }
}

/// The body an instruction stands in. It decides which instructions there may be.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Body {
    Method,
    /// The join phase of a method's block.
    Join,
    Function,
    Resource,
    Axiom,
    /// Of a `forall` or of a quantified permission.
    Quantifier,
}

/// What is defined at one point of a member's body.
struct Scope<'a> {
    program: &'a Program,
    member: MemberId,
    body: Body,
    /// The type of each value.
    vals: Vec<Cow<'a, Type>>,
    /// For each heap, where it begins: the lowest number of a heap made from `empty` that it
    /// was derived from.
    heaps: Vec<usize>,
    /// How many permissions there are.
    perms: usize,
    /// The first permission temporary of this block.
    perm_base: usize,
    /// How many type parameters there are.
    generics: usize,
    /// The block, in the body of a method.
    block: Option<(&'a Method, BlockId)>,
    /// The heap with all fields of the snapshot so far, in the body of a resource.
    footprint: HeapVal,
}

type Rule = Result<(), String>;

macro_rules! ensure {
    ($holds:expr, $($rule:tt)*) => {
        if !$holds { return Err(format!($($rule)*)); }
    };
}

fn is_address(ty: &Type) -> bool {
    matches!(ty, Type::Addr { .. })
}

/// A fraction can be built with the denominator 0, and then not even be compared.
fn a_number(r: &num::BigRational) -> Rule {
    ensure!(!num::Zero::is_zero(r.denom()), "a fraction over 0");
    Ok(())
}

/// Check every member of `program`: first what the others see of it, then its body.
pub(super) fn check(program: &Program) -> Result<(), IllFormed> {
    let ids = || program.decls.keys();
    // The solver knows types and their constructors by name.
    let mut names = HashSet::default();
    ids().try_for_each(|id| {
        let mut scope = Scope::new(program, id, Body::Method, []);
        let rule = scope.declaration().and_then(|()| {
            let new = scope.name().is_none_or(|name| names.insert(name));
            ensure!(new, "two members of one name");
            Ok(())
        });
        scope.part("the declaration", rule)
    })?;
    ids().try_for_each(|id| check_body(program, id))
}

fn check_body(program: &Program, id: MemberId) -> Result<(), IllFormed> {
    match &program.decls[id] {
        Declaration::Method(m) => {
            let mut scope = Scope::new(program, id, Body::Method, []);
            m.blocks.keys().try_for_each(|b| scope.block(m, b))
        }
        Declaration::Function(f) => {
            let Some(body) = &f.body else { return Ok(()) };
            let mut scope = Scope::new(program, id, Body::Function, f.params.iter());
            scope.insts(&body.insts)?;
            scope.part("the result", scope.typed(&body.res, &f.ret))
        }
        Declaration::Resource(r) => {
            let mut scope = Scope::new(program, id, Body::Resource, r.params.iter());
            scope.insts(&r.body.insts)?;
            let (heap, holds) = &r.body.res;
            scope.part("the result", scope.is_footprint(heap))?;
            scope.part("the result", scope.typed(holds, &Type::Bool))
        }
        Declaration::Axiom(a) => {
            let mut scope = Scope::new(program, id, Body::Axiom, []);
            scope.insts(&a.body.insts)?;
            scope.part("the result", scope.typed(&a.body.res, &Type::Bool))
        }
        Declaration::Domain(_) | Declaration::Adt(_) => Ok(()),
    }
}

impl<'a> Scope<'a> {
    fn new(
        program: &'a Program,
        member: MemberId,
        body: Body,
        params: impl IntoIterator<Item = &'a Type>,
    ) -> Self {
        Scope {
            program,
            member,
            body,
            vals: params.into_iter().map(Cow::Borrowed).collect(),
            heaps: vec![],
            perms: 0,
            perm_base: 0,
            generics: 0,
            block: None,
            footprint: HeapVal::Empty,
        }
    }

    /// What the other members see of this one: its name, its types, and the contracts
    /// that belong to it.
    fn declaration(&mut self) -> Rule {
        self.name().iter().try_for_each(|n| self.named(n))?;
        match &self.program.decls[self.member] {
            Declaration::Function(f) => {
                self.generics = f.ty_params.count();
                f.params.iter().try_for_each(|t| self.known(t))?;
                self.known(&f.ret)?;
                // These stand for themselves: an address function for the locations that it
                // names, a `unique` one for a constant that is unlike the others, and one with
                // injective parameters for its arguments there.
                let injective = f.params.injective_positions().next().is_some();
                let special = f.unique || injective || self.generics > 0 || is_address(&f.ret);
                let defined = f.body.is_some() || f.requires.is_some() || f.ensures.is_some();
                ensure!(
                    !(special && defined),
                    "a function that is generic, `unique`, injective or an address has no body or \
                     contract"
                );
                ensure!(
                    !f.unique || f.params.is_empty(),
                    "a `unique` function has no parameters"
                );
                let mut in_result = HashSet::default();
                f.ret.collect_generics(&mut in_result);
                ensure!(
                    !f.unique || in_result.len() == self.generics,
                    "a `unique` function has a type parameter that its type does not have"
                );
                f.requires.map_or(Ok(()), |r| self.precondition(r))?;
                f.ensures
                    .as_ref()
                    .map_or(Ok(()), |e| self.postcondition(f, e))
            }
            Declaration::Resource(r) => {
                r.params.iter().try_for_each(|t| self.known(t))?;
                match &r.precond {
                    Precond::Ctx(requires, _) => self.precondition(*requires),
                    Precond::SelfFramed => Ok(()),
                }
            }
            Declaration::Adt(a) => {
                self.generics = a.ty_params.count();
                let mut names = HashSet::default();
                a.variants.iter().try_for_each(|v| {
                    v.name.iter().try_for_each(|n| self.named(n))?;
                    let new = v.name.is_none_or(|name| names.insert(name));
                    ensure!(new, "two constructors of one name");
                    v.field_types.iter().try_for_each(|t| self.known(t))
                })
            }
            Declaration::Method(_) | Declaration::Axiom(_) | Declaration::Domain(_) => Ok(()),
        }
    }

    fn named(&self, name: &Spur) -> Rule {
        let known = self.program.interner.contains_key(name);
        ensure!(known, "a name that the program does not have");
        Ok(())
    }

    /// The number of a member is one of the program.
    fn decl(&self, id: MemberId) -> Result<&'a Declaration, String> {
        let decl = self.program.decls.get(id);
        decl.ok_or_else(|| format!("there is no member {}", id.0))
    }

    /// The precondition that belongs to a function or a postcondition has none itself.
    fn precondition(&self, id: MemberId) -> Rule {
        let is_one = match self.decl(id)? {
            Declaration::Function(f) => f.requires.is_none(),
            Declaration::Resource(r) => r.is_self_framed(),
            _ => false,
        };
        ensure!(is_one, "`{}` is no precondition", self.program.name(id));
        Ok(())
    }

    /// The postcondition of `f` is a defined function that gives a `Bool`, applied to
    /// arguments of its types.
    fn postcondition(&self, f: &Function, link: &ContractCall) -> Rule {
        let post = match self.decl(link.member)? {
            Declaration::Function(post) if post.body.is_some() && post.ret == Type::Bool => post,
            _ => {
                let name = self.program.name(link.member);
                return Err(format!("`{name}` is no postcondition"));
            }
        };
        ensure!(
            link.args.len() == post.params.len(),
            "{} arguments for {} parameters of its postcondition",
            link.args.len(),
            post.params.len()
        );
        // The values in it are the parameters of `f`.
        let own = Scope::new(self.program, self.member, self.body, f.params.iter());
        let mut args = link.args.iter().zip(post.params.iter());
        args.try_for_each(|(arg, expected)| {
            self.known(expected)?;
            match arg {
                ContractArg::Val(v) => own.typed(v, expected),
                ContractArg::Result => self.is(&"result", &f.ret, expected),
            }
        })
    }

    /// A type is made of declarations and type parameters that there are.
    fn known(&self, ty: &Type) -> Rule {
        match ty {
            Type::Int | Type::Bool | Type::Real | Type::Ref => Ok(()),
            Type::Domain(id, args) => match self.decl(*id)? {
                Declaration::Domain(d) => self.type_args(args, d.ty_params),
                Declaration::Adt(a) => self.type_args(args, a.ty_params),
                _ => Err(format!("`{}` is no type", self.program.name(*id))),
            },
            Type::Snap(id) => {
                let snapshot =
                    matches!(self.decl(*id)?, Declaration::Resource(r) if r.is_self_framed());
                ensure!(snapshot, "`{}` has no snapshot", self.program.name(*id));
                Ok(())
            }
            Type::Generic(i) => {
                ensure!(*i < self.generics, "there is no type parameter {i}");
                Ok(())
            }
            Type::Addr {
                group,
                value,
                bound,
            } => {
                let known = self.program.groups.contains_key(group);
                ensure!(known, "a group that the program does not have");
                if let Bound::Bounded(most) = bound {
                    a_number(most)?;
                    ensure!(!num::Signed::is_negative(most), "a negative limit");
                }
                self.known(value)
            }
            Type::Coll(kind, tys) => self.type_args(tys, kind.arity().into()),
            Type::Option(t) | Type::ValueMap(t) => self.known(t),
            // For the verifier's own functions.
            Type::Locations(_) | Type::Reads => {
                Err("a type that only the verifier uses".to_string())
            }
        }
    }

    fn type_args(&self, given: &[Type], params: TyParams) -> Rule {
        ensure!(
            given.len() == params.count(),
            "{} type arguments for {} type parameters",
            given.len(),
            params.count()
        );
        given.iter().try_for_each(|t| self.known(t))
    }

    fn part(&self, at: &str, rule: Rule) -> Result<(), IllFormed> {
        rule.map_err(|rule| IllFormed {
            member: match self.name() {
                Some(name) if self.named(&name).is_ok() => {
                    self.program.name(self.member).to_string()
                }
                _ => format!("member {}", self.member.0),
            },
            at: at.to_string(),
            rule,
        })
    }

    /// The name of the member. An axiom may have none.
    fn name(&self) -> Option<Spur> {
        match &self.program.decls[self.member] {
            Declaration::Axiom(a) => a.name,
            decl => Some(decl.name()),
        }
    }

    /// The rules for a block: it comes after its predecessors, and a permission stays in
    /// its block.
    fn block(&mut self, m: &'a Method, id: BlockId) -> Result<(), IllFormed> {
        let block = &m.blocks[id];
        let at = format!("bb{}", id.0);
        let earlier = |p: &BlockId| {
            ensure!(p.0 < id.0, "a block comes after its predecessors");
            Ok(())
        };
        self.perm_base = self.perms;
        let first_heap = self.heaps.len();
        self.block = Some((m, id));
        self.body = Body::Join;
        let preds = match &block.preds {
            Preds::Entry if id == m.entry && id.0 == 0 && block.cube.conds.is_empty() => Ok(()),
            Preds::Entry => Err("the first block, and no other, is always reached".to_string()),
            Preds::From(p) => earlier(p),
            Preds::Join { then_, els, .. } => earlier(then_).and_then(|()| earlier(els)),
        };
        self.part(&at, preds)?;
        self.insts(&block.join)?;
        // The cube, and the condition of a join, may be computed in the join phase.
        if let Preds::Join { cond, .. } = &block.preds {
            self.part(&at, self.typed(cond, &Type::Bool))?;
        }
        self.part(&at, self.conditions(&block.cube))?;
        self.body = Body::Method;
        self.insts(&block.body)?;
        self.part(&at, self.ends_with(m, block, first_heap))
    }

    /// A block ends with a heap that it made, from `first_heap` on, or with the one that each
    /// block before it ends with.
    fn ends_with(&self, m: &Method, block: &Block, first_heap: usize) -> Rule {
        let end = &block.h_out;
        let before = |p: &BlockId| m.blocks[*p].h_out == *end;
        let there = match (end, &block.preds) {
            (HeapVal::Empty, _) => true,
            (HeapVal::Temp(i), _) if *i >= first_heap => *i < self.heaps.len(),
            (_, Preds::Entry) => false,
            (_, Preds::From(p)) => before(p),
            (_, Preds::Join { then_, els, .. }) => before(then_) && before(els),
        };
        ensure!(
            there,
            "a block ends with a heap of its own, or with that of its predecessors"
        );
        Ok(())
    }

    fn insts(&mut self, insts: &'a [Inst]) -> Result<(), IllFormed> {
        for (i, inst) in insts.iter().enumerate() {
            let (vals, heaps, perms) = (self.vals.len(), self.heaps.len(), self.perms);
            let checked = self
                .conditions(&inst.pc)
                .and_then(|()| self.allowed(inst, i.checked_sub(1).map(|before| &insts[before])))
                .and_then(|()| self.inst(inst))
                .and_then(|()| self.holds_what_came_in(inst, insts.get(i + 1)));
            if let Err(rule) = checked {
                let p = self.program;
                let one = (vals, heaps, perms, std::slice::from_ref(inst));
                let at = VmirDisplay::new(one, &p.decls, &p.interner, &p.groups).to_string();
                return self.part(at.trim(), Err(rule));
            }
        }
        Ok(())
    }

    /// An inhale yields the Boolean of its resource, and relies on it: the resource was shown
    /// to have no negative amount, and no location twice in a set, only where it holds. So
    /// `assume` of it comes directly behind the inhale, under the same path condition.
    fn holds_what_came_in(&self, inst: &Inst, next: Option<&Inst>) -> Rule {
        if !matches!(inst.kind, InstKind::Heap(HeapInst::Inhale { .. })) {
            return Ok(());
        }
        let holds = Val::Temp(self.vals.len() - 1);
        let assumes = |n: &Inst| matches!(&n.kind, InstKind::Assume { fact, .. } if *fact == holds);
        ensure!(
            next.is_some_and(|n| assumes(n) && n.pc == inst.pc),
            "an inhale without `assume {holds}` directly behind it, under the same condition"
        );
        Ok(())
    }

    /// Which instructions a body may hold. A method runs, and nobody uses its body, so it
    /// exports nothing. A function and a resource are looked at again wherever they are used,
    /// so they choose no value (`fresh`), and what a resource assumes without exporting it
    /// would be known to nobody, but for the Boolean of the inhale `before` it. What a resource
    /// adds is its footprint, so it is a field of its snapshot (`self`). An axiom is never
    /// checked, so it has nothing to check, not in its quantifiers either. A quantifier has no
    /// heap of its own, and what it assumed would be known without its conditions.
    fn allowed(&self, inst: &Inst, before: Option<&Inst>) -> Rule {
        use InstKind::*;
        let kind = &inst.kind;
        let in_axiom = matches!(self.program.decls[self.member], Declaration::Axiom(_));
        let fresh = |hi: &HeapInst| hi.bind() == Some(&Bind::Fresh);
        let own = |hi: &HeapInst| hi.bind() == Some(&Bind::SelfSlot);
        let allowed = match (self.body, kind) {
            (Body::Join, Heap(HeapInst::Merge { .. })) => true,
            (_, Heap(HeapInst::Merge { .. })) => false,
            (Body::Method | Body::Join, Heap(hi)) => !own(hi),
            (Body::Method | Body::Join, Assume { export, .. }) => !export,
            (Body::Method | Body::Join, _) => true,
            (_, Pure(_, PureInst::Fresh) | Refute(_)) => false,
            (Body::Function, Assume { .. }) => true,
            (Body::Resource, Assume { export, .. }) => {
                *export || before.is_some_and(|b| matches!(b.kind, Heap(HeapInst::Inhale { .. })))
            }
            (_, Assume { .. }) => false,
            (Body::Resource, Heap(hi @ (HeapInst::Add { .. } | HeapInst::AddForall { .. }))) => {
                own(hi)
            }
            (Body::Function, Heap(HeapInst::Add { .. } | HeapInst::AddForall { .. })) => false,
            // Only a method changes or adds up what is held.
            (
                Body::Resource | Body::Function,
                Heap(HeapInst::Assign(..) | HeapInst::Union { .. } | HeapInst::Label { .. }),
            ) => false,
            (Body::Resource | Body::Function, Heap(hi)) => !fresh(hi) && !own(hi),
            (Body::Axiom, Perm(_)) => false,
            (_, Heap(_) | Assert(_)) if in_axiom => false,
            (Body::Quantifier, Heap(hi)) => hi.frame_exhale().is_some(),
            _ => true,
        };
        ensure!(allowed, "not an instruction of this body ({:?})", self.body);
        Ok(())
    }

    fn inst(&mut self, inst: &'a Inst) -> Rule {
        inst.heap.iter().try_for_each(|h| self.heap(h))?;
        match &inst.kind {
            InstKind::Pure(ty, pi) => {
                self.known(ty)?;
                self.pure(ty, pi)?;
                self.vals.push(Cow::Borrowed(ty));
                Ok(())
            }
            InstKind::Perm(PermInst::Ite(c, t, e)) => {
                self.typed(c, &Type::Bool)?;
                self.perm(t)?;
                self.perm(e)?;
                self.perms += 1;
                Ok(())
            }
            InstKind::Assume { fact: v, .. } | InstKind::Assert(v) | InstKind::Refute(v) => {
                self.typed(v, &Type::Bool)
            }
            InstKind::Heap(hi) => self.heap_inst(hi),
        }
    }

    /// A value is defined before it is used.
    fn ty(&self, v: &Val) -> Result<Cow<'_, Type>, String> {
        match v {
            Val::Temp(i) => match self.vals.get(*i) {
                Some(ty) => Ok(Cow::Borrowed(&**ty)),
                None => Err(format!("e{i} is used before it is defined")),
            },
            Val::Literal(l) => Ok(Cow::Owned(match l {
                Literal::Null => Type::Ref,
                Literal::Bool(_) => Type::Bool,
                Literal::Int(_) => Type::Int,
                Literal::Real(r) => {
                    a_number(r)?;
                    Type::Real
                }
            })),
        }
    }

    /// A heap is defined before it is used.
    fn heap(&self, h: &HeapVal) -> Rule {
        if let HeapVal::Temp(i) = h {
            ensure!(*i < self.heaps.len(), "h{i} is used before it is defined");
        }
        Ok(())
    }

    /// What a resource adds is one chain, which ends in the heap that it results in.
    fn is_footprint(&self, h: &HeapVal) -> Rule {
        ensure!(
            *h == self.footprint,
            "{h} is not the heap with all that the resource adds"
        );
        Ok(())
    }

    /// A permission is defined before it is used, in the same block.
    fn perm(&self, p: &PermVal) -> Rule {
        match p {
            PermVal::Temp(i) => {
                let there = (self.perm_base..self.perms).contains(i);
                ensure!(
                    there,
                    "p{i} is used outside its block or before it is defined"
                );
                Ok(())
            }
            PermVal::Wildcard => Ok(()),
            PermVal::Amount(v) => self.typed(v, &Type::Real),
        }
    }

    /// A value has the type that its use expects.
    fn typed(&self, v: &Val, expected: &Type) -> Rule {
        self.is(v, &*self.ty(v)?, expected)
    }

    fn is(&self, value: &dyn std::fmt::Display, ty: &Type, expected: &Type) -> Rule {
        ensure!(
            *ty == *expected,
            "{value} is a {} and not a {}",
            self.show(ty),
            self.show(expected)
        );
        Ok(())
    }

    fn show(&self, t: &Type) -> String {
        let p = self.program;
        VmirDisplay::new(t, &p.decls, &p.interner, &p.groups).to_string()
    }

    fn all_typed<'t>(
        &self,
        args: impl ExactSizeIterator<Item = &'t Val>,
        tys: impl ExactSizeIterator<Item = Type>,
    ) -> Rule {
        ensure!(
            args.len() == tys.len(),
            "{} arguments for {} parameters",
            args.len(),
            tys.len()
        );
        args.zip(tys).try_for_each(|(a, t)| self.typed(a, &t))
    }

    fn conditions(&self, pc: &PathConds) -> Rule {
        pc.conds
            .iter()
            .try_for_each(|(v, _)| self.typed(v, &Type::Bool))
    }

    /// The type of what is held at the address `loc`.
    fn at_address(&self, loc: &Val) -> Result<Type, String> {
        match self.ty(loc)?.addr_value() {
            Some(value) => Ok(value.clone()),
            None => Err(format!("{loc} is not an address")),
        }
    }

    fn variant(&self, adt: MemberId, variant: usize, args: &[Type]) -> Result<Vec<Type>, String> {
        let Declaration::Adt(a) = self.decl(adt)? else {
            return Err("not an ADT".to_string());
        };
        self.type_args(args, a.ty_params)?;
        let Some(v) = a.variants.get(variant) else {
            return Err(format!("no variant {variant}"));
        };
        let fields = v.field_types.iter();
        Ok(fields.map(|t| t.subst_generics(args)).collect())
    }

    /// The operands of a pure instruction have the types that it takes, and its result
    /// is of type `ty`.
    fn pure(&mut self, ty: &'a Type, pi: &'a PureInst) -> Rule {
        let domain = |adt: &MemberId, args: &[Type]| Type::Domain(*adt, args.into());
        let result = match pi {
            PureInst::Fresh => return Ok(()),
            PureInst::Binary(op, l, r) => {
                let operands = self.ty(l)?.into_owned();
                self.typed(r, op.sort().as_ref().unwrap_or(&operands))?;
                self.typed(l, op.sort().as_ref().unwrap_or(&operands))?;
                match op {
                    BinOp::Eq | BinOp::LtI | BinOp::LtR => Type::Bool,
                    _ => operands,
                }
            }
            PureInst::Ternary(c, t, e) => {
                self.typed(c, &Type::Bool)?;
                self.typed(e, ty)?;
                self.ty(t)?.into_owned()
            }
            PureInst::RealCast(v) => {
                self.typed(v, &Type::Int)?;
                Type::Real
            }
            PureInst::Deref(h, loc) => {
                self.heap(h)?;
                self.at_address(loc)?
            }
            PureInst::Perm(h, loc) => {
                self.heap(h)?;
                self.at_address(loc)?;
                Type::Real
            }
            PureInst::OptionUnwrap(v) => match self.ty(v)?.as_ref() {
                Type::Option(t) => (**t).clone(),
                _ => return Err(format!("{v} is not an `Option`")),
            },
            PureInst::AdtCons {
                adt,
                type_args,
                variant,
                args,
            } => {
                let fields = self.variant(*adt, *variant, type_args)?;
                self.all_typed(args.iter(), fields.into_iter())?;
                domain(adt, type_args)
            }
            PureInst::AdtProj {
                adt,
                type_args,
                variant,
                field,
                base,
            } => {
                let fields = self.variant(*adt, *variant, type_args)?;
                self.typed(base, &domain(adt, type_args))?;
                let ty = fields.into_iter().nth(*field);
                ty.ok_or_else(|| format!("no field {field}"))?
            }
            PureInst::AdtIs {
                adt,
                type_args,
                variant,
                base,
            } => {
                self.variant(*adt, *variant, type_args)?;
                self.typed(base, &domain(adt, type_args))?;
                Type::Bool
            }
            PureInst::CollLit {
                kind,
                elem_ty,
                elem,
            } => {
                self.known(elem_ty)?;
                self.typed(elem, elem_ty)?;
                ensure!(kind.has_unit(), "a literal of a kind that has none");
                Type::coll(*kind, [elem_ty.clone()])
            }
            PureInst::Coll { tys, op, args } => {
                self.type_args(tys, op.kind().arity().into())?;
                self.all_typed(args.iter(), op.operand_types(tys).into_iter())?;
                op.result_type(tys)
            }
            PureInst::FunctionCall(fc) => match self.decl(fc.function)? {
                Declaration::Function(f) => {
                    self.type_args(&fc.type_args, f.ty_params)?;
                    ensure!(
                        is_address(&f.ret) || !is_address(ty),
                        "only a function that is an address gives one"
                    );
                    ensure!(
                        fc.opening == Opening::Open || f.body.is_none() || f.opaque,
                        "a closed call of a function that has a body and is not opaque"
                    );
                    let params = f.params.iter().map(|t| t.subst_generics(&fc.type_args));
                    self.all_typed(fc.args.iter(), params)?;
                    f.ret.subst_generics(&fc.type_args)
                }
                _ => return Err("a call of something other than a function".to_string()),
            },
            PureInst::Forall(q) => {
                ensure!(
                    q.ty_binders.count() == 0 || (self.body == Body::Axiom && self.vals.is_empty()),
                    "only the first quantifier of an axiom binds types"
                );
                let outer = self.generics;
                self.generics += q.ty_binders.count();
                self.quantifier(q.binder_base, &q.bound, &q.body.insts, |s| {
                    s.typed(&q.body.res, &Type::Bool)
                })?;
                self.generics = outer;
                Type::Bool
            }
        };
        ensure!(
            result == *ty,
            "the result is a {} and not a {}",
            self.show(&result),
            self.show(ty)
        );
        Ok(())
    }

    /// A quantifier numbers its own values from the next one on, and what is defined in
    /// it is gone behind it. `result` checks what its body results in.
    fn quantifier(
        &mut self,
        base: usize,
        bound: &'a [Type],
        insts: &'a [Inst],
        result: impl FnOnce(&Self) -> Rule,
    ) -> Rule {
        ensure!(
            base == self.vals.len(),
            "a quantifier numbers its values from the next one on"
        );
        for ty in bound {
            self.known(ty)?;
            self.vals.push(Cow::Borrowed(ty));
        }
        let outer = (
            std::mem::replace(&mut self.body, Body::Quantifier),
            std::mem::take(&mut self.perms),
            std::mem::take(&mut self.perm_base),
        );
        let checked = self
            .insts(insts)
            .map_err(|e| format!("{}, at `{}`", e.rule, e.at))
            .and_then(|()| result(self));
        (self.body, self.perms, self.perm_base) = outer;
        self.vals.truncate(base);
        checked
    }

    fn heap_inst(&mut self, hi: &'a HeapInst) -> Rule {
        let snap = |call: &ResourceCall| Type::Snap(call.resource);
        let mut yields = None;
        let (a, b) = match hi {
            HeapInst::Add { base, .. }
            | HeapInst::Sub { base, .. }
            | HeapInst::AddForall { base, .. }
            | HeapInst::SubForall { base, .. }
            | HeapInst::Inhale { base, .. }
            | HeapInst::Exhale { base, .. }
            | HeapInst::Assign(base, _)
            | HeapInst::Label { base } => (base, base),
            HeapInst::Merge { then_h, els_h, .. } => (then_h, els_h),
            HeapInst::Union { a, b } => (a, b),
        };
        self.heap(a)?;
        self.heap(b)?;
        if hi.bind() == Some(&Bind::SelfSlot)
            && let HeapInst::Add { base, .. } | HeapInst::AddForall { base, .. } = hi
        {
            self.is_footprint(base)?;
            self.footprint = HeapVal::Temp(self.heaps.len());
        }
        match hi {
            HeapInst::Add {
                loc, perm, bind, ..
            } => {
                self.perm(perm)?;
                self.bound_to(bind, &self.at_address(loc)?)?;
            }
            HeapInst::Sub {
                loc,
                perm,
                yields_value,
                ..
            } => {
                self.perm(perm)?;
                let held = self.at_address(loc)?;
                yields = yields_value.then(|| Type::Option(Box::new(held)));
            }
            HeapInst::AddForall { q, .. } | HeapInst::SubForall { q, .. } => {
                self.known(&q.loc_ty)?;
                if let Some(bind) = hi.bind() {
                    self.bound_to(bind, &Type::ValueMap(Box::new(q.loc_ty.clone())))?;
                }
                self.quantifier(q.binder_base, &q.bound, &q.body.insts, |s| {
                    s.typed(&q.body.loc, &q.loc_ty)?;
                    s.at_address(&q.body.loc)?;
                    s.perm(&q.body.perm)
                })?;
                // One amount for all locations, so it is not chosen in the body.
                ensure!(
                    !q.body.contains_wc_permission(),
                    "a `wildcard` in the body of a quantified permission, not in front of it"
                );
            }
            HeapInst::Inhale {
                bind, call, perm, ..
            } => {
                self.resource_used(hi, call, perm)?;
                self.bound_to(bind, &snap(call))?;
                yields = Some(Type::Bool);
            }
            HeapInst::Exhale { call, perm, .. } => {
                let r = self.resource_used(hi, call, perm)?;
                yields = hi.yields_val().then(|| snap(call));
                ensure!(
                    r.is_self_framed() == yields.is_some(),
                    "an exhale gives a snapshot exactly when the resource has one"
                );
            }
            HeapInst::Assign(_, a) => {
                self.typed(&a.val, &self.at_address(&a.loc)?)?;
            }
            HeapInst::Merge {
                cond,
                then_h,
                els_h,
            } => {
                self.typed(cond, &Type::Bool)?;
                self.merged(cond, then_h, els_h)?;
            }
            HeapInst::Union { a, b } => self.nothing_in_common(a, b)?,
            HeapInst::Label { .. } => {}
        }
        if hi.produces_heap() {
            self.heaps.push(self.begins(a).min(self.begins(b)));
        }
        if let Some(ty) = yields {
            self.vals.push(Cow::Owned(ty));
        }
        Ok(())
    }

    fn bound_to(&self, bind: &Bind, ty: &Type) -> Rule {
        match bind {
            Bind::Bound(v) => self.typed(v, ty),
            Bind::Fresh | Bind::SelfSlot => Ok(()),
        }
    }

    /// The two heaps of a sum have nothing in common: one was complete before the other was
    /// begun from `empty`. So neither comes from the other, nor do both come from a third one,
    /// and what one of them holds is not counted twice. A heap is a value, so it can be used
    /// again after something was taken from it.
    fn nothing_in_common(&self, a: &HeapVal, b: &HeapVal) -> Rule {
        // A heap and all that it was made from have numbers from where it begins up to its own.
        let before = |h: &HeapVal, other: &HeapVal| match h {
            HeapVal::Empty => true,
            HeapVal::Temp(i) => *i < self.begins(other),
        };
        ensure!(
            before(a, b) || before(b, a),
            "a sum of two heaps, neither of which was complete before the other was begun"
        );
        Ok(())
    }

    fn begins(&self, h: &HeapVal) -> usize {
        match h {
            HeapVal::Empty => self.heaps.len(),
            HeapVal::Temp(i) => self.heaps[*i],
        }
    }

    /// The heap of a join is made of those that the two blocks before it end with.
    fn merged(&self, cond: &Val, then_h: &HeapVal, els_h: &HeapVal) -> Rule {
        let (m, id) = self.block.expect("only a join phase has a merge");
        let of_join = matches!(&m.blocks[id].preds, Preds::Join { cond: c, then_, els }
            if c == cond && m.blocks[*then_].h_out == *then_h && m.blocks[*els].h_out == *els_h);
        ensure!(
            of_join,
            "a merge of other heaps than those the join comes from"
        );
        Ok(())
    }

    /// A resource is applied to arguments of its types. One whose amounts are exact is not
    /// used in a body whose amounts are per share, where even `write` is only a share
    /// ([`Amounts`]). A frame-only exhale takes nothing: it asks for each permission alone, and
    /// not whether they are held together.
    fn resource_used(
        &self,
        hi: &HeapInst,
        call: &ResourceCall,
        perm: &PermVal,
    ) -> Result<&'a Resource, String> {
        let Declaration::Resource(r) = self.decl(call.resource)? else {
            return Err("an inhale or exhale of something other than a resource".to_string());
        };
        self.all_typed(call.args.iter(), r.params.iter().cloned())?;
        self.perm(perm)?;
        let exact = self.program.amounts(self.member) == Amounts::Exact;
        ensure!(
            r.amounts == Amounts::PerShare || (exact && hi.frame_exhale().is_none()),
            "`{}`, whose amounts are exact, where they are per share",
            self.program.name(call.resource)
        );
        Ok(r)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::vmir::{FALSE, FunctionCall, NULL, QuantBody, QuantChunks};

    const PROGRAM: &str = r#"
field f: Int
domain D {
  function k(i: Int): Int
  axiom { forall i: Int :: { k(i) } k(i) == i }
}
domain Pair[T] {
  function pair(t: T): Pair[T]
  function first(p: Pair[T]): T
  axiom { forall t: T :: { pair(t) } first(pair(t)) == t }
}
function pos(i: Int): Int requires i > 0 { i }
function get(x: Ref): Int requires acc(x.f) { x.f }
function next(i: Int): Int ensures result > i { i + 1 }
predicate P(x: Ref) { acc(x.f) }
adt Box[T] { Empty() Full(value: T) }
method m(x: Ref, i: Int, b: Bool) requires acc(x.f)
{
  var v: Int
  if (b) { assume i > 0  v := pos(i)  x.f := 1 }
  v := get(x)
}
"#;

    fn method(p: &mut Program) -> &mut Method {
        let mut methods = p.decls.iter_mut().filter_map(|d| match d {
            Declaration::Method(m) => Some(m),
            _ => None,
        });
        methods.next().unwrap()
    }

    /// The instructions of the block of `m` that holds one like `wanted`, and where.
    fn find(p: &mut Program, wanted: impl Fn(&InstKind) -> bool) -> (&mut Vec<Inst>, usize) {
        let bodies = method(p).blocks.iter_mut().map(|b| &mut b.body);
        let mut found = bodies.filter_map(|insts| {
            let i = insts.iter().position(|i| wanted(&i.kind))?;
            Some((insts, i))
        });
        found.next().unwrap()
    }

    /// The number of the value that comes next at the end of `m`.
    fn next_value(p: &Program) -> usize {
        let Declaration::Method(m) = &p.decls[p.id("m").unwrap()] else {
            unreachable!()
        };
        let insts = m.blocks.iter().flat_map(|b| b.join.iter().chain(&b.body));
        let values = insts.filter(|i| match &i.kind {
            InstKind::Pure(..) => true,
            InstKind::Heap(hi) => hi.yields_val(),
            _ => false,
        });
        values.count()
    }

    /// One instruction more at the end of `m`.
    fn append(p: &mut Program, kind: InstKind) {
        let last = method(p).blocks.last_mut().unwrap();
        last.body.push(Inst::new(PathConds::default(), kind));
    }

    fn assume(fact: Val, export: bool) -> Inst {
        Inst::new(PathConds::default(), InstKind::Assume { fact, export })
    }

    fn resource<'p>(p: &'p mut Program, name: &str) -> &'p mut Vec<Inst> {
        let id = p.id(name).unwrap();
        let Declaration::Resource(r) = &mut p.decls[id] else {
            panic!("{name} is no resource")
        };
        &mut r.body.insts
    }

    /// Break `PROGRAM` with `change`: the rule that contains `rule` rejects it.
    fn rejected(rule: &str, change: impl FnOnce(&mut Program)) {
        let mut p = crate::translate::tests::run(PROGRAM);
        check(&p).unwrap();
        change(&mut p);
        let e = check(&p).expect_err(rule);
        assert!(e.rule.contains(rule), "expected `{rule}`, got `{e}`");
    }

    const IS_ASSERT: fn(&InstKind) -> bool = |k| matches!(k, InstKind::Assert(_));
    const IS_CHECK: fn(&InstKind) -> bool =
        |k| matches!(k, InstKind::Heap(hi) if hi.frame_exhale().is_some());

    #[test]
    fn a_value_is_defined_and_has_the_type_of_its_use() {
        rejected("e999 is used before it is defined", |p| {
            let (insts, i) = find(p, IS_ASSERT);
            insts[i].kind = InstKind::Assert(Val::Temp(999));
        });
        rejected("is a Real and not a Bool", |p| {
            let (insts, i) = find(p, IS_ASSERT);
            insts[i].kind = InstKind::Assert(crate::vmir::write());
        });
        rejected("h999 is used before it is defined", |p| {
            let (insts, i) = find(p, IS_CHECK);
            let InstKind::Heap(HeapInst::Exhale { base, .. }) = &mut insts[i].kind else {
                unreachable!()
            };
            *base = HeapVal::Temp(999);
        });
        rejected("is a Real and not a Bool", |p| {
            let (insts, i) = find(p, IS_ASSERT);
            let one = (crate::vmir::write(), crate::vmir::Polarity::Positive);
            insts[i].pc.conds.push(one);
        });
        rejected("null is a Ref and not a m#requires@snap", |p| {
            let insts = method(p).blocks.iter_mut();
            let insts = insts.flat_map(|b| b.join.iter_mut().chain(&mut b.body));
            let mut binds = insts.filter_map(|i| match &mut i.kind {
                InstKind::Heap(HeapInst::Inhale { bind, .. }) => Some(bind),
                _ => None,
            });
            *binds.next().unwrap() = Bind::Bound(crate::vmir::NULL);
        });
        rejected("h999 is used before it is defined", |p| {
            let (insts, i) = find(p, IS_ASSERT);
            insts[i].heap = Some(HeapVal::Temp(999));
        });
        rejected("a block comes after its predecessors", |p| {
            let last = method(p).blocks.last_mut().unwrap();
            last.preds = Preds::From(BlockId(999));
        });
    }

    #[test]
    fn a_body_holds_only_what_it_can() {
        let misplaced = "not an instruction of this body";
        let bind = |insts: &mut Vec<Inst>, to: Bind| {
            let binds = insts.iter_mut().filter_map(|i| match &mut i.kind {
                InstKind::Heap(HeapInst::Add { bind, .. }) => Some(bind),
                _ => None,
            });
            binds.for_each(|bind| *bind = to.clone());
        };
        for not_its_own in [Bind::Fresh, Bind::Bound(NULL)] {
            rejected(misplaced, |p| bind(resource(p, "P#body"), not_its_own));
        }
        rejected(misplaced, |p| {
            let own = resource(p, "P#body").clone();
            let (insts, _) = find(p, IS_CHECK);
            insts.splice(0..0, own);
        });
        rejected(misplaced, |p| {
            resource(p, "P#body").push(assume(crate::vmir::TRUE, false));
        });
        // Its users are told what it exports. A method has none.
        let mut p = crate::translate::tests::run(PROGRAM);
        resource(&mut p, "P#body").push(assume(crate::vmir::TRUE, true));
        check(&p).unwrap();
        rejected("not an instruction of this body (Method)", |p| {
            append(p, assume(crate::vmir::TRUE, true).kind);
        });
        // A function holds what its precondition gives, and adds nothing.
        rejected(misplaced, |p| {
            let mut add = resource(p, "P#body").clone();
            bind(&mut add, Bind::Bound(NULL));
            let body = function(p, "get").body.as_mut().unwrap();
            body.insts.extend(add);
        });
        let base = HeapVal::Empty;
        for kind in [
            InstKind::Pure(Type::Int, PureInst::Fresh),
            InstKind::Refute(FALSE),
            InstKind::Heap(HeapInst::Label { base }),
            InstKind::Heap(HeapInst::Union { a: base, b: base }),
        ] {
            rejected(misplaced, |p| {
                let inst = Inst::new(PathConds::default(), kind);
                resource(p, "P#body").push(inst);
            });
        }
        rejected(misplaced, |p| {
            let axiom = p.decls.iter_mut().find_map(|d| match d {
                Declaration::Axiom(a) => Some(a),
                _ => None,
            });
            let assert = Inst::new(PathConds::default(), InstKind::Assert(crate::vmir::TRUE));
            axiom.unwrap().body.insts.push(assert);
        });
    }

    #[test]
    fn what_an_inhale_yields_is_assumed_behind_it() {
        // The method inhales its precondition where it is entered.
        fn first_inhale(p: &mut Program) -> (&mut Vec<Inst>, usize) {
            let insts = &mut method(p).blocks[BlockId(0)].join;
            let inhale = |i: &Inst| matches!(i.kind, InstKind::Heap(HeapInst::Inhale { .. }));
            let i = insts.iter().position(inhale).unwrap();
            (insts, i)
        }
        let rule = "an inhale without `assume";
        rejected(rule, |p| {
            let (insts, i) = first_inhale(p);
            insts.remove(i + 1);
        });
        rejected(rule, |p| {
            let (insts, i) = first_inhale(p);
            insts[i + 1] = assume(crate::vmir::TRUE, false);
        });
        rejected(rule, |p| {
            let (insts, i) = first_inhale(p);
            let never = (FALSE, crate::vmir::Polarity::Positive);
            insts[i + 1].pc.conds.push(never);
        });
        rejected(rule, |p| {
            let (insts, i) = first_inhale(p);
            let label = InstKind::Heap(HeapInst::Label {
                base: HeapVal::Empty,
            });
            insts.insert(i + 1, Inst::new(PathConds::default(), label));
        });
    }

    #[test]
    fn a_permission_stays_in_its_block() {
        let ite = |t, e| {
            let ite = InstKind::Perm(PermInst::Ite(crate::vmir::TRUE, t, e));
            Inst::new(PathConds::default(), ite)
        };
        rejected("p0 is used outside its block", |p| {
            let blocks = &mut method(p).blocks;
            let first = ite(PermVal::write(), PermVal::none());
            blocks.first_mut().unwrap().body.push(first);
            let last = ite(PermVal::Temp(0), PermVal::none());
            blocks.last_mut().unwrap().body.push(last);
        });
    }

    /// `Box[Int]`, of `PROGRAM`.
    fn int_box(p: &Program) -> (MemberId, Vec<Type>) {
        (p.id("Box").unwrap(), vec![Type::Int])
    }

    #[test]
    fn an_instruction_takes_and_gives_what_it_says() {
        let one = || Val::Literal(Literal::Int(1.into()));
        // One instruction more, at the end.
        let added = |rule: &str, inst: &dyn Fn(&Program) -> InstKind| {
            rejected(rule, |p| {
                let inst = inst(p);
                append(p, inst);
            })
        };
        let call = |p: &Program, name: &str, args: Vec<Val>| {
            PureInst::FunctionCall(FunctionCall {
                function: p.id(name).unwrap(),
                type_args: vec![],
                args: args.into(),
                export: true,
                opening: Opening::Open,
            })
        };
        let int = |pi| InstKind::Pure(Type::Int, pi);
        added("the result is a Real and not a Int", &|_| {
            int(PureInst::RealCast(one()))
        });
        added("is not an address", &|_| {
            int(PureInst::Deref(HeapVal::Empty, NULL))
        });
        added("is not an address", &|p| {
            let base = next_value(p);
            InstKind::Heap(HeapInst::SubForall {
                base: HeapVal::Empty,
                q: QuantChunks {
                    binder_base: base,
                    bound: [Type::Ref].into(),
                    triggers: [].into(),
                    loc_ty: Type::Ref,
                    wildcard: false,
                    body: QuantBody {
                        insts: vec![],
                        loc: Val::Temp(base),
                        perm: PermVal::none(),
                    },
                }
                .into(),
            })
        });
        added("is not an `Option`", &|_| int(PureInst::OptionUnwrap(NULL)));
        added("0 arguments for 1 parameters", &|p| {
            int(call(p, "pos", vec![]))
        });
        added("a call of something other than a function", &|p| {
            int(call(p, "m", vec![]))
        });
        added("a call of something other than a function", &|p| {
            int(call(p, "P#body", vec![NULL]))
        });
        added("0 arguments for 1 parameters", &|_| {
            int(PureInst::Coll {
                tys: vec![Type::Int].into(),
                op: crate::vmir::SeqOp::Len.into(),
                args: vec![],
            })
        });
        rejected("is a Int and not a Bool", |p| {
            function(p, "pos").ret = Type::Bool;
        });
        added("an inhale or exhale of something other than", &|p| {
            InstKind::Heap(HeapInst::Inhale {
                base: HeapVal::Empty,
                bind: Bind::Fresh,
                call: ResourceCall {
                    resource: p.id("pos").unwrap(),
                    args: vec![one()],
                },
                perm: PermVal::write(),
            })
        });
        added("0 type arguments for 1 type parameters", &|p| {
            int(call(p, "pair", vec![one()]))
        });
        added("2 type arguments for 1 type parameters", &|_| {
            int(PureInst::Coll {
                tys: vec![Type::Int, Type::Int].into(),
                op: crate::vmir::SeqOp::Empty.into(),
                args: vec![],
            })
        });
        added("a literal of a kind that has none", &|_| {
            int(PureInst::CollLit {
                kind: crate::vmir::CollKind::Map,
                elem_ty: Type::Int,
                elem: one(),
            })
        });
        rejected("no field 1", |p| {
            let (adt, type_args) = int_box(p);
            let full = PureInst::AdtCons {
                adt,
                type_args: type_args.clone(),
                variant: 1,
                args: vec![one()],
            };
            let base = Val::Temp(next_value(p));
            let ty = Type::Domain(adt, type_args.clone().into());
            append(p, InstKind::Pure(ty, full));
            let second = PureInst::AdtProj {
                adt,
                type_args,
                variant: 1,
                field: 1,
                base,
            };
            append(p, int(second));
        });
        added("no variant 2", &|p| {
            let (adt, type_args) = int_box(p);
            int(PureInst::AdtCons {
                adt,
                type_args,
                variant: 2,
                args: vec![],
            })
        });
        added("1 arguments for 0 parameters", &|p| {
            let (adt, type_args) = int_box(p);
            int(PureInst::AdtCons {
                adt,
                type_args,
                variant: 0,
                args: vec![one()],
            })
        });
    }

    fn function<'p>(p: &'p mut Program, name: &str) -> &'p mut Function {
        let id = p.id(name).unwrap();
        let Declaration::Function(f) = &mut p.decls[id] else {
            panic!("{name} is no function")
        };
        f
    }

    /// A call may hide the body of an opaque function only.
    #[test]
    fn a_closed_call_is_of_an_opaque_function() {
        let close = |p: &mut Program, opaque| {
            let pos = p.id("pos").unwrap();
            function(p, "pos").opaque = opaque;
            let of_pos = |k: &InstKind| match k {
                InstKind::Pure(_, PureInst::FunctionCall(fc)) => fc.function == pos,
                _ => false,
            };
            let (insts, i) = find(p, of_pos);
            let InstKind::Pure(_, PureInst::FunctionCall(fc)) = &mut insts[i].kind else {
                unreachable!()
            };
            fc.opening = Opening::Closed;
        };
        rejected("a closed call of", |p| close(p, false));
        let mut p = crate::translate::tests::run(PROGRAM);
        close(&mut p, true);
        check(&p).unwrap();
    }

    /// The verifier knows more about these functions than their body or contract says.
    #[test]
    fn a_function_that_is_known_to_be_special_is_not_defined() {
        let defined = "injective or an address has no body or contract";
        rejected(defined, |p| {
            let ret = function(p, "f").ret.clone();
            let pos = function(p, "pos");
            pos.ret = ret;
            pos.requires = None;
        });
        rejected(defined, |p| function(p, "pos").unique = true);
        rejected(defined, |p| function(p, "pos").params.mark_injective(0));
        rejected(defined, |p| {
            let body = function(p, "pos").body.clone();
            function(p, "first").body = body;
        });
        rejected("a `unique` function has no parameters", |p| {
            function(p, "k").unique = true;
        });
        rejected("has a type parameter that its type does not have", |p| {
            let k = function(p, "k");
            (k.unique, k.params, k.ty_params) = (true, vec![].into(), 1.into());
        });
        rejected("has a type parameter that its type does not have", |p| {
            let k = function(p, "k");
            (k.unique, k.params, k.ty_params) = (true, vec![].into(), usize::MAX.into());
        });
        rejected("only a function that is an address gives one", |p| {
            let ty = function(p, "f").ret.clone();
            let call = PureInst::FunctionCall(FunctionCall {
                function: p.id("k").unwrap(),
                type_args: vec![],
                args: vec![Val::Literal(Literal::Int(1.into()))].into(),
                export: true,
                opening: Opening::Open,
            });
            append(p, InstKind::Pure(ty, call));
        });
    }

    #[test]
    fn a_postcondition_fits_its_function() {
        let link = |p: &mut Program, change: &dyn Fn(&mut ContractCall)| {
            change(function(p, "next").ensures.as_mut().unwrap())
        };
        rejected("is a Bool and not a Int", |p| {
            link(p, &|l| l.args[0] = ContractArg::Val(crate::vmir::TRUE))
        });
        rejected("e9 is used before it is defined", |p| {
            link(p, &|l| l.args[0] = ContractArg::Val(Val::Temp(9)))
        });
        rejected("1 arguments for 2 parameters", |p| {
            link(p, &|l| drop(l.args.pop()))
        });
        rejected("result is a Int and not a Bool", |p| {
            let post = function(p, "next").ensures.as_ref().unwrap().member;
            let Declaration::Function(post) = &mut p.decls[post] else {
                unreachable!()
            };
            post.params = vec![Type::Int, Type::Bool].into();
        });
        // The declaration of a postcondition may come after that of its function.
        rejected("a fraction over 0", |p| {
            let address = |p: &mut Program, bound| {
                let Type::Addr { group, .. } = function(p, "f").ret else {
                    unreachable!()
                };
                Type::addr(group, Type::Int, Bound::Bounded(bound))
            };
            let whole = address(p, num::BigRational::from_integer(1.into()));
            let over_0 = address(p, num::BigRational::new_raw(2.into(), 0.into()));
            let next = function(p, "next");
            next.params = vec![whole].into();
            let post = next.ensures.as_ref().unwrap().member;
            let Declaration::Function(post) = &mut p.decls[post] else {
                unreachable!()
            };
            post.params = vec![over_0, Type::Int].into();
        });
        for other in ["pos", "k", "P", "P#body"] {
            rejected("is no postcondition", |p| {
                let other = p.id(other).unwrap();
                link(p, &|l| l.member = other)
            });
        }
    }

    #[test]
    fn a_block_ends_with_a_heap_that_is_there() {
        // The arm that does nothing ends as if it had written `x.f`.
        rejected("a block ends with a heap of its own", |p| {
            let blocks = &mut method(p).blocks;
            let mut arms = blocks.iter().filter_map(|b| match b.preds {
                Preds::Join { then_, els, .. } => Some((then_, els)),
                _ => None,
            });
            let (then_, els) = arms.next_back().unwrap();
            assert!(blocks[els].body.is_empty());
            blocks[els].h_out = blocks[then_].h_out;
        });
        rejected("the first block, and no other", |p| {
            method(p).entry = BlockId(1);
        });
    }

    #[test]
    fn a_heap_can_be_given_back_behind_a_join() {
        // The frame of the loop comes back to a heap that the arms of an `if` have made.
        let program = r#"
field f: Int
method m(x: Ref, b: Bool, c: Bool) requires acc(x.f) {
  while (true) invariant acc(x.f) {
    if (b) { x.f := 1 } else { x.f := 2 }
    if (c) { goto out }
  }
  label out
}
"#;
        check(&crate::translate::tests::run(program)).unwrap();
    }

    #[test]
    fn what_a_resource_adds_is_one_chain() {
        rejected("empty is not the heap with all that", |p| {
            let id = p.id("P#body").unwrap();
            let Declaration::Resource(r) = &mut p.decls[id] else {
                unreachable!()
            };
            r.body.res.0 = HeapVal::Empty;
        });
        rejected("empty is not the heap with all that", |p| {
            let insts = resource(p, "P#body");
            let is_add = |i: &&Inst| matches!(i.kind, InstKind::Heap(HeapInst::Add { .. }));
            let again = insts.iter().find(is_add).unwrap().clone();
            insts.push(again);
        });
    }

    #[test]
    fn names_differ() {
        rejected("two members of one name", |p| {
            function(p, "pos").name = function(p, "get").name;
        });
        rejected("two constructors of one name", |p| {
            let id = p.id("Box").unwrap();
            let Declaration::Adt(adt) = &mut p.decls[id] else {
                unreachable!()
            };
            adt.variants[1].name = adt.variants[0].name;
        });
    }

    /// Whatever is wrong is an error with a rule, also where the program names something
    /// that it does not have.
    #[test]
    fn a_program_names_only_what_it_has() {
        const NONE: MemberId = MemberId(999);
        let int = |pi| InstKind::Pure(Type::Int, pi);
        let absent = "there is no member 999";
        // In an instruction.
        let call = |function, type_args| {
            PureInst::FunctionCall(FunctionCall {
                function,
                type_args,
                args: vec![].into(),
                export: true,
                opening: Opening::Open,
            })
        };
        rejected(absent, |p| append(p, int(call(NONE, vec![]))));
        rejected(absent, |p| {
            append(p, InstKind::Pure(Type::Snap(NONE), PureInst::Fresh))
        });
        rejected(absent, |p| {
            let args = vec![];
            let exhale = HeapInst::Exhale {
                outputs: crate::vmir::ExhaleOutputs::Heap,
                base: HeapVal::Empty,
                call: ResourceCall {
                    resource: NONE,
                    args,
                },
                perm: PermVal::write(),
            };
            append(p, InstKind::Heap(exhale));
        });
        rejected(absent, |p| {
            let cons = PureInst::AdtCons {
                adt: NONE,
                type_args: vec![],
                variant: 0,
                args: vec![],
            };
            append(p, int(cons));
        });
        // In a type, before a caller fills in its type parameters.
        for (rule, ty) in [
            (absent, Type::domain(NONE)),
            ("there is no type parameter 1", Type::Generic(1)),
            (
                "1 type arguments for 2 type parameters",
                Type::Coll(crate::vmir::CollKind::Map, [Type::Int].into()),
            ),
        ] {
            rejected(rule, |p| function(p, "pair").params = vec![ty].into());
        }
        rejected("`m` is no type", |p| {
            let m = p.id("m").unwrap();
            function(p, "pos").ret = Type::domain(m);
        });
        // In a contract.
        rejected(absent, |p| function(p, "pos").requires = Some(NONE));
        rejected("`pos` is no precondition", |p| {
            let own = p.id("pos");
            function(p, "pos").requires = own;
        });
        // A fraction.
        let over_0 = || num::BigRational::new_raw(2.into(), 0.into());
        rejected("a fraction over 0", |p| {
            let amount = Val::Literal(Literal::Real(over_0()));
            let ite = PermInst::Ite(crate::vmir::TRUE, PermVal::Amount(amount), PermVal::none());
            append(p, InstKind::Perm(ite));
        });
        rejected("a fraction over 0", |p| {
            let Type::Addr { bound, .. } = &mut function(p, "f").ret else {
                unreachable!()
            };
            *bound = Bound::Bounded(over_0());
        });
        rejected("a negative limit", |p| {
            let Type::Addr { bound, .. } = &mut function(p, "f").ret else {
                unreachable!()
            };
            *bound = Bound::Bounded(num::BigRational::from_integer((-1).into()));
        });
        // A name.
        let other = |p: &Program| {
            let n = p.interner.len().max(p.groups.len()) + 9;
            <Spur as lasso::Key>::try_from_usize(n).unwrap()
        };
        rejected("a name that the program does not have", |p| {
            let (name, pos) = (other(p), p.id("pos").unwrap());
            function(p, "pos").name = name;
            let e = check(p).unwrap_err();
            assert_eq!(e.member, format!("member {}", pos.0));
        });
        rejected("a group that the program does not have", |p| {
            let group = other(p);
            let ty = Type::addr(group, Type::Int, Bound::Unbounded);
            append(p, InstKind::Pure(ty, PureInst::Fresh));
        });
    }

    /// The error prints an instruction whose trigger names a member that is not there.
    #[test]
    fn an_error_can_print_any_instruction() {
        use crate::vmir::{QuantTrigger, TrigHead, TrigTerm};
        rejected("numbers its values from the next one on", |p| {
            let axioms = p.decls.iter_mut().filter_map(|d| match d {
                Declaration::Axiom(a) => Some(&mut a.body.insts[0].kind),
                _ => None,
            });
            for kind in axioms {
                let InstKind::Pure(_, PureInst::Forall(q)) = kind else {
                    unreachable!()
                };
                q.binder_base += 1;
                q.triggers = [QuantTrigger::new(vec![TrigTerm::App {
                    head: TrigHead::Func(MemberId(999)),
                    type_args: vec![],
                    args: [].into(),
                }])]
                .into();
            }
        });
    }

    #[test]
    fn only_the_first_block_is_always_reached() {
        rejected("the first block, and no other, is always reached", |p| {
            method(p).blocks.last_mut().unwrap().preds = Preds::Entry;
        });
        rejected("the first block, and no other, is always reached", |p| {
            let first = method(p).blocks.first_mut().unwrap();
            let never = (FALSE, crate::vmir::Polarity::Positive);
            first.cube.conds.push(never);
        });
    }

    #[test]
    fn a_quantifier_keeps_its_numbers_and_types_to_itself() {
        /// The instructions of the axiom that binds types, or of the other one.
        fn axiom(p: &mut Program, generic: bool) -> &mut Vec<Inst> {
            let bodies = p.decls.iter_mut().filter_map(|d| match d {
                Declaration::Axiom(a) => Some(&mut a.body.insts),
                _ => None,
            });
            let mut found = bodies.filter(|insts| {
                matches!(&insts[0].kind, InstKind::Pure(_, PureInst::Forall(q))
                    if (q.ty_binders.count() > 0) == generic)
            });
            found.next().unwrap()
        }
        rejected("numbers its values from the next one on", |p| {
            let InstKind::Pure(_, PureInst::Forall(q)) = &mut axiom(p, false)[0].kind else {
                unreachable!()
            };
            q.binder_base += 1;
        });
        rejected("only the first quantifier of an axiom binds types", |p| {
            let insts = axiom(p, true);
            let first = InstKind::Pure(
                Type::Bool,
                PureInst::Binary(BinOp::Eq, crate::vmir::TRUE, crate::vmir::TRUE),
            );
            insts.insert(0, Inst::new(PathConds::default(), first));
        });
        // What it defines is gone behind it.
        rejected("e1 is used before it is defined", |p| {
            let twice = PureInst::Binary(BinOp::Eq, Val::Temp(1), Val::Temp(1));
            let use_it = InstKind::Pure(Type::Bool, twice);
            axiom(p, false).push(Inst::new(PathConds::default(), use_it));
        });
        // Nobody proves or guards what stands in it.
        let added = |kind: InstKind| {
            rejected("not an instruction of this body (Quantifier)", |p| {
                let InstKind::Pure(_, PureInst::Forall(q)) = &mut axiom(p, false)[0].kind else {
                    unreachable!()
                };
                q.body.insts.push(Inst::new(PathConds::default(), kind));
            })
        };
        added(InstKind::Assert(crate::vmir::TRUE));
        added(assume(FALSE, false).kind);
        rejected("not an instruction of this body (Quantifier)", |p| {
            let InstKind::Pure(_, PureInst::Forall(q)) = &mut axiom(p, false)[0].kind else {
                unreachable!()
            };
            let label = InstKind::Heap(HeapInst::Label {
                base: HeapVal::Empty,
            });
            q.body.insts.push(Inst::new(PathConds::default(), label));
        });
    }

    /// The `wildcard` of a quantified permission stands in front of it: not in its body, and
    /// not in an amount that the body computes.
    #[test]
    fn a_wildcard_stands_in_front_of_its_set() {
        let program = |change: &dyn Fn(&mut QuantBody)| {
            let mut p = crate::translate::tests::run(
                r#"
field f: Int
method m(xs: Set[Ref])
{ inhale forall x: Ref :: { x.f } x in xs ==> acc(x.f, wildcard) }
"#,
            );
            let (insts, i) = find(&mut p, |k| {
                matches!(k, InstKind::Heap(HeapInst::AddForall { .. }))
            });
            let InstKind::Heap(HeapInst::AddForall { q, .. }) = &mut insts[i].kind else {
                unreachable!()
            };
            assert!(q.wildcard);
            change(&mut q.body);
            check(&p)
        };
        program(&|_| {}).unwrap();
        let in_the_amount = program(&|body| body.perm = PermVal::Wildcard);
        let in_an_arm = program(&|body| {
            let arms = PermInst::Ite(crate::vmir::TRUE, PermVal::Wildcard, PermVal::none());
            let inst = Inst::new(PathConds::default(), InstKind::Perm(arms));
            body.insts.push(inst);
        });
        for refused in [in_the_amount, in_an_arm] {
            let e = refused.expect_err("a `wildcard` in the body");
            assert!(e.rule.contains("not in front of it"), "{e}");
        }
    }

    #[test]
    fn the_heaps_of_a_sum_have_nothing_in_common() {
        let label = |base| InstKind::Heap(HeapInst::Label { base });
        let sum = |a, b| InstKind::Heap(HeapInst::Union { a, b });
        let made = |p: &mut Program| {
            let insts = method(p).blocks.iter();
            let insts = insts.flat_map(|b| b.join.iter().chain(&b.body));
            let made =
                insts.filter(|i| matches!(&i.kind, InstKind::Heap(hi) if hi.produces_heap()));
            made.count()
        };
        // `n` and `n + 1` are derived from `h0`, and `n + 2` is made from nothing.
        let with = |a: fn(usize) -> usize, b: fn(usize) -> usize| {
            move |p: &mut Program| {
                let n = made(p);
                let first = HeapVal::Temp(0);
                for h in [first, first, HeapVal::Empty] {
                    append(p, label(h));
                }
                append(p, sum(HeapVal::Temp(a(n)), HeapVal::Temp(b(n))));
            }
        };
        let not_apart = "neither of which was complete before the other was begun";
        rejected(not_apart, with(|_| 0, |_| 0));
        rejected(not_apart, with(|n| n, |_| 0));
        rejected(not_apart, with(|_| 0, |n| n));
        rejected(not_apart, with(|n| n, |n| n + 1));
        for apart in [with(|n| n + 1, |n| n + 2), with(|n| n + 2, |n| n + 1)] {
            let mut p = crate::translate::tests::run(PROGRAM);
            apart(&mut p);
            check(&p).unwrap();
        }
        // The sum of two has a part of each.
        rejected(not_apart, |p| {
            let n = made(p);
            with(|n| n + 1, |n| n + 2)(p);
            append(p, sum(HeapVal::Temp(n + 3), HeapVal::Temp(0)));
        });
    }

    #[test]
    fn a_merge_is_that_of_its_join() {
        rejected("a merge of other heaps", |p| {
            let mut joins = method(p).blocks.iter_mut().flat_map(|b| &mut b.join);
            let merge = joins.find_map(|i| match &mut i.kind {
                InstKind::Heap(HeapInst::Merge { then_h, els_h, .. }) => Some((then_h, els_h)),
                _ => None,
            });
            let (then_h, els_h) = merge.unwrap();
            assert_ne!(then_h, els_h);
            std::mem::swap(then_h, els_h);
        });
        rejected("not an instruction of this body (Method)", |p| {
            let (insts, _) = find(p, IS_CHECK);
            let merge = HeapInst::Merge {
                cond: crate::vmir::TRUE,
                then_h: HeapVal::Empty,
                els_h: HeapVal::Empty,
            };
            insts.insert(0, Inst::new(PathConds::default(), InstKind::Heap(merge)));
        });
    }
}
