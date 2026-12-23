//! The terms of a quantifier's body, which both ways to infer triggers choose
//! from.

use std::collections::BTreeSet;

use super::PureExt;
use crate::dhash::{HashMap, HashSet};
use crate::viper::typed::{
    BinOp, Call, ExtNode, HeapNode, Ident, Literal, MapIndexOp, PureExpKind, ResourceExp,
    ResourceExpKind, SeqIndexOp, TriggerTerm, Type, TypedIdent, TypedPureExp, UnOp,
};

/// The heap an expression is evaluated in.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Heap {
    /// The one the quantifier is evaluated in.
    Own,
    /// That of an `old` or an `unfolding` in the quantifier's body.
    Other,
}

/// What a trigger term applies to its arguments.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) enum Head {
    /// The binder with this index.
    Binder(usize),
    /// A variable of the scope around the quantifier.
    Free(Ident),
    /// An operator that a trigger cannot contain. No two are equal.
    Hole(usize),
    Literal(Literal),
    DomainFunction(Ident),
    Function(Ident),
    AdtConstructor(Ident),
    AdtDestructor(Ident),
    AdtDiscriminator(Ident),
    Read(Ident),
    Cardinality,
    Binary(BinOp),
    SeqLit,
    SetLit,
    MultisetLit,
    /// Its arguments are `k1, v1, k2, v2, ...`.
    MapLit,
    SeqIndex,
    SeqTake,
    SeqDrop,
    SeqSlice,
    SeqUpdate,
    MapLookup,
    MapUpdate,
    MapDomain,
    MapRange,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) struct TermId(usize);

pub(super) struct Term {
    pub(super) head: Head,
    pub(super) ty: Type,
    pub(super) args: Vec<TermId>,
    /// The binders the term mentions.
    pub(super) binders: BTreeSet<usize>,
    /// The holes in the term.
    pub(super) holes: BTreeSet<TermId>,
    /// The number of nodes of the term as a tree.
    pub(super) size: usize,
    /// Whether the term mentions no binder and has a value in every state, so
    /// that it can be evaluated outside of the guards around it.
    constant: bool,
}

/// What an expression is to the trigger around it.
#[derive(Clone, Copy)]
enum Visited {
    Term(TermId),
    /// An operator that no trigger can contain, such as a comparison.
    Forbidden,
    /// No trigger can contain an application of anything to it: it mentions
    /// the binder of a nested quantifier, or a `let` with a forbidden value.
    Unusable,
}

/// The terms of a quantifier's body that a trigger may contain, each stored
/// once, so that equal terms have equal ids and expanding a `let` here does not
/// copy its value.
pub(super) struct Terms<'a> {
    pub(super) bound: &'a [TypedIdent],
    /// Whether `x + e` and `x - e` are terms ([`Self::sum`]) instead of
    /// forbidden.
    sums: bool,
    terms: Vec<Term>,
    ids: HashMap<(Head, Type, Vec<TermId>), TermId>,
    /// What the names bound in the quantifier stand for: a binder of the
    /// quantifier, that of a nested one or the value of a `let`.
    names: HashMap<Ident, Visited>,
    /// The candidates in the order they are found, once per occurrence.
    pub(super) candidates: Vec<TermId>,
    /// The binders that the body mentions, also outside of any term.
    pub(super) mentioned: BTreeSet<usize>,
    /// The number of expressions in the body, as the program states it.
    body_size: usize,
    /// The variables that some terms are written as in a trigger.
    pub(super) written_as: HashMap<TermId, Ident>,
}

impl std::ops::Index<TermId> for Terms<'_> {
    type Output = Term;
    fn index(&self, id: TermId) -> &Term {
        &self.terms[id.0]
    }
}

impl<'a> Terms<'a> {
    /// The terms of `forall bound :: body`.
    pub(super) fn new<Ext: PureExt>(
        bound: &'a [TypedIdent],
        body: &TypedPureExp<Ext>,
        sums: bool,
    ) -> Self {
        let mut terms = Terms {
            bound,
            sums,
            terms: Vec::new(),
            ids: HashMap::default(),
            names: HashMap::default(),
            candidates: Vec::new(),
            mentioned: BTreeSet::new(),
            body_size: 0,
            written_as: HashMap::default(),
        };
        for (i, b) in bound.iter().enumerate() {
            let id = terms.intern(Head::Binder(i), &b.ty, Vec::new());
            terms.names.insert(b.name, Visited::Term(id));
        }
        terms.visit(body, Heap::Own);
        terms
    }

    fn intern(&mut self, head: Head, ty: &Type, args: Vec<TermId>) -> TermId {
        let key = (head, ty.clone(), args);
        if let Some(&id) = self.ids.get(&key) {
            return id;
        }
        let (head, ty, args) = key.clone();
        let mut binders: BTreeSet<usize> = args
            .iter()
            .flat_map(|&a| self[a].binders.iter().copied())
            .collect();
        if let Head::Binder(i) = head {
            binders.insert(i);
        }
        let size = args
            .iter()
            .fold(1usize, |n, &a| n.saturating_add(self[a].size));
        let id = TermId(self.terms.len());
        let mut holes: BTreeSet<TermId> = args
            .iter()
            .flat_map(|&a| self[a].holes.iter().copied())
            .collect();
        if let Head::Hole(_) = head {
            holes.insert(id);
        }
        let total = matches!(
            head,
            Head::Free(_)
                | Head::Literal(_)
                | Head::DomainFunction(_)
                | Head::Cardinality
                | Head::Binary(BinOp::Plus | BinOp::Minus)
        );
        let constant = total && args.iter().all(|&a| self[a].constant);
        self.terms.push(Term {
            head,
            ty,
            args,
            binders,
            holes,
            size,
            constant,
        });
        self.ids.insert(key, id);
        id
    }

    /// Record the candidates in `exp`, and say what `exp` itself is.
    fn visit<Ext: PureExt>(&mut self, exp: &TypedPureExp<Ext>, heap: Heap) -> Visited {
        use PureExpKind as P;
        self.body_size += 1;
        let (head, args): (Head, Vec<&TypedPureExp<Ext>>) = match exp.exp.as_ref() {
            P::Ident(name) => {
                return match self.names.get(name).copied() {
                    Some(visited) => {
                        if let Visited::Term(t) = visited
                            && let Head::Binder(i) = self[t].head
                        {
                            self.mentioned.insert(i);
                        }
                        visited
                    }
                    None => Visited::Term(self.intern(Head::Free(*name), &exp.ty, Vec::new())),
                };
            }
            P::Const(lit) => {
                return Visited::Term(self.intern(Head::Literal(lit.clone()), &exp.ty, Vec::new()));
            }
            P::LetIn { binder, value, exp } => {
                let value = match self.visit(value, heap) {
                    Visited::Forbidden => Visited::Unusable,
                    visited => visited,
                };
                return self.scoped([(*binder, value)], |this| this.visit(exp, heap));
            }
            P::Ext(ext) => match ext.ext_node() {
                ExtNode::Call(call) => (Head::Function(call.name), call.args.iter().collect()),
                ExtNode::Read(base, field) => {
                    let visited = self.visit(base, heap);
                    let Some(base) = self.argument(visited, &base.ty) else {
                        return Visited::Unusable;
                    };
                    let read = self.candidate(Head::Read(Ident(field)), &exp.ty, vec![base]);
                    return match heap {
                        Heap::Own => Visited::Term(read),
                        Heap::Other => Visited::Forbidden,
                    };
                }
                // A function call is the same term inside `old` as outside,
                // because a trigger matches a call in any heap. Only field
                // reads depend on `heap`.
                ExtNode::Old(_, inner) => return self.visit(inner, Heap::Other),
                ExtNode::Unfolding(pred, body) => {
                    self.visit_all(&pred.pred_call.args, heap);
                    self.visit(&pred.perm, heap);
                    self.visit(body, Heap::Other);
                    return Visited::Forbidden;
                }
                ExtNode::Perm(res) => {
                    self.visit_all(super::super::location_args(res), heap);
                    return Visited::Forbidden;
                }
                ExtNode::Forall(q) => {
                    let binders = q.bound.iter().map(|b| (b.name, Visited::Unusable));
                    self.scoped(binders, |this| {
                        this.visit(&q.body, heap);
                        // Stated triggers can mention a binder that the body
                        // does not, but have no candidates. Inferred ones are
                        // terms of the body with their `let`s expanded, which
                        // must not count towards `body_size`.
                        if q.inferred {
                            return;
                        }
                        let found = this.candidates.len();
                        for term in q.triggers.iter().flatten() {
                            match term {
                                TriggerTerm::Exp(e) => {
                                    this.visit(e, heap);
                                }
                                TriggerTerm::Location(res) => {
                                    this.visit_all(super::super::location_args(res), heap)
                                }
                            }
                        }
                        this.candidates.truncate(found);
                    });
                    return Visited::Forbidden;
                }
            },
            P::DomainFunctionCall(call) => {
                (Head::DomainFunction(call.name), call.args.iter().collect())
            }
            P::AdtConstructor(call) => {
                (Head::AdtConstructor(call.name), call.args.iter().collect())
            }
            P::AdtDestructor(e, field) => (Head::AdtDestructor(*field), vec![e]),
            P::AdtDiscriminator(e, variant) => (Head::AdtDiscriminator(*variant), vec![e]),
            P::SeqLit(elems) => (Head::SeqLit, elems.iter().collect()),
            P::SetLit(elems) => (Head::SetLit, elems.iter().collect()),
            P::MultisetLit(elems) => (Head::MultisetLit, elems.iter().collect()),
            P::MapLit(entries) => (
                Head::MapLit,
                entries.iter().flat_map(|(k, v)| [k, v]).collect(),
            ),
            P::SeqIndex(seq, op) => {
                let head = match op {
                    SeqIndexOp::Index(_) => Head::SeqIndex,
                    SeqIndexOp::Take(_) => Head::SeqTake,
                    SeqIndexOp::Drop(_) => Head::SeqDrop,
                    SeqIndexOp::Slice(..) => Head::SeqSlice,
                    SeqIndexOp::Update(..) => Head::SeqUpdate,
                };
                (head, [vec![seq], op.operands()].concat())
            }
            P::MapIndex(map, op) => {
                let head = match op {
                    MapIndexOp::Lookup(_) => Head::MapLookup,
                    MapIndexOp::Update(..) => Head::MapUpdate,
                };
                (head, [vec![map], op.operands()].concat())
            }
            P::MapDomain(map) => (Head::MapDomain, vec![map]),
            P::MapRange(map) => (Head::MapRange, vec![map]),
            P::Unary(UnOp::Cardinality, e) => (Head::Cardinality, vec![e]),
            P::Unary(UnOp::Not | UnOp::Neg, e) => {
                self.visit(e, heap);
                return Visited::Forbidden;
            }
            P::Binary(op, l, r) => match op {
                BinOp::In
                | BinOp::Union
                | BinOp::SetMinus
                | BinOp::Intersection
                | BinOp::Subset
                | BinOp::Concat
                | BinOp::Range => (Head::Binary(op.clone()), vec![l, r]),
                BinOp::Or
                | BinOp::And
                | BinOp::Implies
                | BinOp::Iff
                | BinOp::Eq
                | BinOp::Neq
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::Plus
                | BinOp::Minus
                | BinOp::Mult
                | BinOp::Div
                | BinOp::IntDiv
                | BinOp::Mod => {
                    let operands = (self.visit(l, heap), self.visit(r, heap));
                    if self.sums
                        && exp.ty == Type::Int
                        && let BinOp::Plus | BinOp::Minus = op
                        && let (Visited::Term(l), Visited::Term(r)) = operands
                    {
                        return self.sum(op, l, r);
                    }
                    return Visited::Forbidden;
                }
            },
            P::Ternary { if_, then, else_ } => {
                self.visit(if_, heap);
                self.visit(then, heap);
                self.visit(else_, heap);
                return Visited::Forbidden;
            }
        };
        // Visit every argument, also after an unusable one.
        let args: Vec<Option<TermId>> = args
            .into_iter()
            .map(|a| {
                let visited = self.visit(a, heap);
                self.argument(visited, &a.ty)
            })
            .collect();
        match args.into_iter().collect::<Option<Vec<_>>>() {
            Some(args) => Visited::Term(self.candidate(head, &exp.ty, args)),
            None => Visited::Unusable,
        }
    }

    fn visit_all<Ext: PureExt>(&mut self, exps: &[TypedPureExp<Ext>], heap: Heap) {
        for e in exps {
            self.visit(e, heap);
        }
    }

    /// An application's argument, with a hole for what a trigger cannot
    /// contain. A sum without a binder, such as `n + 1`, is a hole too: there is
    /// nothing to solve it for. `None` if no trigger can contain the application.
    fn argument(&mut self, visited: Visited, ty: &Type) -> Option<TermId> {
        match visited {
            Visited::Term(t) if !self.is_sum(t) || !self[t].binders.is_empty() => Some(t),
            Visited::Term(_) | Visited::Forbidden => {
                let hole = Head::Hole(self.terms.len());
                Some(self.intern(hole, ty, Vec::new()))
            }
            Visited::Unusable => None,
        }
    }

    /// `l + r` or `l - r`, if it can be solved for the only binder in it
    /// ([`super::viper`]) or is constant.
    fn sum(&mut self, op: &BinOp, l: TermId, r: TermId) -> Visited {
        let solvable = |t: TermId| {
            matches!(self[t].head, Head::Binder(_)) || self.is_sum(t) && !self[t].binders.is_empty()
        };
        let constant = |t: TermId| self[t].constant;
        if constant(l) && (constant(r) || solvable(r)) || solvable(l) && constant(r) {
            Visited::Term(self.intern(Head::Binary(op.clone()), &Type::Int, vec![l, r]))
        } else {
            Visited::Forbidden
        }
    }

    pub(super) fn is_sum(&self, t: TermId) -> bool {
        matches!(self[t].head, Head::Binary(BinOp::Plus | BinOp::Minus))
    }

    /// Run `f` with `names` bound, then restore what they stood for.
    fn scoped<R>(
        &mut self,
        names: impl IntoIterator<Item = (Ident, Visited)>,
        f: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let outer: Vec<_> = names
            .into_iter()
            .map(|(name, term)| (name, self.names.insert(name, term)))
            .collect();
        let result = f(self);
        for (name, term) in outer {
            match term {
                Some(term) => self.names.insert(name, term),
                None => self.names.remove(&name),
            };
        }
        result
    }

    /// The application of `head` to `args`, a candidate if it mentions a binder.
    fn candidate(&mut self, head: Head, ty: &Type, args: Vec<TermId>) -> TermId {
        let id = self.intern(head, ty, args);
        if !self[id].binders.is_empty() {
            self.candidates.push(id);
        }
        id
    }

    /// The proper subterms of `term`.
    pub(super) fn subterms(&self, term: TermId) -> HashSet<TermId> {
        let mut seen: HashSet<TermId> = HashSet::default();
        let mut todo = self[term].args.clone();
        while let Some(t) = todo.pop() {
            if seen.insert(t) {
                todo.extend(&self[t].args);
            }
        }
        seen
    }

    /// Whether `term`, written out as a tree, has more than four times as many
    /// nodes as the body. Nested `let`s can make it exponential in the size of
    /// the body (`let v1 == (h(v0, v0)) in let v2 == (h(v1, v1)) in ..`), and
    /// verification takes far longer than linear time in the size of a trigger.
    /// The factor leaves room for a `let` that is used a few times.
    pub(super) fn is_too_large(&self, term: TermId) -> bool {
        self[term].size > self.body_size.saturating_mul(4)
    }

    /// `t` at the root of a trigger.
    pub(super) fn trigger_term<Ext: PureExt>(&self, t: TermId) -> TriggerTerm<Ext> {
        match self[t].head {
            Head::Read(field) => TriggerTerm::Location(ResourceExp(Box::new(
                ResourceExpKind::Field(self.exp(self[t].args[0]), field),
            ))),
            _ => TriggerTerm::Exp(self.exp(t)),
        }
    }

    /// The expression that `t` stands for.
    pub(super) fn exp<Ext: PureExt>(&self, t: TermId) -> TypedPureExp<Ext> {
        use PureExpKind as P;
        let term = &self[t];
        if let Some(&name) = self.written_as.get(&t) {
            return TypedPureExp {
                ty: term.ty.clone(),
                exp: Box::new(P::Ident(name)),
            };
        }
        let mut args = term.args.iter().map(|&a| self.exp::<Ext>(a));
        let mut arg = || args.next().expect("an application has all its arguments");
        let heap = |node| {
            let ext = Ext::lower_heap(node).expect("the body has this node, so its host allows it");
            P::Ext(ext)
        };
        let kind = match &term.head {
            Head::Binder(i) => P::Ident(self.bound[*i].name),
            Head::Free(name) => P::Ident(*name),
            Head::Hole(_) => unreachable!("a hole in a trigger is written as a variable"),
            Head::Literal(lit) => P::Const(lit.clone()),
            &Head::DomainFunction(name) => P::DomainFunctionCall(Call {
                name,
                args: args.collect(),
            }),
            &Head::AdtConstructor(name) => P::AdtConstructor(Call {
                name,
                args: args.collect(),
            }),
            &Head::Function(name) => heap(HeapNode::FunctionCall(Call {
                name,
                args: args.collect(),
            })),
            &Head::Read(field) => heap(HeapNode::Field(arg(), field)),
            &Head::AdtDestructor(field) => P::AdtDestructor(arg(), field),
            &Head::AdtDiscriminator(variant) => P::AdtDiscriminator(arg(), variant),
            Head::Cardinality => P::Unary(UnOp::Cardinality, arg()),
            Head::Binary(op) => P::Binary(op.clone(), arg(), arg()),
            Head::SeqLit => P::SeqLit(args.collect()),
            Head::SetLit => P::SetLit(args.collect()),
            Head::MultisetLit => P::MultisetLit(args.collect()),
            Head::MapLit => P::MapLit((0..term.args.len() / 2).map(|_| (arg(), arg())).collect()),
            Head::SeqIndex => P::SeqIndex(arg(), SeqIndexOp::Index(arg())),
            Head::SeqTake => P::SeqIndex(arg(), SeqIndexOp::Take(arg())),
            Head::SeqDrop => P::SeqIndex(arg(), SeqIndexOp::Drop(arg())),
            Head::SeqSlice => P::SeqIndex(arg(), SeqIndexOp::Slice(arg(), arg())),
            Head::SeqUpdate => P::SeqIndex(arg(), SeqIndexOp::Update(arg(), arg())),
            Head::MapLookup => P::MapIndex(arg(), MapIndexOp::Lookup(arg())),
            Head::MapUpdate => P::MapIndex(arg(), MapIndexOp::Update(arg(), arg())),
            Head::MapDomain => P::MapDomain(arg()),
            Head::MapRange => P::MapRange(arg()),
        };
        TypedPureExp {
            ty: term.ty.clone(),
            exp: Box::new(kind),
        }
    }
}
