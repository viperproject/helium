//! The axioms of the built-in collections, as quantifier recipes that the one `forall` rule
//! (`rewrite::forall_rule`) instantiates.
//!
//! The axioms of `Seq[E]`, `Set[E]`, `Multiset[E]` and `Map[K, V]` are Viper text, one domain
//! each. The text is Silicon's (`dafny_axioms/*.vpr`), which has it from Dafny through Carbon
//! (`LICENSE-dafny.txt`). A comment marks each place where ours differs. The domain is parsed and
//! translated like one of a program, and then read as follows:
//!
//! - **Functions.** A function of the domain is the operation of the collection that
//!   [`meaning`] gives for its name, and its type `$Set[E]` is `Set[E]`. The others are
//!   witnesses: functions that name the element that the axiom says exists, such as
//!   `Set_skolem_member`. The registry mints them, and an instance that is built again finds the
//!   same witness instead of adding another one.
//! - **Equality.** `==` in the text is plain equality. `Set_equal` in a trigger is the typed
//!   equality that a program writes ([`CollOp::is_eq`]). It is only in triggers.
//! - **Conditions.** An axiom `(a ==> b) && (c ==> d)` is cut into one axiom per implication
//!   ([`cut`]), and an instance waits until the condition of its axiom is known in the e-graph
//!   ([`Guard`]). Until then it would say nothing, and only add terms for the next round to match.
//!   A condition that is a term of the trigger is a true-trigger instead: the matcher finds it
//!   only where it is true (`{y in a, a union b}` with `y in a ==> ..`). Z3 gets the whole
//!   implication.
//!
//! A quantifier of a program does not wait like that ([`QuantRecipe::guard`]).

pub(crate) mod value_map;

use crate::dhash::HashMap;
use crate::verify::func_registry::SkolemSig;
use crate::verify::lang::FuncId;
use crate::verify::quant::{Guard, QuantRecipe};
use crate::verify::rewrite::{AxiomInst, AxiomPure, PreparedTerm, PreparedTrigger, TermHead};
use crate::viper::visit::{AstVisitor, AstVisitorMut};
use crate::viper::{self, viper_parser};
use crate::vmir::{
    self, BinOp, CollKind, CollOp, Declaration, Forall, InstKind, Literal, MapOp, MemberId,
    MultisetOp, PureInst, SeqOp, SetOp, TrigHead, TrigTerm, Type, Val,
};

/// One recipe per axiom of the collection `kind`. `witness` mints the functions that name what
/// an axiom says exists.
pub(crate) fn recipes(
    kind: CollKind,
    antecedent_triggers: bool,
    mut witness: impl FnMut(&str, SkolemSig) -> FuncId,
) -> Vec<QuantRecipe> {
    let program = translate(match kind {
        CollKind::Seq => include_str!("seq.vpr"),
        CollKind::Set => include_str!("set.vpr"),
        CollKind::Map => include_str!("map.vpr"),
        CollKind::Multiset => include_str!("multiset.vpr"),
    });
    let mut reader = Reader {
        kind,
        functions: HashMap::default(),
    };
    let (mut domains, mut axioms) = (0, Vec::new());
    for (id, decl) in program.decls.iter_enumerated() {
        let name = program.name(id);
        match decl {
            Declaration::Domain(_) => domains += 1,
            Declaration::Axiom(axiom) => axioms.push(axiom),
            Declaration::Function(f) if f.body.is_none() && !f.unique => {
                let params: Vec<Type> = f.params.iter().map(|t| reader.ty(t)).collect();
                let ret = reader.ty(&f.ret);
                let meaning = match meaning(name) {
                    Some(meaning) => {
                        let tys: Vec<Type> = (0..f.ty_params.count()).map(Type::Generic).collect();
                        let of_meaning = reader.signature(meaning, &tys);
                        assert_eq!((params, ret), of_meaning, "the signature of `{name}`");
                        meaning
                    }
                    None => {
                        assert!(name.contains("skolem"), "`{name}` is no operation");
                        Meaning::Witness(witness(name, SkolemSig { params, ret }))
                    }
                };
                reader.functions.insert(id, meaning);
            }
            _ => panic!("the declaration `{name}` of a collection is not read"),
        }
    }
    assert_eq!(domains, 1, "a collection has one domain");
    let mut out = Vec::new();
    for axiom in axioms {
        let [inst] = &axiom.body.insts[..] else {
            panic!("a collection axiom is one quantifier")
        };
        let InstKind::Pure(_, PureInst::Forall(q)) = &inst.kind else {
            panic!("a collection axiom is one quantifier")
        };
        out.extend(reader.axiom(q, antecedent_triggers));
    }
    out
}

/// The VMIR of the Viper program `text`.
fn translate(text: &str) -> vmir::Program {
    for dropped in ["@", "interpretation"] {
        assert!(!text.contains(dropped), "`{dropped}` is not read");
    }
    let mut program = viper_parser::vpr_program(text).expect("the axioms parse");
    for decl in &program.0 {
        assert_eq!(viper::unsupported::scan_declaration(decl), None);
    }
    let mut idents = viper::IdentCollector::default();
    idents.visit(&mut program);
    let interner = idents.finalize();
    let mut globals = viper::GlobalsCollector::new(&interner);
    globals.visit(&program);
    let globals = globals.finalize().expect("the axioms have distinct names");
    viper::inline_macros(&mut program, &interner).expect("the macros expand");
    viper::disambiguate(&mut program, &interner, &globals).expect("the names are declared");
    let typed = viper::typecheck_program(&mut program, interner, &globals)
        .expect("the axioms are well-typed");
    crate::translate::translate(&typed, &Default::default()).expect("the axioms have a translation")
}

/// What a function of a domain stands for.
#[derive(Clone, Copy)]
enum Meaning {
    Op(CollOp),
    /// The collection of one element.
    Singleton,
    Arithmetic(BinOp),
    Witness(FuncId),
}

/// What the function `name` of Silicon's domains stands for, `None` for a witness.
fn meaning(name: &str) -> Option<Meaning> {
    let op: CollOp = match name {
        "Seq_singleton" | "Set_singleton" | "Multiset_singleton" => {
            return Some(Meaning::Singleton);
        }
        "Seq_add" => return Some(Meaning::Arithmetic(BinOp::AddI)),
        "Seq_sub" => return Some(Meaning::Arithmetic(BinOp::SubI)),

        "Seq_length" => SeqOp::Len.into(),
        "Seq_empty" => SeqOp::Empty.into(),
        "Seq_append" => SeqOp::Concat.into(),
        "Seq_index" => SeqOp::Index.into(),
        "Seq_update" => SeqOp::Update.into(),
        "Seq_take" => SeqOp::Take.into(),
        "Seq_drop" => SeqOp::Drop.into(),
        "Seq_contains" => SeqOp::Contains.into(),
        "Seq_range" => SeqOp::Range.into(),
        "Seq_equal" => SeqOp::Eq.into(),

        "Set_card" => SetOp::Card.into(),
        "Set_empty" => SetOp::Empty.into(),
        "Set_in" => SetOp::Contains.into(),
        "Set_unionone" => SetOp::Add.into(),
        "Set_union" => SetOp::Union.into(),
        "Set_intersection" => SetOp::Intersection.into(),
        "Set_difference" => SetOp::Difference.into(),
        "Set_subset" => SetOp::Subset.into(),
        "Set_equal" => SetOp::Eq.into(),

        "Multiset_card" => MultisetOp::Card.into(),
        "Multiset_empty" => MultisetOp::Empty.into(),
        "Multiset_count" => MultisetOp::Count.into(),
        "Multiset_unionone" => MultisetOp::Add.into(),
        "Multiset_union" => MultisetOp::Union.into(),
        "Multiset_intersection" => MultisetOp::Intersection.into(),
        "Multiset_difference" => MultisetOp::Difference.into(),
        "Multiset_subset" => MultisetOp::Subset.into(),
        "Multiset_equal" => MultisetOp::Eq.into(),

        "Map_card" => MapOp::Card.into(),
        "Map_empty" => MapOp::Empty.into(),
        "Map_apply" => MapOp::Lookup.into(),
        "Map_domain" => MapOp::Domain.into(),
        "Map_values" => MapOp::Range.into(),
        "Map_update" => MapOp::Update.into(),
        "Map_equal" => MapOp::Eq.into(),
        _ => return None,
    };
    Some(Meaning::Op(op))
}

/// Between the order of the operands of `op` in the text and in the operation: `Set_in(x, s)` has
/// the set last, the operation has it first.
fn reorder<T>(op: CollOp, operands: &mut [T]) {
    if op == SetOp::Contains.into() {
        operands.reverse();
    }
}

/// A term over the variables of an axiom. The boolean connectives have the shapes that the
/// translation gives them (`translate::pure_exp`): `!a` is `ite(a, false, true)`, `a && b` is
/// `ite(a, b, false)`, `a || b` is `ite(a, true, b)`, `a ==> b` is `ite(a, b, true)`.
#[derive(Clone, Debug, PartialEq)]
enum STerm {
    Var(usize),
    Lit(Literal),
    Op(CollOp, Box<[Type]>, Vec<STerm>),
    /// The collection of one element, `Seq(e)`, `Set(e)` or `Multiset(e)`.
    Unit(CollKind, Type, Box<STerm>),
    App(FuncId, Box<[Type]>, Vec<STerm>),
    Bin(BinOp, Box<[STerm; 2]>),
    Ite(Box<[STerm; 3]>),
}

fn eq(l: STerm, r: STerm) -> STerm {
    STerm::Bin(BinOp::Eq, Box::new([l, r]))
}
fn ite(c: STerm, t: STerm, e: STerm) -> STerm {
    STerm::Ite(Box::new([c, t, e]))
}
fn truth(b: bool) -> STerm {
    STerm::Lit(Literal::Bool(b))
}
fn implies(a: STerm, b: STerm) -> STerm {
    ite(a, b, truth(true))
}

/// `t1 && .. && tn`, `None` without any.
fn conj(terms: Vec<STerm>) -> Option<STerm> {
    let and = |rest, t| ite(t, rest, truth(false));
    terms.into_iter().rev().reduce(and)
}

/// The conjuncts of `t`.
fn conjuncts(t: STerm, out: &mut Vec<STerm>) {
    match t {
        STerm::Ite(args) if args[2] == truth(false) => {
            let [a, b, _] = *args;
            conjuncts(a, out);
            conjuncts(b, out);
        }
        t => out.push(t),
    }
}

/// An axiom `conditions ==> conclusions`, both conjunctions.
struct Clause {
    conditions: Vec<STerm>,
    conclusions: Vec<STerm>,
}

/// Cut `t` into one clause for each innermost implication: `a ==> (b ==> c) && (d ==> e)` is
/// `a && b ==> c` and `a && d ==> e`. What is no implication stays together.
fn cut(t: STerm, conditions: &[STerm], out: &mut Vec<Clause>) {
    let mut parts = Vec::new();
    conjuncts(t, &mut parts);
    // Whether the last clause is one of plain conjuncts, which the next one joins.
    let mut open = false;
    for part in parts {
        match part {
            // `ite(a, false, true)` is `!a`.
            STerm::Ite(args) if args[2] == truth(true) && args[1] != truth(false) => {
                let [a, b, _] = *args;
                let mut conditions = conditions.to_vec();
                conjuncts(a, &mut conditions);
                cut(b, &conditions, out);
                open = false;
            }
            part => {
                if !open {
                    let conditions = conditions.to_vec();
                    let conclusions = Vec::new();
                    out.push(Clause {
                        conditions,
                        conclusions,
                    });
                    open = true;
                }
                out.last_mut().expect("just added").conclusions.push(part);
            }
        }
    }
}

/// Reads the VMIR of one collection's domain.
struct Reader {
    kind: CollKind,
    functions: HashMap<MemberId, Meaning>,
}

impl Reader {
    fn ty(&self, ty: &Type) -> Type {
        let all = |tys: &[Type]| tys.iter().map(|t| self.ty(t)).collect::<Vec<_>>();
        match ty {
            // The file has one domain, whose type is the collection's.
            Type::Domain(_, args) => Type::coll(self.kind, all(args)),
            Type::Coll(kind, args) => Type::coll(*kind, all(args)),
            Type::Int | Type::Bool | Type::Generic(_) => ty.clone(),
            _ => panic!("a collection axiom mentions the type {ty}"),
        }
    }

    /// The types of the operands and of the result of `meaning` at `tys`, in the order of the text.
    fn signature(&self, meaning: Meaning, tys: &[Type]) -> (Vec<Type>, Type) {
        match meaning {
            Meaning::Op(op) => {
                let tys = op.coll_tys(tys);
                let mut operands = op.operand_types(&tys);
                reorder(op, &mut operands);
                (operands, op.result_type(&tys))
            }
            Meaning::Singleton => (tys.to_vec(), Type::coll(self.kind, tys)),
            Meaning::Arithmetic(_) => (vec![Type::Int, Type::Int], Type::Int),
            Meaning::Witness(_) => unreachable!("a witness has the signature of the text"),
        }
    }

    fn apply(&self, function: MemberId, tys: &[Type], mut args: Vec<STerm>) -> STerm {
        let tys: Box<[Type]> = tys.iter().map(|t| self.ty(t)).collect();
        match self.functions[&function] {
            Meaning::Op(op) => {
                reorder(op, &mut args);
                STerm::Op(op, op.coll_tys(&tys), args)
            }
            Meaning::Singleton => {
                let [e] = <[STerm; 1]>::try_from(args).expect("a singleton has one element");
                STerm::Unit(self.kind, tys[0].clone(), Box::new(e))
            }
            Meaning::Arithmetic(op) => {
                STerm::Bin(op, Box::new(args.try_into().expect("two operands")))
            }
            Meaning::Witness(func) => STerm::App(func, tys, args),
        }
    }

    fn step(&self, temps: &[STerm], step: &PureInst) -> STerm {
        let val = |v: &Val| match v {
            Val::Temp(i) => temps[*i].clone(),
            Val::Literal(l) => STerm::Lit(l.clone()),
        };
        match step {
            PureInst::Binary(op, l, r) => STerm::Bin(*op, Box::new([val(l), val(r)])),
            PureInst::Ternary(c, t, e) => ite(val(c), val(t), val(e)),
            PureInst::FunctionCall(call) => {
                let args = call.args.iter().map(val).collect();
                self.apply(call.function, &call.type_args, args)
            }
            PureInst::Coll { tys, op, args } => {
                let tys = tys.iter().map(|t| self.ty(t)).collect();
                STerm::Op(*op, tys, args.iter().map(val).collect())
            }
            _ => panic!("a collection axiom has a step that is not read yet"),
        }
    }

    fn trigger(&self, t: &TrigTerm) -> STerm {
        match t {
            TrigTerm::Var(i) => STerm::Var(*i),
            TrigTerm::Lit(l) => STerm::Lit(l.clone()),
            TrigTerm::App {
                head,
                type_args,
                args,
            } => {
                let args = args.iter().map(|a| self.trigger(a)).collect();
                match head {
                    TrigHead::Func(f) => self.apply(*f, type_args, args),
                    TrigHead::Coll(op) => {
                        let tys = type_args.iter().map(|t| self.ty(t)).collect();
                        STerm::Op(*op, tys, args)
                    }
                    _ => panic!("a collection axiom has a trigger that is not read yet"),
                }
            }
            TrigTerm::Wild | TrigTerm::Read { .. } => {
                panic!("a collection axiom has a trigger that is not read yet")
            }
        }
    }

    /// The recipes of the axiom `q`, one for each clause.
    fn axiom(&self, q: &Forall, antecedent_triggers: bool) -> Vec<QuantRecipe> {
        assert_eq!(q.binder_base, 0, "an axiom is closed");
        let mut temps: Vec<STerm> = (0..q.bound.len()).map(STerm::Var).collect();
        for inst in &q.body.insts {
            let InstKind::Pure(_, step) = &inst.kind else {
                unreachable!("an axiom is pure")
            };
            temps.push(self.step(&temps, step));
        }
        let Val::Temp(res) = q.body.res else {
            unreachable!("an axiom is no literal")
        };
        let mut clauses = Vec::new();
        cut(temps.swap_remove(res), &[], &mut clauses);
        let groups: Vec<Vec<PreparedTerm>> = (q.triggers.iter())
            .map(|g| {
                let terms = g.terms.iter().map(|t| self.trigger(&t.term));
                terms.map(|t| trigger(&t)).collect()
            })
            .collect();
        let clause = |clause| {
            let bound: Box<[Type]> = q.bound.iter().map(|t| self.ty(t)).collect();
            recipe(
                clause,
                bound,
                q.ty_binders.count(),
                &groups,
                antecedent_triggers,
            )
        };
        clauses.into_iter().map(clause).collect()
    }
}

/// The recipe of `clause`, which binds `bound` and `n_tys` types. With `antecedent_triggers` off no
/// condition counts as a trigger term, and an instance waits for all of them.
fn recipe(
    clause: Clause,
    bound: Box<[Type]>,
    n_tys: usize,
    groups: &[Vec<PreparedTerm>],
    antecedent_triggers: bool,
) -> QuantRecipe {
    let as_trigger = |t: &STerm| antecedent_triggers.then(|| try_trigger(t)).flatten();
    let known: Vec<Option<PreparedTerm>> = clause.conditions.iter().map(as_trigger).collect();
    // The matcher finds it in every group already.
    let in_every_group = |t: &Option<PreparedTerm>| {
        (t.as_ref()).is_some_and(|t| groups.iter().all(|group| group.contains(t)))
    };
    let mut guard = Steps::new(bound.len());
    let conds: Vec<Val> = (clause.conditions.iter().zip(&known))
        .filter(|(_, t)| !in_every_group(t))
        .map(|(t, _)| guard.emit(t))
        .collect();
    let mut body = Steps::new(bound.len());
    let conclusion = conj(clause.conclusions).expect("a clause says something");
    let res = body.emit(&match conj(clause.conditions) {
        Some(condition) => implies(condition, conclusion),
        None => conclusion,
    });
    let prepared = |term: &PreparedTerm| PreparedTrigger {
        must_be: (known.iter().flatten().any(|k| k == term)).then_some(true),
        term: term.clone(),
    };
    QuantRecipe {
        n_caps: 0,
        bound,
        n_tys,
        own_tys: (0..n_tys).collect(),
        groups: (groups.iter().map(|g| g.iter().map(prepared).collect())).collect(),
        insts: body.insts,
        says: vec![res],
        guard: (!conds.is_empty()).then_some(Guard {
            insts: guard.insts,
            conds,
        }),
    }
}

/// The steps of a recipe under construction, in its temp space: the binders first, then one temp
/// per step.
struct Steps {
    n_bound: usize,
    insts: Vec<AxiomInst>,
}

impl Steps {
    fn new(n_bound: usize) -> Self {
        let insts = Vec::new();
        Steps { n_bound, insts }
    }

    /// The value of `t`, adding the steps that build it.
    fn emit(&mut self, t: &STerm) -> Val {
        let step = match t {
            STerm::Var(i) => return Val::Temp(*i),
            STerm::Lit(l) => return Val::Literal(l.clone()),
            STerm::Op(op, tys, args) => {
                assert!(!op.is_eq(), "a body has `==`, not `{op:?}`");
                AxiomPure::Coll {
                    tys: tys.clone(),
                    op: *op,
                    args: args.iter().map(|a| self.emit(a)).collect(),
                }
            }
            STerm::Unit(kind, elem_ty, elem) => AxiomPure::CollLit {
                kind: *kind,
                elem_ty: elem_ty.clone(),
                elem: self.emit(elem),
            },
            STerm::App(func, type_args, args) => AxiomPure::App {
                func: *func,
                type_args: type_args.to_vec(),
                args: args.iter().map(|a| self.emit(a)).collect(),
            },
            STerm::Bin(op, args) => {
                let [l, r] = args.each_ref().map(|a| self.emit(a));
                AxiomPure::Binary(*op, l, r)
            }
            STerm::Ite(args) => {
                let [c, t, e] = args.each_ref().map(|a| self.emit(a));
                AxiomPure::Ternary(c, t, e)
            }
        };
        let step = AxiomInst::Val(step);
        // A term that occurs twice is one step.
        let at = (self.insts.iter().position(|s| *s == step)).unwrap_or_else(|| {
            self.insts.push(step);
            self.insts.len() - 1
        });
        Val::Temp(self.n_bound + at)
    }
}

/// `t` as a trigger pattern.
fn trigger(t: &STerm) -> PreparedTerm {
    try_trigger(t).unwrap_or_else(|| panic!("no trigger: {t:?}"))
}

/// `t` as a trigger pattern, `None` if it has an operator or an `ite`.
fn try_trigger(t: &STerm) -> Option<PreparedTerm> {
    let app = |head, args: &[STerm]| {
        let args = args.iter().map(try_trigger).collect::<Option<_>>()?;
        Some(PreparedTerm::App { head, args })
    };
    match t {
        STerm::Var(i) => Some(PreparedTerm::Bound(*i)),
        STerm::Lit(l) => Some(PreparedTerm::Lit(l.clone())),
        STerm::Op(op, tys, args) => app(TermHead::Coll(tys.clone(), *op), args),
        STerm::Unit(kind, ty, e) => app(
            TermHead::CollLit(*kind, ty.clone()),
            std::slice::from_ref(e),
        ),
        STerm::App(func, type_args, args) => app(
            TermHead::Func {
                func: *func,
                type_args: type_args.clone(),
            },
            args,
        ),
        STerm::Bin(..) | STerm::Ite(..) => None,
    }
}
