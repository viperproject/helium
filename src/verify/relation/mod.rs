//! Recognizing **relation axioms** semantically, by truth table.
//!
//! A domain often axiomatizes a binary predicate `R` as a preorder over a fixed
//! hierarchy — Nagini's `issubtype` is the motivating case: ground `extends_`
//! facts, transitivity, reflexivity, a top element `object` and exclusion
//! axioms. Instantiating transitivity by e-matching enumerates pairs and
//! triples of atoms; keeping `R` as a reachability graph is far cheaper. This
//! module is the *recognition* half of that: it decides which axioms are
//! exactly one of the shapes below, for any binary `Bool` domain function,
//! never by name.
//!
//! | [`Shape`] | axiom |
//! |---|---|
//! | `Transitive` | `∀a b c. R(a,b) ∧ R(b,c) ⟹ R(a,c)` |
//! | `Reflexive` | `∀a. R(a,a)` |
//! | `Irreflexive` | `∀a. ¬R(a,a)` |
//! | `Symmetric` | `∀a b. R(a,b) ⟹ R(b,a)` |
//! | `Top` | `∀a. R(a, top())` |
//! | `Bottom` | `∀a. R(bottom(), a)` |
//! | `Minimal` | `∀a. ¬R(a, c())` — nothing is below `c` |
//! | `Maximal` | `∀a. ¬R(c(), a)` — nothing is above `c` |
//! | `Generates` | `∀a b. E(a,b) ⟹ R(a,b)` |
//! | `Antisymmetric` | `∀a b. R(a,b) ∧ a ≠ b ⟹ ¬R(b,a)` |
//! | `Asymmetric` | `∀a b. R(a,b) ⟹ ¬R(b,a)` |
//! | `Trichotomous` | `∀a b. R(a,b) ∨ R(b,a) ∨ a = b` |
//! | `Exclusive` | `∀a b c. E(a,c) ∧ E(b,c) ∧ a ≠ b ⟹ N(a,b) ∧ N(b,a)` |
//! | `Propagates` | `∀a b c. R(a,b) ∧ N(b,c) ⟹ ¬R(a,c)` |
//!
//! # How an axiom is matched
//!
//! The axiom must be one `forall` over 1–3 binders of one type, with a pure
//! body. Its body is **evaluated by the verifier's own evaluator**
//! ([`eval_pure_inst`]) into a fresh e-graph, binders bound to fresh values —
//! so how the translator lowers `&&`, `==>`, `!=` … never matters here. Each
//! candidate shape (over the relation symbols the body calls) is built in the
//! same e-graph as a *template* over the binders, under every binder
//! permutation. The axiom is that shape iff the two formulas agree under
//! **every truth assignment** of their boolean atoms (the maximal non-`ite`
//! boolean subterms: predicate applications, equalities, …):
//!
//! - each assignment unions every atom with `true` or `false` and saturates
//!   under the verifier's rules;
//! - an assignment the e-graph refutes (it goes inconsistent: say `a == b` true
//!   while `R(a,b)` and `R(b,a)` differ) is impossible and skipped;
//! - otherwise both formulas must fold to the same `Bool`. If either does not
//!   fold, the answer is "not recognized".
//!
//! This is sound: treating atoms as independent propositions only adds
//! assignments, and an assignment is dropped only when the (sound) rules
//! refute it. So agreement on all of them is equivalence. It is complete for
//! every propositional respelling — conjunct order, curried implications,
//! `a != b` vs `!(b == a)`, double negation — which a syntactic matcher is not.
//!
//! Recognizing an axiom wrongly is unsound; missing one only costs time. An
//! axiom that is stronger or weaker than a shape (an extra guard, a mixed
//! relation, a reversed conclusion) is not equivalent to it and stays in
//! e-matching.

use crate::dhash::HashMap;
use crate::verify::context::VerifyContext;
use crate::verify::eval::{EvalState, eval_pure_inst};
use crate::verify::func_registry::{FuncRegistry, func_id_for_member};
use crate::verify::lang::Symbolic;
use crate::vmir::{
    Axiom, BinOp, Declaration, Forall, InstKind, Literal, MemberId, Program, PureInst, Type, Val,
};
use std::collections::BTreeMap;
use std::fmt;

mod closure;
mod raise;
#[cfg(test)]
mod tests;

pub(crate) use closure::{Theory, relation_closure_rule};
pub use raise::raise_relations;

/// Above this many atoms an axiom is not tried (2^n saturations).
const MAX_ATOMS: usize = 8;

// ---------------------------------------------------------------------------
// Shapes
// ---------------------------------------------------------------------------

/// One recognized relation axiom. `rel`, `base`, `neg` are binary `Bool`
/// predicates over one type (see [`is_relation_symbol`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Shape {
    /// `R(a,b) ∧ R(b,c) ⟹ R(a,c)`
    Transitive { rel: MemberId },
    /// `R(a,a)`
    Reflexive { rel: MemberId },
    /// `R(a,b) ⟹ R(b,a)`
    Symmetric { rel: MemberId },
    /// `¬R(a,a)`
    Irreflexive { rel: MemberId },
    /// `R(a, top())` for a nullary function `top`.
    Top { rel: MemberId, top: MemberId },
    /// `R(bottom(), a)` for a nullary function `bottom`.
    Bottom { rel: MemberId, bottom: MemberId },
    /// `¬R(a, c())`: `c` is minimal. With `R` a strict total order, `c` is
    /// its (weak) bottom.
    Minimal { rel: MemberId, c: MemberId },
    /// `¬R(c(), a)`: `c` is maximal; dual of `Minimal`.
    Maximal { rel: MemberId, c: MemberId },
    /// `E(a,b) ⟹ R(a,b)`
    Generates { base: MemberId, rel: MemberId },
    /// `R(a,b) ∧ a ≠ b ⟹ ¬R(b,a)`
    Antisymmetric { rel: MemberId },
    /// `R(a,b) ⟹ ¬R(b,a)` — irreflexive and antisymmetric.
    Asymmetric { rel: MemberId },
    /// `R(a,b) ∨ R(b,a) ∨ a = b` — total on distinct elements.
    Trichotomous { rel: MemberId },
    /// `E(a,c) ∧ E(b,c) ∧ a ≠ b ⟹ N(a,b) ∧ N(b,a)` — distinct `E`-siblings
    /// are `N`-related (Nagini: `extends_` siblings are `isnotsubtype`).
    Exclusive { base: MemberId, neg: MemberId },
    /// `R(a,b) ∧ N(b,c) ⟹ ¬R(a,c)` — `N` excludes `R` downwards.
    Propagates { rel: MemberId, neg: MemberId },
}

impl Shape {
    /// Every candidate shape over `arity` binders naming only `rels` (and,
    /// for the constant shapes, one of `consts`), each relation symbol of
    /// `rels` used.
    fn candidates(arity: usize, rels: &[MemberId], consts: &[MemberId]) -> Vec<Shape> {
        let mut out = Vec::new();
        match (arity, rels) {
            (1, [r]) => {
                let rel = *r;
                out.push(Shape::Reflexive { rel });
                out.push(Shape::Irreflexive { rel });
                for &c in consts {
                    out.push(Shape::Top { rel, top: c });
                    out.push(Shape::Bottom { rel, bottom: c });
                    out.push(Shape::Minimal { rel, c });
                    out.push(Shape::Maximal { rel, c });
                }
            }
            (2, [r]) => {
                let rel = *r;
                out.push(Shape::Symmetric { rel });
                out.push(Shape::Antisymmetric { rel });
                out.push(Shape::Asymmetric { rel });
                out.push(Shape::Trichotomous { rel });
            }
            (2, [a, b]) => {
                out.push(Shape::Generates { base: *a, rel: *b });
                out.push(Shape::Generates { base: *b, rel: *a });
            }
            (3, [r]) => out.push(Shape::Transitive { rel: *r }),
            (3, [a, b]) => {
                for (x, y) in [(*a, *b), (*b, *a)] {
                    out.push(Shape::Propagates { rel: x, neg: y });
                    out.push(Shape::Exclusive { base: x, neg: y });
                }
            }
            _ => {}
        }
        out
    }

    /// The shape's formula over the binder values `v`, built in `ctx`.
    fn template(self, ctx: &mut VerifyContext<'_>, v: &[egg::Id]) -> egg::Id {
        let mut t = Builder { ctx };
        match self {
            Shape::Transitive { rel } => {
                let ab = t.app(rel, v[0], v[1]);
                let bc = t.app(rel, v[1], v[2]);
                let ac = t.app(rel, v[0], v[2]);
                let prem = t.and(ab, bc);
                t.implies(prem, ac)
            }
            Shape::Reflexive { rel } => t.app(rel, v[0], v[0]),
            Shape::Irreflexive { rel } => {
                let aa = t.app(rel, v[0], v[0]);
                t.not(aa)
            }
            Shape::Bottom { rel, bottom } => {
                let bottom = t.constant(bottom, &v[0]);
                t.app(rel, bottom, v[0])
            }
            Shape::Minimal { rel, c } => {
                let c = t.constant(c, &v[0]);
                let ac = t.app(rel, v[0], c);
                t.not(ac)
            }
            Shape::Maximal { rel, c } => {
                let c = t.constant(c, &v[0]);
                let ca = t.app(rel, c, v[0]);
                t.not(ca)
            }
            Shape::Asymmetric { rel } => {
                let ab = t.app(rel, v[0], v[1]);
                let ba = t.app(rel, v[1], v[0]);
                let nba = t.not(ba);
                t.implies(ab, nba)
            }
            Shape::Trichotomous { rel } => {
                let ab = t.app(rel, v[0], v[1]);
                let ba = t.app(rel, v[1], v[0]);
                let eq = t.eq(v[0], v[1]);
                let either = t.or(ab, ba);
                t.or(either, eq)
            }
            Shape::Symmetric { rel } => {
                let ab = t.app(rel, v[0], v[1]);
                let ba = t.app(rel, v[1], v[0]);
                t.implies(ab, ba)
            }
            Shape::Top { rel, top } => {
                let top = t.constant(top, &v[0]);
                t.app(rel, v[0], top)
            }
            Shape::Generates { base, rel } => {
                let e = t.app(base, v[0], v[1]);
                let r = t.app(rel, v[0], v[1]);
                t.implies(e, r)
            }
            Shape::Antisymmetric { rel } => {
                let ab = t.app(rel, v[0], v[1]);
                let eq = t.eq(v[0], v[1]);
                let ne = t.not(eq);
                let prem = t.and(ab, ne);
                let ba = t.app(rel, v[1], v[0]);
                let nba = t.not(ba);
                t.implies(prem, nba)
            }
            Shape::Exclusive { base, neg } => {
                let ac = t.app(base, v[0], v[2]);
                let bc = t.app(base, v[1], v[2]);
                let eq = t.eq(v[0], v[1]);
                let ne = t.not(eq);
                let p = t.and(ac, bc);
                let prem = t.and(p, ne);
                let nab = t.app(neg, v[0], v[1]);
                let nba = t.app(neg, v[1], v[0]);
                let concl = t.and(nab, nba);
                t.implies(prem, concl)
            }
            Shape::Propagates { rel, neg } => {
                let ab = t.app(rel, v[0], v[1]);
                let bc = t.app(neg, v[1], v[2]);
                let prem = t.and(ab, bc);
                let ac = t.app(rel, v[0], v[2]);
                let nac = t.not(ac);
                t.implies(prem, nac)
            }
        }
    }
}

/// Builds template formulas in the same node shapes the evaluator produces
/// (they need not match: the truth table decides).
struct Builder<'c, 'a> {
    ctx: &'c mut VerifyContext<'a>,
}

impl Builder<'_, '_> {
    fn lit(&mut self, b: bool) -> egg::Id {
        self.ctx.add(Symbolic::Lit(Literal::Bool(b)))
    }
    fn app(&mut self, f: MemberId, a: egg::Id, b: egg::Id) -> egg::Id {
        self.ctx.add_func_app_id(
            func_id_for_member(f),
            Box::new([]),
            Type::Bool,
            Box::new([a, b]),
        )
    }
    /// The nullary function `f`, of the binders' type (read off `like`).
    fn constant(&mut self, f: MemberId, _like: &egg::Id) -> egg::Id {
        let ty = match &self.ctx.decls[f] {
            Declaration::Function(func) => func.ret.clone(),
            _ => unreachable!("candidate constants are functions"),
        };
        self.ctx
            .add_func_app_id(func_id_for_member(f), Box::new([]), ty, Box::new([]))
    }
    fn ite(&mut self, c: egg::Id, t: egg::Id, e: egg::Id) -> egg::Id {
        self.ctx.add(Symbolic::Ite([c, t, e]))
    }
    fn and(&mut self, a: egg::Id, b: egg::Id) -> egg::Id {
        let f = self.lit(false);
        self.ite(a, b, f)
    }
    fn or(&mut self, a: egg::Id, b: egg::Id) -> egg::Id {
        let t = self.lit(true);
        self.ite(a, t, b)
    }
    fn implies(&mut self, a: egg::Id, b: egg::Id) -> egg::Id {
        let t = self.lit(true);
        self.ite(a, b, t)
    }
    fn not(&mut self, a: egg::Id) -> egg::Id {
        let (f, t) = (self.lit(false), self.lit(true));
        self.ite(a, f, t)
    }
    fn eq(&mut self, a: egg::Id, b: egg::Id) -> egg::Id {
        self.ctx.add(Symbolic::Binary(BinOp::Eq, [a, b]))
    }
}

/// Whether `m` is an abstract binary `Bool` function over one non-generic
/// type: the only kind of predicate a shape may name.
pub fn is_relation_symbol(program: &Program, m: MemberId) -> bool {
    let Some(Declaration::Function(f)) = program.decls.get(m) else {
        return false;
    };
    let params: Vec<&Type> = f.params.iter().collect();
    f.body.is_none()
        && f.requires.is_none()
        && f.ensures.is_none()
        && f.ty_params.count() == 0
        && f.ret == Type::Bool
        && params.len() == 2
        && params[0] == params[1]
}

// ---------------------------------------------------------------------------
// Recognition
// ---------------------------------------------------------------------------

/// The axiom's root quantifier, if the axiom is one `forall` over 1–3 binders
/// of one type whose body is a plain pure stream the truth table can handle
/// (no nested quantifier, no heap read, no gated instruction or `assume`).
fn root_forall(axiom: &Axiom) -> Option<&Forall> {
    let [inst] = axiom.body.insts.as_slice() else {
        return None;
    };
    let InstKind::Pure(_, PureInst::Forall(fa)) = &inst.kind else {
        return None;
    };
    let ok = inst.pc.conds.is_empty()
        && axiom.body.res == Val::Temp(0)
        && fa.binder_base == 0
        && fa.ty_binders.count() == 0
        && (1..=3).contains(&fa.bound.len())
        && fa.bound.iter().all(|t| *t == fa.bound[0])
        && fa.body.insts.iter().all(|i| {
            i.pc.conds.is_empty()
                && matches!(&i.kind, InstKind::Pure(_, pi)
                    if !matches!(pi, PureInst::Forall(_) | PureInst::Deref(..) | PureInst::Perm(..)))
        });
    ok.then_some(fa)
}

/// The relation symbols over `ty` and the nullary constants of type `ty` the
/// body calls, each once, in first-call order — or `None` if the body does
/// anything a shape cannot: call any other function, or use any instruction
/// but `==` and `ite` (the lowering of every connective). This is the cheap
/// syntactic prefilter that keeps most axioms away from the truth table.
fn symbols(program: &Program, fa: &Forall, ty: &Type) -> Option<(Vec<MemberId>, Vec<MemberId>)> {
    let (mut rels, mut consts) = (Vec::new(), Vec::new());
    for inst in &fa.body.insts {
        let InstKind::Pure(_, pi) = &inst.kind else {
            return None;
        };
        match pi {
            PureInst::Binary(BinOp::Eq, ..) | PureInst::Ternary(..) => {}
            PureInst::FunctionCall(fc) => {
                let Declaration::Function(f) = &program.decls[fc.function] else {
                    return None;
                };
                if is_relation_symbol(program, fc.function) && f.params.iter().next() == Some(ty) {
                    push_unique(&mut rels, fc.function);
                } else if f.params.is_empty() && f.ty_params.count() == 0 && f.ret == *ty {
                    push_unique(&mut consts, fc.function);
                } else {
                    return None;
                }
            }
            _ => return None,
        }
    }
    Some((rels, consts))
}

fn permutations(n: usize) -> Vec<Vec<usize>> {
    match n {
        1 => vec![vec![0]],
        2 => vec![vec![0, 1], vec![1, 0]],
        3 => vec![
            vec![0, 1, 2],
            vec![0, 2, 1],
            vec![1, 0, 2],
            vec![1, 2, 0],
            vec![2, 0, 1],
            vec![2, 1, 0],
        ],
        _ => unreachable!("root_forall admits 1..=3 binders"),
    }
}

/// Recognizes the axioms of one program. Holds the function registry the
/// throwaway contexts share.
pub struct Recognizer<'p> {
    program: &'p Program,
    alloc: FuncRegistry,
    no_certs: HashMap<MemberId, std::sync::Arc<crate::verify::cert::FunctionDefinition>>,
}

impl<'p> Recognizer<'p> {
    pub fn new(program: &'p Program) -> Self {
        Self {
            program,
            alloc: FuncRegistry::new(program),
            no_certs: HashMap::default(),
        }
    }

    /// The shape `axiom` is exactly, if any.
    ///
    /// The body is evaluated and saturated once, in one context; each
    /// candidate shape and binder permutation then starts from a clone of that
    /// e-graph.
    pub fn classify(&mut self, axiom: &Axiom) -> Option<Shape> {
        let fa = root_forall(axiom)?;
        let (rels, consts) = symbols(self.program, fa, &fa.bound[0])?;
        let candidates = Shape::candidates(fa.bound.len(), &rels, &consts);
        if candidates.is_empty() {
            return None;
        }

        // A fresh context: no axioms, no function certificates (so a call
        // mints no `%pre` token), only the static rules.
        let p = self.program;
        let mut ctx = VerifyContext::new(&p.interner, &p.decls, &p.groups, &mut self.alloc);
        ctx.fn_certs = Some(&self.no_certs);
        let xs: Vec<egg::Id> = fa
            .bound
            .iter()
            .map(|t| ctx.fresh_symbolic_value(t.clone()))
            .collect();
        let body = eval_body(&mut ctx, fa, &xs)?;
        let lits = (
            ctx.add(Symbolic::Lit(Literal::Bool(true))),
            ctx.add(Symbolic::Lit(Literal::Bool(false))),
        );
        ctx.egraph.rebuild();
        ctx.saturate();
        // A body that folds (a tautology) or has too many atoms is no shape.
        if ctx.is_inconsistent()
            || ctx.egraph[body].data.known().is_some()
            || atoms(&ctx.egraph, &[body]).len() > MAX_ATOMS
        {
            return None;
        }
        let start = ctx.egraph.clone();

        for shape in candidates {
            for perm in permutations(fa.bound.len()) {
                ctx.egraph = start.clone();
                let vs: Vec<egg::Id> = perm.iter().map(|&i| xs[i]).collect();
                if equivalent(&mut ctx, body, shape, &vs, lits) {
                    return Some(shape);
                }
            }
        }
        None
    }
}

/// Whether `body` (already in `ctx`, saturated) is equivalent to `shape`
/// over the binder values `vs`, by truth table. Leaves `ctx.egraph` dirty.
fn equivalent(
    ctx: &mut VerifyContext<'_>,
    body: egg::Id,
    shape: Shape,
    vs: &[egg::Id],
    (tru, fls): (egg::Id, egg::Id),
) -> bool {
    let template = shape.template(ctx, vs);
    ctx.egraph.rebuild();
    ctx.saturate();
    if ctx.is_inconsistent() {
        return false;
    }
    // Every atom of a shape's template matters to it, so a template atom the
    // body never mentions makes them differ: reject before the truth table.
    // (Rejecting is always sound; at worst an axiom stays in e-matching.)
    let atoms = atoms(&ctx.egraph, &[body]);
    if atoms.len() > MAX_ATOMS
        || !self::atoms(&ctx.egraph, &[template])
            .iter()
            .all(|a| atoms.contains(a))
    {
        return false;
    }

    let base = ctx.egraph.clone();
    for mask in 0u32..(1 << atoms.len()) {
        ctx.egraph = base.clone();
        for (i, &atom) in atoms.iter().enumerate() {
            ctx.union(atom, if mask & (1 << i) != 0 { tru } else { fls });
        }
        ctx.egraph.rebuild();
        ctx.saturate();
        if ctx.is_inconsistent() {
            continue; // an impossible assignment
        }
        let known = |id| match ctx.egraph[id].data.known() {
            Some(Literal::Bool(b)) => Some(*b),
            _ => None,
        };
        match (known(body), known(template)) {
            (Some(a), Some(t)) if a == t => {}
            _ => return false,
        }
    }
    true
}

/// Evaluate the root quantifier's body with its binders bound to `xs`.
fn eval_body(ctx: &mut VerifyContext<'_>, fa: &Forall, xs: &[egg::Id]) -> Option<egg::Id> {
    let mut state = EvalState::new();
    for (&x, ty) in xs.iter().zip(fa.bound.iter()) {
        state.push_val(x, ty.clone(), None);
    }
    for inst in &fa.body.insts {
        let InstKind::Pure(ty, pi) = &inst.kind else {
            return None;
        };
        let (id, _) = eval_pure_inst(ctx, &state, ty, pi, &[], None).ok()?;
        state.push_val(id, ty.clone(), None);
    }
    Some(state.get_val(ctx, &fa.body.res))
}

/// The boolean atoms under `roots`: walking down through `ite` nodes from the
/// roots, every class reached that is not already a known `Bool` and holds no
/// `ite`. (Every child of a boolean `ite` is boolean, so so is every atom.)
fn atoms(
    egraph: &egg::EGraph<Symbolic, crate::verify::analysis::ConstFold>,
    roots: &[egg::Id],
) -> Vec<egg::Id> {
    let mut seen = crate::dhash::HashSet::default();
    let mut out = Vec::new();
    let mut stack: Vec<egg::Id> = roots.iter().map(|&r| egraph.find(r)).collect();
    while let Some(c) = stack.pop() {
        let c = egraph.find(c);
        if !seen.insert(c) || egraph[c].data.known().is_some() {
            continue;
        }
        let ites: Vec<[egg::Id; 3]> = egraph[c]
            .nodes
            .iter()
            .filter_map(|n| match n {
                Symbolic::Ite(ch) => Some(*ch),
                _ => None,
            })
            .collect();
        if ites.is_empty() {
            out.push(c);
        } else {
            stack.extend(ites.into_iter().flatten());
        }
    }
    out.sort();
    out
}

// ---------------------------------------------------------------------------
// Per-program summary
// ---------------------------------------------------------------------------

/// What the recognized axioms say about one relation `R`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Relation {
    pub transitive: bool,
    pub reflexive: bool,
    pub symmetric: bool,
    pub antisymmetric: bool,
    pub irreflexive: bool,
    pub asymmetric: bool,
    pub trichotomous: bool,
    /// `R(a, top())` for each of these.
    pub tops: Vec<MemberId>,
    /// `R(bottom(), a)` for each of these.
    pub bottoms: Vec<MemberId>,
    /// `¬R(a, c())` for each of these.
    pub minimal: Vec<MemberId>,
    /// `¬R(c(), a)` for each of these.
    pub maximal: Vec<MemberId>,
    /// `E(a,b) ⟹ R(a,b)` for each `E` here.
    pub generators: Vec<MemberId>,
    /// `R(a,b) ∧ N(b,c) ⟹ ¬R(a,c)` for each `N` here.
    pub excluded_by: Vec<MemberId>,
}

/// The recognized relation axioms of a program.
#[derive(Debug, Clone, Default)]
pub struct RelationAxioms {
    /// Each recognized axiom with its shape, in declaration order.
    pub axioms: Vec<(MemberId, Shape)>,
    /// The relations those shapes describe, keyed by `R`.
    pub relations: BTreeMap<MemberId, Relation>,
    /// `E(a,c) ∧ E(b,c) ∧ a ≠ b ⟹ N(a,b) ∧ N(b,a)`, as `(E, N)` pairs.
    pub exclusions: Vec<(MemberId, MemberId)>,
}

impl RelationAxioms {
    /// The shape of axiom `m`, if it was recognized (and so may leave
    /// e-matching).
    pub fn shape_of(&self, m: MemberId) -> Option<Shape> {
        self.axioms.iter().find(|(a, _)| *a == m).map(|(_, s)| *s)
    }
}

/// Recognize every relation axiom of `program`. Builds throwaway verifier
/// contexts, which reset the per-unit instantiation memo: call it before (or
/// between) units, never inside one.
pub fn extract_relations(program: &Program) -> RelationAxioms {
    let mut rec = Recognizer::new(program);
    let mut out = RelationAxioms::default();
    for (id, decl) in program.decls.iter_enumerated() {
        let Declaration::Axiom(axiom) = decl else {
            continue;
        };
        let Some(shape) = rec.classify(axiom) else {
            continue;
        };
        let rels = &mut out.relations;
        match shape {
            Shape::Transitive { rel } => rels.entry(rel).or_default().transitive = true,
            Shape::Reflexive { rel } => rels.entry(rel).or_default().reflexive = true,
            Shape::Symmetric { rel } => rels.entry(rel).or_default().symmetric = true,
            Shape::Antisymmetric { rel } => rels.entry(rel).or_default().antisymmetric = true,
            Shape::Irreflexive { rel } => rels.entry(rel).or_default().irreflexive = true,
            Shape::Asymmetric { rel } => rels.entry(rel).or_default().asymmetric = true,
            Shape::Trichotomous { rel } => rels.entry(rel).or_default().trichotomous = true,
            Shape::Top { rel, top } => push_unique(&mut rels.entry(rel).or_default().tops, top),
            Shape::Bottom { rel, bottom } => {
                push_unique(&mut rels.entry(rel).or_default().bottoms, bottom)
            }
            Shape::Minimal { rel, c } => push_unique(&mut rels.entry(rel).or_default().minimal, c),
            Shape::Maximal { rel, c } => push_unique(&mut rels.entry(rel).or_default().maximal, c),
            Shape::Generates { base, rel } => {
                push_unique(&mut rels.entry(rel).or_default().generators, base)
            }
            Shape::Propagates { rel, neg } => {
                push_unique(&mut rels.entry(rel).or_default().excluded_by, neg)
            }
            Shape::Exclusive { base, neg } => push_unique(&mut out.exclusions, (base, neg)),
        }
        out.axioms.push((id, shape));
    }
    out
}

fn push_unique<T: PartialEq>(v: &mut Vec<T>, x: T) {
    if !v.contains(&x) {
        v.push(x);
    }
}

// ---------------------------------------------------------------------------
// Display
// ---------------------------------------------------------------------------

/// A [`Shape`] or [`RelationAxioms`] rendered with the program's names.
pub struct Named<'a, T>(pub &'a Program, pub T);

impl fmt::Display for Named<'_, Shape> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let n = |m| self.0.name(m);
        match self.1 {
            Shape::Transitive { rel } => write!(f, "transitive {}", n(rel)),
            Shape::Reflexive { rel } => write!(f, "reflexive {}", n(rel)),
            Shape::Symmetric { rel } => write!(f, "symmetric {}", n(rel)),
            Shape::Antisymmetric { rel } => write!(f, "antisymmetric {}", n(rel)),
            Shape::Irreflexive { rel } => write!(f, "irreflexive {}", n(rel)),
            Shape::Asymmetric { rel } => write!(f, "asymmetric {}", n(rel)),
            Shape::Trichotomous { rel } => write!(f, "trichotomous {}", n(rel)),
            Shape::Top { rel, top } => write!(f, "top {} of {}", n(top), n(rel)),
            Shape::Bottom { rel, bottom } => write!(f, "bottom {} of {}", n(bottom), n(rel)),
            Shape::Minimal { rel, c } => write!(f, "nothing {}-below {}", n(rel), n(c)),
            Shape::Maximal { rel, c } => write!(f, "nothing {}-above {}", n(rel), n(c)),
            Shape::Generates { base, rel } => write!(f, "{} generates {}", n(base), n(rel)),
            Shape::Exclusive { base, neg } => {
                write!(f, "distinct {}-siblings are {}", n(base), n(neg))
            }
            Shape::Propagates { rel, neg } => write!(f, "{} excludes {} downwards", n(neg), n(rel)),
        }
    }
}

impl fmt::Display for Named<'_, &RelationAxioms> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (axiom, shape) in &self.1.axioms {
            writeln!(
                f,
                "axiom {}: {}",
                self.0.name(*axiom),
                Named(self.0, *shape)
            )?;
        }
        Ok(())
    }
}
