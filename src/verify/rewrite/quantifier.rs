//! Pure `forall`s: each is a term, and each distinct one that reaches a graph is
//! compiled into egglog rules that instantiate it.
//!
//! A quantifier `Q[tys](caps)` with trigger group `{f(x, g(c)), h(x)}` is the
//! rule
//!
//! ```text
//! q = Q(tys, caps..), a = f(x, b), b = g(c), d = h(x)
//!     => build the instance at (caps.., x), behind q
//! ```
//!
//! one per group. So trigger matching is a join of egglog's, over every
//! quantifier of that shape in the graph at once, and semi-naive: a match is
//! found when the last of its terms appears. A true- or false-trigger is the same
//! atom with `true` or `false` in its output column.
//!
//! The rule also joins the generation of each term it matches
//! ([`Table::Depth`]), and an instance is one deeper than the deepest. These are
//! the generations of the terms, not of their classes: `tag(A(x))` merged with
//! the literal `1` is as deep as the instance that built it, though its class is
//! that of a term of the program. A match is found again when one of its
//! terms becomes shallower, since that changes the row: one that was too deep
//! may be instantiated then, and an instance that was built is built again,
//! so that what it built is as shallow as its match is now
//! (`Host::built_again`).
//!
//! Too deep is either of two things ([`generation`](crate::verify::egraph::generation)):
//! past [`MAX_GENERATION`] instances in all, or past its trigger set's limit
//! of instances made by that same set
//! ([`RecipeTable::limits`](crate::verify::quant::RecipeTable::limits)).
//!
//! [`open_goal`] is the other direction, for a quantifier to be proved.

use std::sync::Arc;

use egglog_bridge::EGraph as Db;
use egglog_core_relations::ExternalFunctionId;
use indexmap::IndexMap;
use rustc_hash::FxBuildHasher;
use smallvec::SmallVec;

use super::recipe::{Body, Operand, Step, operand};
use super::{MAX_GENERATION, applied};
use crate::dhash::{HashMap, HashSet};
use crate::verify::egraph::generation::{GenerationId, TriggerSet};
use crate::verify::egraph::symbols::{Head, HeadId, LitId, Symbols, TysId, ValueId};
use crate::verify::egraph::{
    Builder, EGraph, FALSE, Host, Id, Node, Phase, Rows, Rule, TRUE, Table, Term, action,
    primitive, words,
};
use crate::verify::lang::{FuncId, RecipeId};
use crate::verify::quant::{QuantRecipe, SetLimit};
use crate::verify::{qp_trace, stats};
use crate::vmir::{BinOp, CollKind, CollOp, Literal, Type};

/// The head of a trigger application, resolved to what the e-graph speaks.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum TermHead {
    /// A `FuncApp` with this function and type payload.
    Func {
        func: FuncId,
        type_args: Box<[Type]>,
    },
    /// A `Symbolic::Coll` of these collection type arguments and operation.
    Coll(Box<[Type]>, CollOp),
    /// A `Symbolic::CollLit` of this kind and element type.
    CollLit(CollKind, Type),
}

impl TermHead {
    fn parts(&self) -> (Head, &[Type]) {
        match self {
            TermHead::Func { func, type_args } => (Head::Func(*func), type_args),
            TermHead::Coll(tys, op) => (Head::Coll(*op), tys),
            TermHead::CollLit(kind, ty) => (Head::CollLit(*kind), std::slice::from_ref(ty)),
        }
    }
}

/// One trigger pattern term, with every head resolved. The `vmir::TrigTerm`
/// grammar, flattened to what the e-graph speaks: an `App` matches a term of its
/// head with the same arity, whose argument classes match `args` recursively.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum PreparedTerm {
    Bound(usize),
    Capture(usize),
    Lit(Literal),
    /// Any e-class ([`vmir::TrigTerm::Wild`](crate::vmir::TrigTerm::Wild)).
    Wild,
    App {
        head: TermHead,
        args: Vec<PreparedTerm>,
    },
}

/// One top-level term of a prepared trigger group: its pattern, and whether
/// it is a **true-trigger** or **false-trigger**
/// ([`vmir::TriggerTerm`](crate::vmir::TriggerTerm)), which matches only an
/// application the e-graph knows to have that value.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) struct PreparedTrigger {
    pub(crate) term: PreparedTerm,
    pub(crate) must_be: Option<bool>,
}

impl PreparedTrigger {
    /// An ordinary term, which matches whatever its application's value.
    pub(crate) fn any(term: PreparedTerm) -> Self {
        PreparedTrigger {
            term,
            must_be: None,
        }
    }
}

/// A [`QuantRecipe`] as the rules use it: the body and guard with their symbols
/// interned. The triggers become rules ([`install_quantifier`]).
pub(crate) struct CompiledRecipe {
    /// Captures and binders: the leading temps of the body.
    n_seed: usize,
    n_caps: usize,
    own_tys: Vec<usize>,
    body: Body,
    res: Operand,
    /// The steps and the conjuncts of the condition an instance waits for.
    guard: Option<(Body, Box<[Operand]>)>,
    /// [`RecipeTable::limits`](crate::verify::quant::RecipeTable::limits).
    limits: Box<[SetLimit]>,
    /// The recipe its trigger sets are counted as
    /// ([`RecipeTable::quantifier`](crate::verify::quant::RecipeTable::quantifier)).
    counted_as: RecipeId,
}

impl CompiledRecipe {
    pub(crate) fn compile(
        symbols: &Symbols,
        recipe: &QuantRecipe,
        limits: &[SetLimit],
        counted_as: RecipeId,
    ) -> Self {
        Self {
            limits: limits.into(),
            counted_as,
            n_seed: recipe.n_caps + recipe.bound.len(),
            n_caps: recipe.n_caps,
            own_tys: recipe.own_tys.clone(),
            body: Body::compile(symbols, &recipe.insts),
            res: operand(symbols, &recipe.res),
            guard: recipe.guard.as_ref().map(|g| {
                let conds = g.conds.iter().map(|c| operand(symbols, c)).collect();
                (Body::compile(symbols, &g.insts), conds)
            }),
        }
    }
}

pub(crate) struct Prims {
    /// `(pattern, types, payload) -> payload`: the type payload of a generic
    /// quantifier after matching the types of one trigger application.
    match_types: ExternalFunctionId,
    /// `(recipe, payload, types, group, captures.., binders.., generations..)`:
    /// the types the quantifier was built with, then those the match fixed, and
    /// the index of the trigger group that matched.
    instantiate: ExternalFunctionId,
}

impl Prims {
    pub(crate) fn register(db: &mut Db, symbols: &Arc<Symbols>) -> Self {
        let symbols = Arc::clone(symbols);
        Self {
            match_types: primitive(db, move |args| {
                let [pattern, ground, payload] = words(args);
                symbols
                    .match_types(TysId(pattern), TysId(ground), TysId(payload))
                    .map(|t| t.0)
            }),
            instantiate: action(db, |act, args| {
                let [rid, payload, tys, group, args @ ..] = args else {
                    unreachable!()
                };
                let rid = RecipeId(rid.index());
                let mut b = act.builder();
                let symbols = Arc::clone(b.host.symbols());
                let recipe = symbols.recipe(rid);
                let (seed, generations) = args.split_at(recipe.n_seed);
                // The quantifier's own is among them.
                let deepest = generations.iter().fold(GenerationId::INPUT, |deepest, g| {
                    symbols.generation_max(deepest, GenerationId(g.0))
                });
                let set = TriggerSet {
                    recipe: recipe.counted_as,
                    group: group.0,
                };
                let limit = recipe.limits[group.index()];
                // What the instance would be. One that is too deep is never
                // built, and its generation need not be interned.
                let (depth, by_set) = symbols.generation_depth_and_count(deepest, set);
                let past_limit = limit.is_some_and(|limit| by_set + 1 > limit.get());
                if depth + 1 > MAX_GENERATION || past_limit {
                    // Found again should one of the terms become shallower.
                    stats::bump(|s| s.inst_deferred += 1);
                    return;
                }
                // A quantifier that binds no value (a generic axiom's, over
                // its type parameters alone) states its body at a type. The
                // term that showed the type is not on the way to what the
                // body says: its counts would be held against every instance
                // of the body's own quantifiers at that type.
                let deepest = if recipe.n_seed == 0 {
                    symbols.generation_uncounted(deepest)
                } else {
                    deepest
                };
                let counted = limit.is_some().then_some(set);
                let generation = symbols.instance_generation(deepest, counted);
                // Looked up here, not matched: one table less to join for every
                // quantifier.
                let mut quantifier = vec![Id(symbols.head(Head::Forall(rid)).0), *payload];
                quantifier.extend_from_slice(&seed[..recipe.n_caps]);
                let quantifier = b
                    .rows
                    .get(Table::App(recipe.n_caps), &quantifier)
                    .expect("a term with a generation has a class");
                let m = Match {
                    rid,
                    quantifier,
                    tys: TysId(tys.0),
                    seed,
                };
                if let Err(read) = m.instantiate(&mut b, generation) {
                    b.host.waiting.add(&symbols, &m, generation, read);
                }
            }),
        }
    }
}

// ---- Compiling triggers ---------------------------------------------------------

/// The variables of one group's rule.
struct Group {
    caps: Vec<Term>,
    binders: Vec<Option<Term>>,
    /// The generations of the terms a match goes through.
    generations: Vec<Term>,
    /// The types matched by each distinct generic pattern. Two applications with
    /// the same pattern have the same types in every match, so they share the
    /// variable.
    generic: HashMap<TysId, Term>,
}

impl Group {
    /// The variable or constant `term` matches, with the atoms that say so.
    fn term(&mut self, r: &mut Rule<'_>, symbols: &Symbols, term: &PreparedTerm) -> Term {
        match term {
            PreparedTerm::Bound(i) => self.binders[*i].get_or_insert_with(|| r.class()).clone(),
            PreparedTerm::Capture(c) => self.caps[*c].clone(),
            PreparedTerm::Wild => r.class(),
            PreparedTerm::Lit(lit) => {
                let lit = r.sym(symbols.lit(lit).0);
                let class = r.class();
                r.row(Table::Lit, &[lit, class.clone()]);
                class
            }
            PreparedTerm::App { .. } => {
                let class = r.class();
                self.app(r, symbols, term, Some(&class));
                class
            }
        }
    }

    /// The atoms that match the application `term`, in class `class` if it
    /// matters which.
    fn app(
        &mut self,
        r: &mut Rule<'_>,
        symbols: &Symbols,
        term: &PreparedTerm,
        class: Option<&Term>,
    ) {
        let PreparedTerm::App { head, args } = term else {
            panic!("only an application can be a trigger");
        };
        let (head, tys) = head.parts();
        let pattern = symbols.tys(tys);
        let tys = if tys.iter().all(is_ground) {
            r.sym(pattern.0)
        } else {
            self.generic
                .entry(pattern)
                .or_insert_with(|| r.symbol())
                .clone()
        };
        let mut row = vec![r.sym(symbols.head(head).0), tys];
        for arg in args {
            let arg = self.term(r, symbols, arg);
            row.push(arg);
        }
        self.generations.push(applied(r, row, class));
    }
}

/// How many arguments the applications in `term` have.
fn arities(term: &PreparedTerm, out: &mut Vec<usize>) {
    if let PreparedTerm::App { args, .. } = term {
        out.push(args.len());
        args.iter().for_each(|a| arities(a, out));
    }
}

/// Install the rules that instantiate every quantifier of the recipe `rid`.
pub(crate) fn install_quantifier(g: &mut EGraph, rid: RecipeId) {
    let symbols = Arc::clone(g.symbols());
    symbols.recipe(rid);
    let table = Arc::clone(symbols.recipe_table());
    let table = table.read().expect("recipe table lock");
    let recipe = table.get(rid);
    let prims = g.prims();

    let mut used = vec![recipe.n_caps];
    for trigger in recipe.groups.iter().flatten() {
        arities(&trigger.term, &mut used);
    }
    used.into_iter().for_each(|n| g.ensure_arity(n));

    // The quantifier may be in the graph already, as a recipe with other
    // limits: whatever is known of one is known of the other.
    if let Some(earlier) = g.state_as(table.quantifier(rid), rid) {
        g.rule(Phase::Fold, "forall-other-depths", |r| {
            let payload = r.symbol();
            let caps: Vec<Term> = (0..recipe.n_caps).map(|_| r.class()).collect();
            let node = |r: &mut Rule<'_>, rid: RecipeId| {
                let mut row = vec![r.sym(symbols.head(Head::Forall(rid)).0), payload.clone()];
                row.extend(caps.iter().cloned());
                let class = r.class();
                row.push(class.clone());
                r.row(Table::App(recipe.n_caps), &row);
                class
            };
            let this = node(r, rid);
            let that = node(r, earlier);
            r.union(&this, &that);
        });
    }

    for (index, group) in recipe.groups.iter().enumerate() {
        let mut covered = vec![false; recipe.bound.len()];
        group.iter().for_each(|t| binders(&t.term, &mut covered));
        if group.is_empty() || covered.contains(&false) {
            // Never a complete match.
            continue;
        }
        g.rule(Phase::Instantiate, "forall-instantiate", |r| {
            let payload = r.symbol();
            let caps: Vec<Term> = (0..recipe.n_caps).map(|_| r.class()).collect();
            let mut row = vec![r.sym(symbols.head(Head::Forall(rid)).0), payload.clone()];
            row.extend(caps.iter().cloned());
            let generation = applied(r, row, None);

            let mut vars = Group {
                caps,
                binders: vec![None; recipe.bound.len()],
                generations: vec![generation],
                generic: HashMap::default(),
            };
            for trigger in group {
                let class = match trigger.must_be {
                    Some(true) => Some(r.the(TRUE)),
                    Some(false) => Some(r.the(FALSE)),
                    None => None,
                };
                vars.app(r, &symbols, &trigger.term, class.as_ref());
            }
            // A generic quantifier's open type parameters are fixed by the types
            // of the applications matched.
            let mut tys = payload.clone();
            let mut generic: Vec<(TysId, Term)> = vars.generic.into_iter().collect();
            generic.sort_by_key(|(pattern, _)| *pattern);
            for (pattern, ground) in generic {
                let fixed = r.symbol();
                let pattern = r.sym(pattern.0);
                r.prim(
                    prims.quantifier.match_types,
                    &[pattern, ground, tys, fixed.clone()],
                );
                tys = fixed;
            }
            let mut row = vec![r.sym(rid.0 as u32), payload, tys, r.sym(index as u32)];
            row.extend(vars.caps);
            row.extend(vars.binders.into_iter().flatten());
            row.extend(vars.generations);
            r.run(prims.quantifier.instantiate, &row);
        });
    }
}

/// Mark the binders `term` mentions.
fn binders(term: &PreparedTerm, covered: &mut [bool]) {
    match term {
        PreparedTerm::Bound(i) => covered[*i] = true,
        PreparedTerm::App { args, .. } => args.iter().for_each(|a| binders(a, covered)),
        PreparedTerm::Capture(_) | PreparedTerm::Lit(_) | PreparedTerm::Wild => {}
    }
}

/// Whether `t` mentions no type parameter.
fn is_ground(t: &Type) -> bool {
    let mut g = HashSet::default();
    t.collect_generics(&mut g);
    g.is_empty()
}

// ---- Instantiating ------------------------------------------------------------------

/// A trigger match.
#[derive(Clone, Copy)]
struct Match<'a> {
    rid: RecipeId,
    /// The quantifier's own class.
    quantifier: Id,
    tys: TysId,
    /// The captures, then the binders.
    seed: &'a [Id],
}

impl Match<'_> {
    /// Build the instance and state it behind the quantifier: `quantifier ==>
    /// body`. So instantiating is sound whether or not the quantifier holds. If
    /// its guard does not hold yet, what that depended on.
    fn instantiate<R: Rows>(
        &self,
        b: &mut Builder<'_, R>,
        generation: GenerationId,
    ) -> Result<(), GuardReads> {
        let symbols = Arc::clone(b.host.symbols());
        let recipe = symbols.recipe(self.rid);
        let mut vals: Vec<Id> = self.seed.iter().map(|&c| b.host.find(c)).collect();
        let mut key = vec![Id(self.rid.0 as u32), Id(self.tys.0)];
        key.extend_from_slice(&vals);
        // An instance built already needs neither its guard nor a build,
        // unless its match is shallower now: then so is what it builds.
        let before = b.host.taken_at(&key);
        if before.is_some_and(|at| !symbols.generation_shallower(generation, at)) {
            stats::bump(|s| {
                s.inst_matches += 1;
                s.inst_memo_hits += 1;
            });
            return Ok(());
        }
        stats::bump(|s| s.inst_matches += 1);
        // The guard of an instance that was built held then, and still does.
        if before.is_none()
            && let Some((steps, conds)) = &recipe.guard
            && let Err(read) = guard_holds(b, steps, conds, &vals, self.tys)
        {
            stats::bump(|s| s.inst_guard_skips += 1);
            return Err(read);
        }
        b.host.take_at(&key, generation);
        let tys = symbols.types(self.tys);
        // Each group, with what the payload already fixes, binds every type
        // parameter this level uses (translation-enforced, `check_typed`); one
        // only a nested quantifier uses may stay open.
        assert!(
            recipe.own_tys.iter().all(|&i| is_ground(&tys[i])),
            "a trigger match of a generic quantifier must fix the types it uses"
        );
        let depth = symbols.generation_depth(generation);
        if qp_trace::wants_instances(self.rid) {
            let binders = &vals[recipe.n_caps..];
            qp_trace::record_instance(b.host, self.rid, binders, depth);
        }
        stats::bump(|s| s.inst_generation_peak = s.inst_generation_peak.max(depth.into()));

        // Every term the instance adds is made at its generation. A token in the
        // body is assumed only behind the quantifier, like the instance itself.
        let outer = std::mem::replace(&mut b.host.building, generation);
        recipe
            .body
            .build(b, self.tys, &mut vals, Some(self.quantifier));
        let res = b.operand(&vals, recipe.res);
        let fact = b.implies(self.quantifier, res);
        b.assume(fact);
        b.host.building = outer;
        Ok(())
    }
}

/// Replace the goal `quantifier`, the id a quantifier was built as, by its
/// body at binders of which nothing is known: fresh values, one per binder. If
/// the result is true, so is the quantifier. `None` for a quantifier whose type
/// parameters are still open, which is a schema and has no body to prove.
///
/// The body is built as [`Match::instantiate`] builds an instance, but not
/// behind the quantifier, whose truth is the question. So the tokens of its
/// calls are assumed under the body's own conditions alone. That is sound
/// where the quantifier is well-formed: there the precondition of every call
/// in it holds at any binders under those conditions (`eval::check_forall_wd`).
///
/// A goal is well-formed where it is asked. So is a quantifier the goal is only
/// known to equal: whatever says so (an assumption, the body of a function whose
/// precondition holds) says it where the quantifier was checked, and an
/// axiom calls no function that has a precondition.
///
/// What this adds is as deep as the goal, not one deeper: a goal of the input
/// becomes terms of the input, on which the program's quantifiers have their
/// whole allowance. So generations do not stop a caller from opening quantifiers
/// for ever where opening one brings about the next. The caller has to bound that.
pub(crate) fn open_goal(g: &mut EGraph, quantifier: Id) -> Option<Id> {
    let symbols = Arc::clone(g.symbols());
    let mut b = g.builder();
    let Node::App(head, tys, caps) = b.host.node(quantifier) else {
        panic!("only a quantifier can be opened");
    };
    let Head::Forall(rid) = symbols.head_of(head) else {
        panic!("only a quantifier can be opened");
    };
    if !symbols.types(tys).iter().all(is_ground) {
        return None;
    }
    let mut vals: Vec<Id> = caps.iter().map(|&c| b.host.find(c)).collect();
    let generation = b.host.generation(quantifier);
    let recipe = symbols.recipe(rid);
    let outer = std::mem::replace(&mut b.host.building, generation);
    for _ in recipe.n_caps..recipe.n_seed {
        vals.push(b.host.new_fresh());
    }
    recipe.body.build(&mut b, tys, &mut vals, None);
    let body = b.operand(&vals, recipe.res);
    b.host.building = outer;
    Some(body)
}

/// What the answer of a guard depends on: it may hold once any of it is
/// different.
#[derive(Clone, Default, Debug)]
struct GuardReads {
    /// The classes it went through, by their roots then, with their values.
    classes: SmallVec<[(Id, ValueId); 4]>,
    /// If it looked for a term that is not there: how many terms and unions there
    /// were. Only a new one of either can make such a term appear.
    missing: Option<[usize; 2]>,
}

impl GuardReads {
    fn class(&mut self, host: &Host, class: Id) {
        let read = (host.find(class), host.value(class));
        if !self.classes.contains(&read) {
            self.classes.push(read);
        }
    }

    fn size(host: &Host) -> [usize; 2] {
        [host.len(), host.absorbed().len()]
    }

    fn changed(&self, host: &Host) -> bool {
        self.missing.is_some_and(|then| then != Self::size(host))
            || self
                .classes
                .iter()
                .any(|&(id, value)| host.find(id) != id || host.value(id) != value)
    }
}

/// The matches whose guard did not hold, in the order they were found, each with
/// the generation of its instance. egglog reports a match once, so they are kept
/// here, and looked at again every round.
#[derive(Clone, Default)]
pub(crate) struct Waiting {
    matches: IndexMap<OwnedMatch, (GenerationId, GuardReads), FxBuildHasher>,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct OwnedMatch {
    rid: RecipeId,
    quantifier: Id,
    tys: TysId,
    /// Inline up to the size of nearly every match: a copy of a graph copies
    /// these.
    seed: SmallVec<[Id; 8]>,
}

impl OwnedMatch {
    fn borrow(&self) -> Match<'_> {
        Match {
            rid: self.rid,
            quantifier: self.quantifier,
            tys: self.tys,
            seed: &self.seed,
        }
    }
}

impl Waiting {
    /// A match found again becomes as shallow as it is found now, if that is
    /// no deeper in any respect. Of two that differ both ways the first
    /// stays, as for a term that is built again (`Host::built_again`).
    fn add(
        &mut self,
        symbols: &Symbols,
        m: &Match<'_>,
        generation: GenerationId,
        read: GuardReads,
    ) {
        let m = OwnedMatch {
            rid: m.rid,
            quantifier: m.quantifier,
            tys: m.tys,
            seed: m.seed.into(),
        };
        let waits = self.matches.entry(m).or_insert((generation, read.clone()));
        if symbols.generation_shallower(generation, waits.0) {
            waits.0 = generation;
        }
        waits.1 = read;
    }
}

/// Build the instances that had to wait and no longer do.
pub(crate) fn retry_waiting<R: Rows>(b: &mut Builder<'_, R>) {
    let mut matches = std::mem::take(&mut b.host.waiting.matches);
    matches.retain(|m, (generation, read)| {
        if !read.changed(b.host) {
            return true;
        }
        match m.borrow().instantiate(b, *generation) {
            Ok(()) => false,
            Err(still) => {
                *read = still;
                true
            }
        }
    });
    debug_assert!(b.host.waiting.matches.is_empty());
    b.host.waiting.matches = matches;
}

// ---- Guards ---------------------------------------------------------------------------

/// A step of a guard, evaluated without adding to the graph: the class that
/// already holds it, if any, and what is known of its value.
#[derive(Clone, Copy)]
struct Probe {
    class: Option<Id>,
    value: ValueId,
}

impl Probe {
    fn of_class(host: &Host, read: &mut GuardReads, class: Id) -> Self {
        read.class(host, class);
        Self {
            class: Some(host.find(class)),
            value: host.value(class),
        }
    }

    fn of_operand<R: Rows>(
        b: &Builder<'_, R>,
        read: &mut GuardReads,
        probes: &[Probe],
        v: Operand,
    ) -> Self {
        match v {
            Operand::Temp(n) => probes[n as usize],
            Operand::Lit(l) => Self {
                class: look_up(b, read, Node::Lit(l)),
                value: b.host.symbols().literal_value(l),
            },
        }
    }

    /// `node`, if its operands have classes, whose value is `folded` as far as
    /// those tell. The class's own value also reflects the unions it took part
    /// in, so it comes first.
    fn of_node<R: Rows>(
        b: &Builder<'_, R>,
        read: &mut GuardReads,
        node: Option<Node<'_>>,
        folded: impl FnOnce() -> ValueId,
    ) -> Self {
        let class = node.and_then(|node| look_up(b, read, node));
        match class.map(|class| Self::of_class(b.host, read, class)) {
            Some(probe) if probe.value != ValueId::UNKNOWN => probe,
            _ => Self {
                class,
                value: folded(),
            },
        }
    }

    fn of_bin<R: Rows>(
        b: &Builder<'_, R>,
        read: &mut GuardReads,
        op: BinOp,
        [l, r]: [Probe; 2],
    ) -> Self {
        let symbols = b.host.symbols();
        let node = l.class.zip(r.class).map(|(l, r)| Node::Bin(op, [l, r]));
        Self::of_node(b, read, node, || {
            value_of(symbols, symbols.fold_binary(op, l.value, r.value))
        })
    }
}

/// The class that holds `node`, if it has been built.
fn look_up<R: Rows>(b: &Builder<'_, R>, read: &mut GuardReads, node: Node<'_>) -> Option<Id> {
    let class = b.host.peek(&b.rows, node);
    if class.is_none() {
        read.missing = Some(GuardReads::size(b.host));
    }
    class
}

fn value_of(symbols: &Symbols, lit: Option<LitId>) -> ValueId {
    lit.map_or(ValueId::UNKNOWN, |l| symbols.literal_value(l))
}

/// Whether every conjunct of the guard is known to be `true` at the captures
/// and binders `seed`. Lookups only: a step is known when the graph holds it,
/// or when it folds from known operands, as `5 > 0` does at `x = 5` even if the
/// comparison has never been built. If not, what that depended on.
fn guard_holds<R: Rows>(
    b: &Builder<'_, R>,
    steps: &Body,
    conds: &[Operand],
    seed: &[Id],
    tys: TysId,
) -> Result<(), GuardReads> {
    let symbols = b.host.symbols();
    let mut read = GuardReads::default();
    let mut probes: Vec<Probe> = seed
        .iter()
        .map(|&c| Probe::of_class(b.host, &mut read, c))
        .collect();
    for step in &steps.steps {
        let probe = match step {
            Step::Bin(op, args) => {
                let args = args.map(|v| Probe::of_operand(b, &mut read, &probes, v));
                Probe::of_bin(b, &mut read, *op, args)
            }
            Step::CollEq { args, .. } => {
                let args = args.map(|v| Probe::of_operand(b, &mut read, &probes, v));
                Probe::of_bin(b, &mut read, BinOp::Eq, args)
            }
            Step::Ite(parts) => {
                let [c, t, e] = parts.map(|v| Probe::of_operand(b, &mut read, &probes, v));
                match symbols.known(c.value) {
                    Some(Literal::Bool(true)) => t,
                    Some(Literal::Bool(false)) => e,
                    _ => {
                        let node = match [c.class, t.class, e.class] {
                            [Some(c), Some(t), Some(e)] => Some(Node::Ite([c, t, e])),
                            _ => None,
                        };
                        Probe::of_node(b, &mut read, node, || {
                            symbols.join(t.value, e.value).unwrap_or(ValueId::UNKNOWN)
                        })
                    }
                }
            }
            Step::Cast(x) => {
                let x = Probe::of_operand(b, &mut read, &probes, *x);
                Probe::of_node(b, &mut read, x.class.map(Node::Cast), || {
                    value_of(symbols, symbols.fold_cast(x.value))
                })
            }
            Step::App {
                head,
                tys: pattern,
                args,
            } => {
                let args: Vec<Probe> = args
                    .iter()
                    .map(|&v| Probe::of_operand(b, &mut read, &probes, v))
                    .collect();
                let classes: Option<Vec<Id>> = args.iter().map(|p| p.class).collect();
                let tys = symbols.subst(*pattern, tys);
                let node = classes.as_deref().map(|c| Node::App(*head, tys, c));
                Probe::of_node(b, &mut read, node, || {
                    folded_app(symbols, *head, tys, &args)
                })
            }
            Step::Assume(_) | Step::Token { .. } => continue,
        };
        probes.push(probe);
    }
    let holds = conds.iter().all(|&c| {
        let value = Probe::of_operand(b, &mut read, &probes, c).value;
        symbols.known(value) == Some(Literal::Bool(true))
    });
    if holds { Ok(()) } else { Err(read) }
}

/// What is known about an application from its arguments' values alone.
fn folded_app(symbols: &Symbols, head: HeadId, tys: TysId, args: &[Probe]) -> ValueId {
    match args {
        [arg] if let Some(holds) = symbols.test(head, arg.value) => {
            symbols.literal_value(if holds { LitId::TRUE } else { LitId::FALSE })
        }
        _ => symbols.initial_value(head, tys),
    }
}
