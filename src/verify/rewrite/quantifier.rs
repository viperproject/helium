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

use std::cell::RefCell;
use std::sync::Arc;

use egglog_bridge::EGraph as Db;
use egglog_core_relations::ExternalFunctionId;
use indexmap::IndexMap;
use rustc_hash::FxBuildHasher;
use smallvec::SmallVec;

use super::MAX_GENERATION;
use super::recipe::{Body, Operand, Step, operand};
use crate::dhash::{HashMap, HashSet};
use crate::verify::egraph::symbols::{Head, HeadId, LitId, Symbols, TysId, ValueId};
use crate::verify::egraph::{
    Builder, EGraph, FALSE, Host, Id, Node, Phase, Rows, Rule, TRUE, Table, Term, action,
    primitive, words,
};
use crate::verify::lang::{FuncId, RecipeId};
use crate::verify::quant::QuantRecipe;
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
}

impl CompiledRecipe {
    pub(crate) fn compile(symbols: &Symbols, recipe: &QuantRecipe) -> Self {
        Self {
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
    /// `(recipe, quantifier, types, captures.., binders.., matched..)`.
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
                let [rid, quantifier, tys, classes @ ..] = args else {
                    unreachable!()
                };
                let m = Match {
                    rid: RecipeId(rid.index()),
                    quantifier: *quantifier,
                    tys: TysId(tys.0),
                    classes,
                };
                let mut b = act.builder();
                if let Err(wait) = m.instantiate(&mut b) {
                    b.host.waiting.add(&m, wait);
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
    /// The other classes a match goes through, which count towards how deep it
    /// is.
    matched: Vec<Term>,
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
            PreparedTerm::Wild => {
                let any = r.class();
                self.matched.push(any.clone());
                any
            }
            PreparedTerm::Lit(lit) => {
                let lit = r.sym(symbols.lit(lit).0);
                let class = r.class();
                r.row(Table::Lit, &[lit, class.clone()]);
                self.matched.push(class.clone());
                class
            }
            PreparedTerm::App { .. } => {
                let class = r.class();
                self.app(r, symbols, term, &class);
                self.matched.push(class.clone());
                class
            }
        }
    }

    /// The atoms that match the application `term` in class `class`.
    fn app(&mut self, r: &mut Rule<'_>, symbols: &Symbols, term: &PreparedTerm, class: &Term) {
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
        row.push(class.clone());
        r.row(Table::App(args.len()), &row);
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

    for group in &recipe.groups {
        let mut covered = vec![false; recipe.bound.len()];
        group.iter().for_each(|t| binders(&t.term, &mut covered));
        if group.is_empty() || covered.contains(&false) {
            // Never a complete match.
            continue;
        }
        g.rule(Phase::Instantiate, "forall-instantiate", |r| {
            let quantifier = r.class();
            let payload = r.symbol();
            let caps: Vec<Term> = (0..recipe.n_caps).map(|_| r.class()).collect();
            let mut row = vec![r.sym(symbols.head(Head::Forall(rid)).0), payload.clone()];
            row.extend(caps.iter().cloned());
            row.push(quantifier.clone());
            r.row(Table::App(recipe.n_caps), &row);

            let mut vars = Group {
                caps,
                binders: vec![None; recipe.bound.len()],
                matched: Vec::new(),
                generic: HashMap::default(),
            };
            for trigger in group {
                let class = match trigger.must_be {
                    Some(true) => r.the(TRUE),
                    Some(false) => r.the(FALSE),
                    None => {
                        let class = r.class();
                        vars.matched.push(class.clone());
                        class
                    }
                };
                vars.app(r, &symbols, &trigger.term, &class);
            }
            // A generic quantifier's open type parameters are fixed by the types
            // of the applications matched.
            let mut tys = payload;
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
            let mut row = vec![r.sym(rid.0 as u32), quantifier, tys];
            row.extend(vars.caps);
            row.extend(vars.binders.into_iter().flatten());
            row.extend(vars.matched);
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
    /// The captures, the binders, then the other classes matched.
    classes: &'a [Id],
}

impl Match<'_> {
    /// Build the instance and state it behind the quantifier: `quantifier ==>
    /// body`. So instantiating is sound whether or not the quantifier holds. An
    /// error says what it has to wait for.
    ///
    /// An instance is one generation deeper than the deepest class its match
    /// went through. One deeper than [`MAX_GENERATION`] waits: a union may make
    /// a matched class shallower.
    fn instantiate<R: Rows>(&self, b: &mut Builder<'_, R>) -> Result<(), Wait> {
        let symbols = Arc::clone(b.host.symbols());
        let recipe = symbols.recipe(self.rid);
        let deepest = self
            .classes
            .iter()
            .copied()
            .max_by_key(|&c| b.host.generation(c));
        let generation = deepest.map_or(0, |c| b.host.generation(c)) + 1;
        if let Some(class) = deepest
            && generation > MAX_GENERATION
        {
            stats::bump(|s| s.inst_deferred += 1);
            return Err(Wait::Shallower(class));
        }
        let mut vals: Vec<Id> = self.classes[..recipe.n_seed]
            .iter()
            .map(|&c| b.host.find(c))
            .collect();
        let mut key = vec![Id(self.rid.0 as u32), Id(self.tys.0)];
        key.extend_from_slice(&vals);
        // An instance built already needs neither its guard nor a build.
        if b.host.was_done(&key) {
            stats::bump(|s| {
                s.inst_matches += 1;
                s.inst_memo_hits += 1;
            });
            return Ok(());
        }
        stats::bump(|s| s.inst_matches += 1);
        if let Some((steps, conds)) = &recipe.guard
            && let Err(read) = guard_holds(b, steps, conds, &vals, self.tys)
        {
            stats::bump(|s| s.inst_guard_skips += 1);
            return Err(Wait::Guard(read));
        }
        b.host.first_time(&key);
        let tys = symbols.types(self.tys);
        // Each group, with what the payload already fixes, binds every type
        // parameter this level uses (translation-enforced, `check_typed`); one
        // only a nested quantifier uses may stay open.
        assert!(
            recipe.own_tys.iter().all(|&i| is_ground(&tys[i])),
            "a trigger match of a generic quantifier must fix the types it uses"
        );
        if qp_trace::wants_instances(self.rid) {
            let binders = &vals[recipe.n_caps..];
            qp_trace::record_instance(b.host, self.rid, binders, generation);
        }
        stats::bump(|s| s.inst_generation_peak = s.inst_generation_peak.max(generation.into()));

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

/// What a match whose instance was not built waits for.
#[derive(Clone, Debug)]
enum Wait {
    /// This class, the deepest of the match, to become shallower.
    Shallower(Id),
    /// Its guard to hold, which it may once something it read is different.
    Guard(GuardReads),
}

/// What the answer of a guard depends on.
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

impl Wait {
    /// Whether trying again may end differently.
    fn is_over(&self, host: &Host) -> bool {
        match self {
            Wait::Shallower(class) => host.generation(*class) < MAX_GENERATION,
            Wait::Guard(read) => read.changed(host),
        }
    }
}

/// The matches whose instance was not built, in the order they were found.
/// egglog reports a match once, so they are kept here, and looked at again every
/// round.
#[derive(Clone, Default)]
pub(crate) struct Waiting {
    matches: IndexMap<OwnedMatch, Wait, FxBuildHasher>,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct OwnedMatch {
    rid: RecipeId,
    quantifier: Id,
    tys: TysId,
    /// Inline up to the size of nearly every match: a copy of a graph copies
    /// these.
    classes: SmallVec<[Id; 8]>,
}

impl OwnedMatch {
    fn borrow(&self) -> Match<'_> {
        Match {
            rid: self.rid,
            quantifier: self.quantifier,
            tys: self.tys,
            classes: &self.classes,
        }
    }
}

impl Waiting {
    fn add(&mut self, m: &Match<'_>, wait: Wait) {
        let m = OwnedMatch {
            rid: m.rid,
            quantifier: m.quantifier,
            tys: m.tys,
            classes: m.classes.into(),
        };
        self.matches.insert(m, wait);
    }
}

/// Build the instances that had to wait and no longer do.
pub(crate) fn retry_waiting<R: Rows>(b: &mut Builder<'_, R>) {
    let mut matches = std::mem::take(&mut b.host.waiting.matches);
    matches.retain(|m, wait| {
        if !wait.is_over(b.host) {
            return true;
        }
        match m.borrow().instantiate(b) {
            Ok(()) => false,
            Err(still) => {
                *wait = still;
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
    fn of_class(host: &Host, class: Id) -> Self {
        Self {
            class: Some(host.find(class)),
            value: host.value(class),
        }
    }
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
    let (host, rows) = (&*b.host, &b.rows);
    let symbols = host.symbols();
    let read = RefCell::new(GuardReads::default());
    let of_class = |class: Id| {
        read.borrow_mut().class(host, class);
        Probe::of_class(host, class)
    };
    let look_up = |node: Node<'_>| {
        let class = host.peek(rows, node);
        if class.is_none() {
            read.borrow_mut().missing = Some(GuardReads::size(host));
        }
        class
    };
    let mut probes: Vec<Probe> = seed.iter().map(|&c| of_class(c)).collect();
    let get = |probes: &[Probe], v: Operand| match v {
        Operand::Temp(n) => probes[n as usize],
        Operand::Lit(l) => Probe {
            class: look_up(Node::Lit(l)),
            value: symbols.literal_value(l),
        },
    };
    // The class's own value also reflects the unions it took part in, so it
    // comes first.
    let held = |node: Option<Node<'_>>, folded: &dyn Fn() -> ValueId| {
        let class = node.and_then(look_up);
        match class.map(of_class) {
            Some(probe) if probe.value != ValueId::UNKNOWN => probe,
            _ => Probe {
                class,
                value: folded(),
            },
        }
    };
    let literal = |lit: Option<LitId>| lit.map_or(ValueId::UNKNOWN, |l| symbols.literal_value(l));
    let bin = |op: BinOp, l: Probe, r: Probe| {
        held(
            l.class.zip(r.class).map(|(l, r)| Node::Bin(op, [l, r])),
            &|| literal(symbols.fold_binary(op, l.value, r.value)),
        )
    };
    for step in &steps.steps {
        let probe = match step {
            Step::Bin(op, [l, r]) => bin(*op, get(&probes, *l), get(&probes, *r)),
            Step::CollEq { args: [l, r], .. } => bin(BinOp::Eq, get(&probes, *l), get(&probes, *r)),
            Step::Ite(parts) => {
                let [c, t, e] = parts.map(|v| get(&probes, v));
                match symbols.known(c.value) {
                    Some(Literal::Bool(true)) => t,
                    Some(Literal::Bool(false)) => e,
                    _ => held(
                        c.class
                            .zip(t.class)
                            .zip(e.class)
                            .map(|((c, t), e)| Node::Ite([c, t, e])),
                        &|| symbols.join(t.value, e.value).unwrap_or(ValueId::UNKNOWN),
                    ),
                }
            }
            Step::Cast(x) => {
                let x = get(&probes, *x);
                held(x.class.map(Node::Cast), &|| {
                    literal(symbols.fold_cast(x.value))
                })
            }
            Step::App {
                head,
                tys: pattern,
                args,
            } => {
                let args: Vec<Probe> = args.iter().map(|&v| get(&probes, v)).collect();
                let classes: Option<Vec<Id>> = args.iter().map(|p| p.class).collect();
                let tys = symbols.subst(*pattern, tys);
                held(
                    classes.as_deref().map(|c| Node::App(*head, tys, c)),
                    &|| folded_app(symbols, *head, tys, &args),
                )
            }
            Step::Assume(_) | Step::Token { .. } => continue,
        };
        probes.push(probe);
    }
    let holds = conds
        .iter()
        .all(|&c| symbols.known(get(&probes, c).value) == Some(Literal::Bool(true)));
    if holds { Ok(()) } else { Err(read.take()) }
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
