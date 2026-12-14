//! `SILVER_OXIDE_Z3_LOG=<path>`: append one JSON object per line to `<path>`
//! for every query the Z3 rung runs.
//!
//! Each line stands on its own — build, file, unit, block, instruction, origin,
//! verdict, cost and the query itself — so lines from many runs (and many
//! files) can be concatenated into one log and aggregated later without any
//! other input. Nothing is aggregated here.
//!
//! The query is written as `[pc] |- goal`, each side the smallest term of its
//! e-class, at three levels of abstraction, each a coarser grouping key than
//! the one before:
//!
//! - **L2** (`l2`): fresh values renamed `?0, ?1, …` by first occurrence (goal
//!   first, so sharing between goal and pc survives); number and reference
//!   literals replaced by their sort (`#int`, `#perm`, `#ref`), boolean literals
//!   kept as `true` / `false`; function names, type arguments and operators
//!   kept. Subterms deeper than [`DEPTH`] print as `…`.
//! - **L3** (`l3`): L2 with the names specific to one program's types replaced
//!   by their role (`fn`, `snap::proj`, `Dom`, …) — see `Renderer::func`. Two
//!   queries that differ only in which Prusti type they are about share it.
//! - **L4** (`l4`): L3 cut off below depth [`L4_DEPTH`].
//!
//! At every level, pc literals that already hold are dropped and the rest
//! sorted and deduplicated. The facts `sync_facts` hands Z3 from the ground
//! graph are not part of the query — only what this query adds.
//!
//! Lines are appended with one `write` each and the file is opened in append
//! mode, so concurrent `verify` processes may share one log.

use std::fs::File;
use std::io::Write;
use std::sync::{Mutex, OnceLock};

use egg::Language;
use z3::SatResult;

use crate::dhash::{HashMap, HashSet};
use crate::json::Json;
use crate::verify::analysis::ConstFold;
use crate::verify::context::VerifyContext;
use crate::verify::func_registry::{BUILTIN_OPTION_HEAD, FuncKind};
use crate::verify::lang::{FuncId, Symbolic};
use crate::verify::origin::{self, Obligation};
use crate::vmir::{Declaration, Literal, MemberId, Polarity, Type};

/// Bump when a field changes meaning or goes away.
const SCHEMA: u64 = 2;

/// Subterms deeper than this print as `…`, so a snapshot tower cannot flood a line.
const DEPTH: usize = 12;

/// L4 keeps only the top of each side: subterms deeper than this print as `…`.
const L4_DEPTH: usize = 3;

fn sink() -> Option<&'static Mutex<File>> {
    static SINK: OnceLock<Option<Mutex<File>>> = OnceLock::new();
    SINK.get_or_init(|| {
        let path = std::env::var_os("SILVER_OXIDE_Z3_LOG")?;
        let file = std::fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(&path)
            .unwrap_or_else(|e| {
                panic!(
                    "SILVER_OXIDE_Z3_LOG: cannot open {}: {e}",
                    path.to_string_lossy()
                )
            });
        Some(Mutex::new(file))
    })
    .as_ref()
}

/// Whether the query log is on.
pub(crate) fn enabled() -> bool {
    sink().is_some()
}

thread_local! {
    /// The `.vpr` file being verified, set by the pipeline.
    static FILE: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// Restores the file it replaced when dropped.
pub(crate) struct FileScope(Option<String>);

impl Drop for FileScope {
    fn drop(&mut self) {
        let prev = self.0.take();
        FILE.with(|f| *f.borrow_mut() = prev);
    }
}

/// Attribute the queries logged until the scope drops to `path`.
#[must_use]
pub(crate) fn for_file(path: &std::path::Path) -> FileScope {
    let path = path.to_string_lossy().replace('\\', "/");
    FileScope(FILE.with(|f| f.borrow_mut().replace(path)))
}

/// What the rung did with one query, beyond the query itself.
pub(crate) struct Outcome {
    pub(crate) obligation: Obligation,
    pub(crate) verdict: SatResult,
    /// The goal reaches a quantifier, so it was only asked with the program's.
    pub(crate) needs_foralls: bool,
    /// Asked again with the program's quantifiers after failing without.
    pub(crate) retried: bool,
    pub(crate) build_secs: f64,
    pub(crate) solve_secs: f64,
    /// Z3's `rlimit count` spent on the query (deterministic, unlike time).
    pub(crate) rlimit_used: Option<u64>,
}

/// Append one line for a query `pc |- goal` (`pc` including the block cube).
pub(crate) fn log_query(
    ctx: &VerifyContext<'_>,
    goal: egg::Id,
    pc: &[(egg::Id, Polarity)],
    out: Outcome,
) {
    let Some(sink) = sink() else {
        return;
    };
    let site = origin::current();
    let file = FILE.with(|f| f.borrow().clone());
    let shapes = shapes(ctx, goal, pc);
    let verdict = match out.verdict {
        SatResult::Unsat => "unsat",
        SatResult::Sat => "sat",
        SatResult::Unknown => "unknown",
    };
    let s = |v: Option<String>| Json::opt(v, Json::from);
    let (inst_idx, inst) = match site.as_ref().and_then(|s| s.inst.clone()) {
        Some((i, t)) => (Json::from(i), s(t)),
        None => (Json::Null, Json::Null),
    };
    let line = Json::obj([
        ("schema", Json::from(SCHEMA)),
        ("commit", Json::from(env!("HELIUM_GIT_COMMIT"))),
        ("dirty", Json::from(env!("HELIUM_GIT_DIRTY") == "true")),
        ("file", s(file)),
        (
            "unit_kind",
            s(site.as_ref().map(|s| s.unit.name().to_string())),
        ),
        ("unit", s(site.as_ref().map(|s| s.unit_name.clone()))),
        ("block", s(site.as_ref().and_then(|s| s.block.clone()))),
        ("inst_idx", inst_idx),
        ("inst", inst),
        (
            "construct",
            s(site.as_ref().map(|s| s.construct.name().to_string())),
        ),
        ("obligation", Json::from(out.obligation.name())),
        ("verdict", Json::from(verdict)),
        ("needs_foralls", Json::from(out.needs_foralls)),
        ("retried", Json::from(out.retried)),
        ("build_secs", Json::from(out.build_secs)),
        ("solve_secs", Json::from(out.solve_secs)),
        ("rlimit", Json::from(u64::from(crate::verify::z3::rlimit()))),
        ("rlimit_used", Json::opt(out.rlimit_used, Json::from)),
        ("pc_lits", Json::from(shapes.pc_lits)),
        ("l2", Json::from(shapes.l2)),
        ("l3", Json::from(shapes.l3)),
        ("l4", Json::from(shapes.l4)),
    ]);
    let mut text = line.to_string();
    text.push('\n');
    // One `write_all` per line under the lock: lines never interleave within
    // this process, and append mode keeps them whole across processes.
    let mut f = sink.lock().unwrap_or_else(|e| e.into_inner());
    f.write_all(text.as_bytes())
        .unwrap_or_else(|e| panic!("SILVER_OXIDE_Z3_LOG: write failed: {e}"));
}

/// How far a query's rendering abstracts (see the module doc).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Level {
    L2,
    L3,
    L4,
}

impl Level {
    /// Subterms deeper than this print as `…`.
    fn depth(self) -> usize {
        match self {
            Level::L2 | Level::L3 => DEPTH,
            Level::L4 => L4_DEPTH,
        }
    }
}

/// The query rendered at each level, and how many pc literals it kept.
struct Shapes {
    pc_lits: usize,
    l2: String,
    l3: String,
    l4: String,
}

/// The query at every level (see the module doc).
fn shapes(ctx: &VerifyContext<'_>, goal: egg::Id, pc: &[(egg::Id, Polarity)]) -> Shapes {
    let eg = &ctx.egraph;
    // A literal already folded to its required polarity assumes nothing. Decided
    // on the e-graph, before the literals are abstracted away.
    let pc: Vec<(egg::Id, Polarity)> = pc
        .iter()
        .copied()
        .filter(|(id, pol)| {
            !matches!(
                eg[eg.find(*id)].data.known(),
                Some(Literal::Bool(b)) if *b == matches!(pol, Polarity::Positive)
            )
        })
        .collect();
    let roots: Vec<egg::Id> = std::iter::once(goal)
        .chain(pc.iter().map(|(id, _)| *id))
        .collect();
    let best = smallest_terms(eg, &roots);
    let render = |level: Level| {
        let mut r = Renderer {
            ctx,
            best: &best,
            level,
            vars: HashMap::default(),
        };
        let mut goal_s = String::new();
        r.render(goal, 0, &mut goal_s);
        let mut lits: Vec<String> = pc
            .iter()
            .map(|(id, pol)| {
                let mut s = String::from(if matches!(pol, Polarity::Negative) {
                    "!"
                } else {
                    ""
                });
                r.render(*id, 0, &mut s);
                s
            })
            .collect();
        lits.sort();
        lits.dedup();
        format!("[{}] |- {goal_s}", lits.join(", "))
    };
    Shapes {
        pc_lits: pc.len(),
        l2: render(Level::L2),
        l3: render(Level::L3),
        l4: render(Level::L4),
    }
}

/// The smallest node (by term size) of every class reachable from `roots`. A
/// local version of egg's `Extractor`, which would cost the whole graph per
/// query; this costs the roots' cone. A fresh value costs more than a literal
/// so a class known to be constant prints as the constant.
fn smallest_terms(
    eg: &egg::EGraph<Symbolic, ConstFold>,
    roots: &[egg::Id],
) -> HashMap<egg::Id, (usize, Symbolic)> {
    let mut reach: Vec<egg::Id> = Vec::new();
    let mut seen: HashSet<egg::Id> = HashSet::default();
    let mut stack: Vec<egg::Id> = roots.iter().map(|r| eg.find(*r)).collect();
    while let Some(c) = stack.pop() {
        if !seen.insert(c) {
            continue;
        }
        reach.push(c);
        for node in &eg[c].nodes {
            stack.extend(node.children().iter().map(|ch| eg.find(*ch)));
        }
    }
    // Fixpoint as in egg's extractor: a cyclic class gets its cost through the
    // first node all of whose children are already costed.
    let mut best: HashMap<egg::Id, (usize, Symbolic)> = HashMap::default();
    loop {
        let mut changed = false;
        for &c in &reach {
            for node in &eg[c].nodes {
                let leaf = if matches!(node, Symbolic::Fresh(_)) {
                    2
                } else {
                    1
                };
                let cost = node.children().iter().try_fold(leaf, |acc: usize, ch| {
                    best.get(&eg.find(*ch)).map(|(k, _)| acc.saturating_add(*k))
                });
                if let Some(cost) = cost
                    && best.get(&c).is_none_or(|(k, _)| cost < *k)
                {
                    best.insert(c, (cost, node.clone()));
                    changed = true;
                }
            }
        }
        if !changed {
            return best;
        }
    }
}

struct Renderer<'r, 'c> {
    ctx: &'r VerifyContext<'c>,
    best: &'r HashMap<egg::Id, (usize, Symbolic)>,
    level: Level,
    /// Fresh value → its `?n`, numbered by first occurrence.
    vars: HashMap<u32, usize>,
}

impl Renderer<'_, '_> {
    fn render(&mut self, id: egg::Id, depth: usize, out: &mut String) {
        let eg = &self.ctx.egraph;
        let id = eg.find(id);
        if depth > self.level.depth() {
            out.push('…');
            return;
        }
        // Every reachable class has a costed node unless it is all cycle; such a
        // class is never a child of a costed node, so only a root can hit this.
        let Some((_, node)) = self.best.get(&id) else {
            out.push_str("<cyclic>");
            return;
        };
        let kids = node.children();
        match node {
            Symbolic::Fresh(v) => {
                let next = self.vars.len();
                let n = *self.vars.entry(*v).or_insert(next);
                out.push_str(&format!("?{n}"));
            }
            Symbolic::Lit(lit) => out.push_str(match lit {
                Literal::Int(_) => "#int",
                Literal::Real(_) => "#perm",
                // Kept: a boolean literal is structure, not data. Abstracted,
                // `ITE(c, true, false)` and `ITE(c, false, true)` — `c` and
                // `¬c` — would print alike, and a goal `false` (a dead-path
                // check) would look like an unknown boolean.
                Literal::Bool(true) => "true",
                Literal::Bool(false) => "false",
                Literal::Null => "#ref",
            }),
            Symbolic::Binary(op, _) => {
                out.push('(');
                self.render(kids[0], depth + 1, out);
                out.push_str(&format!(" {op} "));
                self.render(kids[1], depth + 1, out);
                out.push(')');
            }
            _ => {
                let head = match node {
                    Symbolic::FuncApp(f, tys, _) => {
                        format!("{}{}", self.func(*f), self.type_args(tys))
                    }
                    // The recipe id names one program's quantifier; the
                    // captures are its structure.
                    Symbolic::Forall(..) => "forall".to_string(),
                    Symbolic::Coll(tys, op, _) => format!("{}{}", op.token(), self.type_args(tys)),
                    Symbolic::CollLit(kind, ty, _) => {
                        format!("{}<{}>", kind.name(), self.ty(ty))
                    }
                    _ => node.to_string(),
                };
                out.push_str(&head);
                out.push('(');
                for (i, ch) in kids.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    self.render(*ch, depth + 1, out);
                }
                out.push(')');
            }
        }
    }

    /// A function's name. From L3 on, a name that is specific to one program's
    /// types is replaced by its role, read off the function's [`FuncKind`] —
    /// never by matching the name: a program function is `fn`, a constructor /
    /// projection / tester of a snapshot or ADT is `snap::cons` / `snap::proj`
    /// / `snap::is` (`adt::…`), without its variant and field. The built-in
    /// `Option`'s are kept: they are the same in every program.
    fn func(&self, f: FuncId) -> String {
        let name = self.ctx.func_name(f);
        if self.level == Level::L2 {
            return name;
        }
        if f.0 < self.ctx.decls.len() {
            return match &self.ctx.decls[MemberId::from(f.0)] {
                Declaration::Function(_) => "fn",
                Declaration::Domain(_) => "domain",
                Declaration::Axiom(_) => "axiom",
                Declaration::Rule(_) => "rule",
                Declaration::Method(_) => "method",
                Declaration::Resource(_) => "resource",
                Declaration::Adt(_) => "adt",
            }
            .to_string();
        }
        let head = |h: MemberId| {
            if h == BUILTIN_OPTION_HEAD {
                return None;
            }
            Some(match &self.ctx.decls[h] {
                Declaration::Adt(_) => "adt",
                _ => "snap",
            })
        };
        match self.ctx.alloc.kind(&f) {
            FuncKind::Decl(_) => "fn".to_string(),
            FuncKind::Cons { head: h, .. } => head(h).map_or(name, |h| format!("{h}::cons")),
            FuncKind::Proj { head: h, .. } => head(h).map_or(name, |h| format!("{h}::proj")),
            FuncKind::IsVariant { head: h, .. } => head(h).map_or(name, |h| format!("{h}::is")),
            FuncKind::Limited(_) => "fn#lim".to_string(),
            FuncKind::PreToken(_) => "fn%pre".to_string(),
            // A value map's name carries the program's location group
            // (`vmap#g3.lookup`); the other skolems are built-in.
            FuncKind::Skolem(_) => strip_group(&name),
        }
    }

    fn type_args(&self, tys: &[Type]) -> String {
        if tys.is_empty() {
            return String::new();
        }
        let ts: Vec<String> = tys.iter().map(|t| self.ty(t)).collect();
        format!("<{}>", ts.join(", "))
    }

    /// A type's name. From L3 on, a program's own types collapse to their kind
    /// (`Dom`, `Snap`, `Addr`); built-in structure (`Option`, collections) stays.
    fn ty(&self, ty: &Type) -> String {
        if self.level == Level::L2 {
            return self.ctx.type_name(ty);
        }
        match ty {
            Type::Int | Type::Bool | Type::Real | Type::Ref | Type::Generic(_) => {
                self.ctx.type_name(ty)
            }
            Type::Domain(..) => "Dom".to_string(),
            Type::Snap(_) => "Snap".to_string(),
            Type::Addr { .. } => "Addr".to_string(),
            Type::ValueMap(_) => "ValueMap".to_string(),
            Type::Option(t) => format!("Option<{}>", self.ty(t)),
            Type::Coll(kind, tys) => format!("{}{}", kind.name(), self.type_args(tys)),
        }
    }
}

/// `name` with a location group's number dropped: `vmap#g3.lookup` →
/// `vmap#g.lookup`.
fn strip_group(name: &str) -> String {
    match name.find("#g") {
        Some(i) => {
            let rest = &name[i + 2..];
            let digits = rest.len() - rest.trim_start_matches(|c: char| c.is_ascii_digit()).len();
            format!("{}#g{}", &name[..i], &rest[digits..])
        }
        None => name.to_string(),
    }
}
