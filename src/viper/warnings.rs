//! What a user must know about a file to read its verdicts right.
//!
//! A warning is about declarations whose verdicts are right, but say less than
//! the source may lead a reader to think. It changes no verdict and not the
//! exit code. If ignoring a construct would make a verdict wrong, the
//! declaration is rejected instead ([`crate::viper::unsupported`]).

use lasso::Spur;
use petgraph::algo::kosaraju_scc;
use petgraph::graphmap::DiGraphMap;
use petgraph::visit::Dfs;
use serde::Serialize;

use crate::dhash::HashSet;
use crate::viper::Interner;
use crate::viper::parsed::ast::*;
use crate::viper::units::unit_name_interned;
use crate::viper::visit::{AstVisitable, AstVisitor};

/// One thing to know about a file, with everything in the file it applies to.
/// Its text gives only their number: a large file can have thousands.
#[derive(Debug, Serialize)]
pub struct Warning {
    pub message: &'static str,
    /// The names of the declarations it applies to, in source order.
    pub members: Vec<String>,
}

impl std::fmt::Display for Warning {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{} (members: {}, `--json` names them)",
            self.message,
            self.members.len()
        )
    }
}

/// The warnings for a program whose macros are expanded, so that a member is
/// named also for what a macro puts into it.
pub fn warnings(program: &Program, interner: &Interner) -> Vec<Warning> {
    let decreases = Warning {
        message: "`decreases` is ignored, termination is not checked",
        members: program
            .0
            .iter()
            .filter(|decl| has_decreases(decl))
            .map(|decl| unit_name_interned(decl, interner))
            .collect(),
    };
    let recursion_in_axioms = Warning {
        message: "an axiom needs recursive functions without a termination measure; if a call of one does not end, the axiom can prove `false`",
        members: recursion_in_axioms(program)
            .into_iter()
            .map(|decl| unit_name_interned(decl, interner))
            .collect(),
    };
    [decreases, recursion_in_axioms]
        .into_iter()
        .filter(|warning| !warning.members.is_empty())
        .collect()
}

/// Whether `decl` has a `decreases` clause, in its contract or at a loop.
fn has_decreases(decl: &Declaration) -> bool {
    struct FindDecreases(bool);
    impl AstVisitor for FindDecreases {
        fn visit_decreases(&mut self, _: &Decreases) {
            self.0 = true;
        }
    }
    let mut find = FindDecreases(false);
    find.visit(decl);
    find.0
}

/// The recursive functions that an axiom calls, itself or through others, and whose
/// `decreases` does not say that they end. What the body and the postconditions of a
/// function say holds only where its calls end, but an axiom is assumed for every value
/// of its variables.
fn recursion_in_axioms(program: &Program) -> Vec<&Declaration> {
    let mut graph = DiGraphMap::new();
    for decl in &program.0 {
        if let Declaration::Function(f) = decl {
            let name = f.signature.name.0.id();
            graph.add_node(name);
            let mut callees = f.body.as_ref().map(calls).unwrap_or_default();
            callees.extend(f.contract.postcondition.iter().flat_map(calls));
            for callee in callees {
                graph.add_edge(name, callee, ());
            }
        }
    }

    let mut needed = Dfs::empty(&graph);
    for decl in &program.0 {
        if let Declaration::DomainElement(element) = decl
            && let DomainElementKind::Axiom(axiom) = &element.kind
        {
            needed.stack.extend(calls(&axiom.exp));
        }
    }
    while needed.next(&graph).is_some() {}
    let recursive: HashSet<Spur> = kosaraju_scc(&graph)
        .into_iter()
        .filter(|scc| scc.len() > 1 || graph.contains_edge(scc[0], scc[0]))
        .flatten()
        .collect();

    let named = |decl: &&Declaration| {
        let Declaration::Function(f) = decl else {
            return false;
        };
        let name = f.signature.name.0.id();
        // `decreases *` says that it need not end, and `decreases n if c` nothing for `!c`.
        let ends = |d: &Decreases| d.kind != Some(DecreasesKind::Star) && d.guard.is_none();
        needed.discovered.contains(&name)
            && recursive.contains(&name)
            && !f.contract.decreases.iter().any(ends)
    };
    program.0.iter().filter(named).collect()
}

/// The functions called in `exp`, but not those that only a trigger mentions: a trigger
/// says nothing about them.
fn calls(exp: &impl AstVisitable) -> Vec<Spur> {
    struct FindCalls(Vec<Spur>);
    impl AstVisitor for FindCalls {
        fn visit_trigger(&mut self, _: &Trigger) {}
        fn enter_call(&mut self, call: &Call) {
            self.0.push(call.name.id());
        }
    }
    let mut find = FindCalls(Vec::new());
    find.visit(exp);
    find.0
}
