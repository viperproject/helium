//! The verifier: decides for each unit of an analyzed VMIR program whether its
//! obligations hold.
//!
//! A **unit** is a method, a function or a [resource](crate::vmir::Resource): the
//! body of a predicate, or a contract that can hold permissions. (The contract of a
//! function without permissions is itself a function.) The pre- and the postcondition
//! of a method are two such units, and all that a caller uses of it. Only a contract
//! with a pair `[A, B]` is none: a method `m#contract` checks it, and each use states
//! its assertions where it stands.
//!
//! # The parts
//!
//! [`verify_with_stats`] takes the units in dependency order, methods last. Every
//! unit starts from a copy of one e-graph, which holds the program's axioms, the
//! definitions of the functions verified so far, and the postconditions of the
//! functions so far, also of those whose body failed.
//!
//! - [`declaration`] walks the instructions of a unit (*the walk* below). For each
//!   one it proves the side conditions (`inst_obligations`, and `check_forall_wd` for
//!   the body of a quantifier), then evaluates it, values with [`eval`] and heap
//!   instructions with [`heap`].
//! - [`heap`] is the symbolic heap: who holds which share of a location, under
//!   what condition, and the value there. It checks that enough is held.
//! - [`context`] holds the state of the unit. Its [`prove`](context::prove) module
//!   answers the questions of the walk and the heap, first from the e-graph and
//!   last from the SMT solver.
//! - [`egraph`] holds the terms ([`lang`]), which of them are equal, and what is known
//!   of the value of equal terms ([`analysis`]). [`rewrite`] has the rules that derive
//!   more, [`quant`] the quantifiers they instantiate and [`builtin_axioms`] those of
//!   sequences, sets, multisets and maps, and of the maps that hold the values of a
//!   quantified permission.
//! - [`linear`] decides a comparison by chaining known ones.
//! - [`smt_rung`] puts a question to the solver. [`smt`] talks to Z3 or cvc5.
//! - [`cert`] is what a verified function or resource leaves for later units.
//!   [`func_registry`] hands out the function ids that all units share.
//! - [`origin`], [`stats`], [`qp_trace`] and [`viz`] only report.
//!
//! # Rules between the parts
//!
//! The compiler does not check these, and a change that breaks one can make a
//! false assertion verify. A rule that concerns one module only is in its own docs.
//!
//! **Assume a fact under its whole path condition.** All paths of a unit share one
//! e-graph, and a fact assumed there is never taken back. One that holds on some
//! paths only is assumed as an implication, normally by
//! [`assume_guarded`](context::VerifyContext::assume_guarded), and the guards have to
//! be the whole path condition. Two parts of it are easy to miss:
//! - In the body of a block, [`Inst::pc`](crate::vmir::Inst::pc) leaves out the
//!   condition of the block. [`collect_pc_lits`](eval::collect_pc_lits) adds it.
//! - A heap describes only the paths that it was built on, its *region*.
//!   [`effective_pc`](heap::Heap::effective_pc) adds that.
//!
//! The cases in `tests/cases/failing/heap_fact_guard/` and `join_location_axioms/`
//! show what goes wrong when a fact reaches a path where it does not hold.
//!
//! **Assume the token of a call only where its precondition was checked.** The
//! definition and the postcondition of a function are stated for a call `f(args)`
//! *behind its token*, the term `f%pre(args)`: as `f%pre(args) ==> fact`
//! ([`rewrite::function`]). The body of an opaque function is behind another token,
//! `f%open(args)`, which only an open call has beside the first; both follow this rule.
//! While a recursion cycle is verified, its calls have the token `f%made` instead.
//! Evaluating a call assumes the token without checking the precondition: translation
//! has put that check in front of the call, under the same path condition. Code that
//! builds a body later (a definition, a contract, an instance of a quantifier) has to
//! guard the tokens of the calls in it by a condition under which those calls were
//! checked. The truth of the formula they occur in is no such condition: `forall i ::
//! f(i) == f(i)` is true also where nothing shows the precondition of `f`. A quantifier
//! therefore has a token of its own, assumed where its body was checked for every value
//! ([`assume_calls_checked`](context::VerifyContext::assume_calls_checked)). Axioms are
//! trusted. They can only call functions without a precondition.
//!
//! **What a unit leaves for later ones has to hold on all their paths.** What is kept
//! of a body is its *recipe* ([`cert`]), the steps that build its terms again for
//! other arguments: for a function at its calls, for a resource at each use. Of what
//! the body assumed, a recipe carries only what an `assume export`
//! ([`InstKind::Assume`](crate::vmir::InstKind::Assume)) names. Besides terms it has
//! - the tokens of its calls, what the check of a call has shown about the locations
//!   that the call reads (`heap::restrict`), and what the body exports. All of them are
//!   stated only under the condition of the use, for a function behind the token of its
//!   call, and under the path condition that they have in the body;
//! - definitions of helper functions that the verifier made up (`heap::spread`,
//!   `heap::restrict`), which hold for all arguments.
//!
//! Nobody proves an exported fact, neither the unit nor its users, so it has to be true
//! at every use. Translation exports one kind of fact, and only in a contract or a
//! predicate: the condition of a resource that the body brings in by an `inhale`. That is
//! a predicate that an `unfolding` opens, or, in a postcondition, the precondition of its
//! method. Such a condition was proven before, by a `fold` or by the caller, or the
//! program itself assumed it with an `inhale`. A use states it without the tokens of the
//! calls in it. With them, those calls would unfold as well, and the work could double
//! with each level of predicates or functions.
//!
//! The postcondition of a function is not taken from its body either. It is built from
//! the declaration and stated behind the token of the call.
//!
//! **An id made in a copy of an e-graph means nothing outside of it.** Every term has a
//! number, its id. A copy keeps the ids it starts with, and from then on the two graphs
//! give the same new ids to different terms.
//! [`with_scratch_graph`](context::VerifyContext::with_scratch_graph) lets a
//! throwaway copy stand in for the graph of the unit. State outside the graph that is
//! keyed by ids has to be put back with it, as [`enter_scratch`](smt_rung::enter_scratch)
//! and [`leave_scratch`](smt_rung::leave_scratch) do for the solver.
//!
//! **No amount that reaches the heap may be negative.** Its proofs about sums rely on
//! that, and taking a negative amount would add permission. For a single location in
//! the code of a unit, the walk proves it first (`inst_obligations`). For a quantified
//! permission the heap proves it when it is added or taken, and
//! [`QpCheck`](heap::QpCheck) says what is left to prove. The amounts in a predicate or
//! a contract were proven non-negative in its own unit, and a use does not prove them
//! again. So it has to establish what that proof relied on, for the same arguments: the
//! other conditions of the body, and for a postcondition also the precondition, before
//! it. An `exhale` asserts these conditions right after it has taken the permissions
//! (`declaration::walk_footprint`). An `inhale` only names them, as one Boolean, and
//! `vmir::check` rejects one without an `assume` of it right behind.
//! Until an `exhale` has asserted them, what it took counts only where they hold
//! (`heap::Heap::taken_of`, `heap::Heap::take_set`). The exception is an amount that is known not
//! to be negative: by its terms, or because the same set is held. So code that reads a heap may
//! rely on every amount in it, given or taken, not being negative, without a check.
//!
//! **The solver does not double-check the e-graph.** It gets the terms of the unit's
//! e-graph and which of them are equal as facts, so a wrong rule or union is wrong in
//! both. What it is told beside that, for example that the unique constants of a type
//! differ (`smt_rung::unique`), has to hold on every path.
//!
//! Update this list in the change that adds, alters or removes a rule. Best is a
//! type or an interface that makes a rule unnecessary. For example, `context::scratch`
//! is a copy of the e-graph in which the condition of one block is assumed. It has no
//! method to assume anything else there for longer than one question, because that would
//! hold on every path through the block.

// These docs are for people who work on the code, so they link private items.
#![allow(rustdoc::private_intra_doc_links)]

use crate::vmir;

// Declared first: `#[macro_use]` scoping is textual, so every module below
// needs this one above it to see `expr!`.
#[macro_use]
mod expr;

mod analysis;
mod builtin_axioms;
mod cert;
mod context;
mod declaration;
mod egraph;
mod error;
mod eval;
mod func_registry;
mod heap;
pub mod lang;
mod linear;
mod origin;
mod qp_trace;
mod quant;
mod rewrite;
pub mod smt;
mod smt_rung;
mod stats;
#[cfg(test)]
pub(crate) mod test_support;
mod types;
mod viz;

pub use error::VerifyError;
pub(crate) use rewrite::static_rule_names;
pub(crate) use smt_rung::log::for_file as log_queries_for_file;
pub use stats::VerifyStats;

/// Result for one verification unit (method or resource): its name and whether
/// verification succeeded.
pub type VerifyResult = (String, Result<(), VerifyError>);

/// Verify an already-analyzed program in dependency order. Returns one entry
/// per verification unit. Resources are verified self-contained (well-formed
/// side conditions) ahead of the methods that use them; methods are then
/// verified, reusing the resources' established proofs.
pub fn verify(analyzed: &vmir::AnalyzedProgram, config: &crate::Config) -> Vec<VerifyResult> {
    verify_with_stats(analyzed, config).0
}

/// Like [`verify`], but also returns per-member wall-clock verify times
/// (name + elapsed, 1:1 with the result rows) and the aggregated
/// [`VerifyStats`] (e-graph cost metrics) for the whole run — the latter used
/// by the performance regression tests.
pub fn verify_with_stats(
    analyzed: &vmir::AnalyzedProgram,
    config: &crate::Config,
) -> (
    Vec<VerifyResult>,
    Vec<(String, std::time::Duration)>,
    VerifyStats,
) {
    stats::reset_stats();
    qp_trace::begin_program();
    let program = &analyzed.program;
    let mut results = Vec::new();
    let mut member_times: Vec<(String, std::time::Duration)> = Vec::new();
    // The dependency graph's SCCs in dependency-first order (from `analyze`; may
    // contain recursive function groups), in three stages: functions and predicates, the
    // contracts of methods, methods. A method's body and contract take what the bodies of
    // functions and predicates have made, whether they mention it or not: every function's
    // certificate, and the names of quantifiers (`heap::name_by_reads`).
    // A group is in no earlier stage than what it depends on, so the order stays valid.
    // Method groups are always singletons, so this never splits a recursive SCC.
    let mut stage_of: crate::dhash::HashMap<vmir::MemberId, usize> =
        crate::dhash::HashMap::default();
    let mut stages = [vec![], vec![], vec![]];
    for group in analyzed.scc_order.iter().cloned() {
        let own = group.iter().map(|&id| match &program.decls[id] {
            vmir::Declaration::Method(_) => 2,
            vmir::Declaration::Resource(_) if program.amounts(id) == vmir::Amounts::Exact => 1,
            _ => 0,
        });
        let used = (group.iter())
            .flat_map(|&id| {
                (analyzed.dep_graph).neighbors_directed(id, petgraph::Direction::Incoming)
            })
            .filter_map(|used| stage_of.get(&used).copied());
        let stage = own.chain(used).max().expect("a group has a member");
        stage_of.extend(group.iter().map(|&id| (id, stage)));
        stages[stage].push(group);
    }
    let groups = stages.into_iter().flatten();
    // Resources are verified before the methods that use them (dependency
    // order), so each resource's proof certificate is cached and grafted at
    // call sites rather than re-walking the body.
    let mut certs: crate::dhash::HashMap<vmir::MemberId, cert::ResourceDefinition> =
        crate::dhash::HashMap::default();
    // What each function exports (the axiom of its contract, and its definition if the
    // body verified), cached in dependency order (callees before callers).
    // `declaration::grow_base` installs these axioms in the graph that every later unit
    // starts from (see `rewrite::function`). A definition `f(args) == body` (behind the
    // call's `f%pre(args)` token) is instantiated once a call is seen during that unit's
    // own saturation.
    let mut fn_certs: crate::dhash::HashMap<vmir::MemberId, declaration::FunctionAxioms> =
        crate::dhash::HashMap::default();
    // Shared function-id registry: one per run so ADT/builtin ids stay
    // consistent across certificate grafts. Threaded `&mut` into each unit.
    let mut alloc = func_registry::FuncRegistry::new(program);
    // What every unit starts from (`declaration::unit_context`): made by the first unit,
    // extended before each later one, and lent to it.
    let mut base: Option<context::ProgramBase> = None;
    // Members whose dependents are skipped, each mapped to the member to blame: a
    // resource or contract that failed, the rest of its recursion cycle, and everything
    // that depends on one of these. A function whose body failed is not here: its
    // callers are verified against its contract.
    let mut unusable: crate::dhash::HashMap<vmir::MemberId, String> =
        crate::dhash::HashMap::default();
    // The functions that hold a contract, `f#requires` and `f#ensures`.
    let contracts: crate::dhash::HashSet<vmir::MemberId> = (program.decls.iter())
        .filter_map(|decl| match decl {
            vmir::Declaration::Function(f) => Some(f),
            _ => None,
        })
        .flat_map(|f| {
            f.requires
                .into_iter()
                .chain(f.ensures.as_ref().map(|e| e.member))
        })
        .collect();
    let is_cycle = |group: &[vmir::MemberId]| {
        group.len() > 1 || analyzed.dep_graph.contains_edge(group[0], group[0])
    };
    // Before any quantifier is compiled, see `mint_made_token`.
    for &id in (analyzed.scc_order.iter())
        .filter(|g| is_cycle(g))
        .flatten()
    {
        if matches!(&program.decls[id], vmir::Declaration::Function(f) if f.ensures.is_some()) {
            alloc.mint_made_token(id, program.name(id));
        }
    }
    for group in groups {
        if let Some(on) = failed_dependency(analyzed, &group, &unusable) {
            for &id in &group {
                if reports_a_row(&program.decls[id]) {
                    let name = program.name(id).to_string();
                    member_times.push((name.clone(), std::time::Duration::ZERO));
                    results.push((name, Err(VerifyError::DependsOnFailed { on: on.clone() })));
                }
                unusable.insert(id, on.clone());
            }
            continue;
        }
        // A recursion cycle (multi-member SCC, or a self-looping singleton) is a
        // batch of functions verified together: their axioms are inserted into
        // `fn_certs` only after the whole batch is verified, so a member's calls
        // into the cycle have no definition while it is verified.
        let scc = is_cycle(&group)
            .then(|| declaration::RecursiveScc::publish(program, &group, &mut alloc));
        let mut group_certs = Vec::new();
        // The resource or contract of this group that failed, if any.
        let mut failed = None;
        for &id in &group {
            let name = program.name(id).to_string();
            let start = std::time::Instant::now();
            let outcome = match &program.decls[id] {
                vmir::Declaration::Resource(r) => Some(
                    declaration::verify_resource(
                        program, config, id, r, &certs, &fn_certs, &mut base, &mut alloc,
                    )
                    .map(|cert| {
                        certs.insert(id, cert);
                    }),
                ),
                vmir::Declaration::Function(f) => {
                    let verified = declaration::verify_function(
                        program,
                        config,
                        &name,
                        id,
                        f,
                        &certs,
                        &fn_certs,
                        scc.as_ref(),
                        &mut base,
                        &mut alloc,
                    );
                    let (axioms, verdict) = match verified {
                        Ok(axioms) => (axioms, Ok(())),
                        // Callers still get the contract, but not the definition.
                        Err(e) => {
                            let axioms = declaration::function_axioms(
                                &mut alloc,
                                program,
                                id,
                                f,
                                None,
                                scc.as_ref(),
                            );
                            (axioms, Err(e))
                        }
                    };
                    group_certs.extend(axioms.map(|axioms| (id, axioms)));
                    // An abstract function has nothing to verify: no result row.
                    f.body.is_some().then_some(verdict)
                }
                vmir::Declaration::Method(m) => Some(declaration::verify_method(
                    program, config, &name, m, &certs, &fn_certs, &mut base, &mut alloc,
                )),
                _ => None,
            };
            let elapsed = start.elapsed();
            if let Some(outcome) = outcome {
                let is_source_function =
                    matches!(program.decls[id], vmir::Declaration::Function(_))
                        && !contracts.contains(&id);
                if outcome.is_err() && !is_source_function {
                    failed = Some(name.clone());
                }
                member_times.push((name.clone(), elapsed));
                results.push((name, outcome));
            }
        }
        match failed {
            // The other functions of a cycle may rely on the failed contract.
            Some(on) => unusable.extend(group.iter().map(|&id| (id, on.clone()))),
            None => fn_certs.extend(group_certs),
        }
    }
    let stats = stats::take_stats();
    (results, member_times, stats)
}

/// The member to blame if `group` depends, from outside the group, on a member
/// in `unusable` (see [`verify_with_stats`]). In-group edges are recursion,
/// verified as one batch against limited twins, so they do not count.
fn failed_dependency(
    analyzed: &vmir::AnalyzedProgram,
    group: &[vmir::MemberId],
    unusable: &crate::dhash::HashMap<vmir::MemberId, String>,
) -> Option<String> {
    group.iter().find_map(|&id| {
        analyzed
            .dep_graph
            .neighbors_directed(id, petgraph::Direction::Incoming)
            .filter(|dep| !group.contains(dep))
            .find_map(|dep| unusable.get(&dep).cloned())
    })
}

/// Whether verifying `decl` reports a result row: everything but an abstract
/// function (whose synthesized post axiom is not a verification) and the
/// declarations that are never verified on their own.
fn reports_a_row(decl: &vmir::Declaration) -> bool {
    match decl {
        vmir::Declaration::Resource(_) | vmir::Declaration::Method(_) => true,
        vmir::Declaration::Function(f) => f.body.is_some(),
        _ => false,
    }
}
