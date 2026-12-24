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
    // Verified function bodies, cached in dependency order (callees before
    // callers). `declaration::grow_base` installs one lazy unfold rule per entry
    // here, in the graph that every later unit starts from (see
    // `rewrite::function_rule`). The rule installs the definitional equality
    // `f(args) == body` (behind the call's `f%pre(args)` token) once a called
    // `FuncApp(f, ..)` occurrence is seen during that unit's own saturation.
    let mut fn_certs: crate::dhash::HashMap<vmir::MemberId, rewrite::PublishedDef> =
        crate::dhash::HashMap::default();
    // Shared function-id registry: one per run so ADT/builtin ids stay
    // consistent across certificate grafts. Threaded `&mut` into each unit.
    let mut alloc = func_registry::FuncRegistry::new(program);
    // What every unit starts from (`declaration::unit_context`): made by the first unit,
    // extended before each later one, and lent to it.
    let mut base: Option<context::ProgramBase> = None;
    // Members with no proof — failed, or skipped for depending on one that
    // did — each mapped to the member whose failure is to blame. A failed
    // member installs no facts (`failed_function_exports_no_facts`), so a
    // dependent verified anyway would chase obligations about it that nothing
    // can discharge, and report the dependency's failure as its own. It is
    // skipped instead, like a dependent of a rejected unit (`pipeline`).
    let mut unproven: crate::dhash::HashMap<vmir::MemberId, String> =
        crate::dhash::HashMap::default();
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
        if let Some(on) = failed_dependency(analyzed, &group, &unproven) {
            for &id in &group {
                if reports_a_row(&program.decls[id]) {
                    let name = program.name(id).to_string();
                    member_times.push((name.clone(), std::time::Duration::ZERO));
                    results.push((name, Err(VerifyError::DependsOnFailed { on: on.clone() })));
                }
                unproven.insert(id, on.clone());
            }
            continue;
        }
        // A recursion cycle (multi-member SCC, or a self-looping singleton) is a
        // batch of functions verified together: each with its in-SCC calls routed
        // to limited twins (uninterpreted during the batch), and all their
        // certificates inserted into `fn_certs` only after the whole batch is
        // verified — so no member sees another's (or its own) unfold rule while
        // being verified, which is what makes recursion terminate.
        if is_cycle(&group) {
            let scc = declaration::RecursiveScc::publish(program, &group, &mut alloc);
            let mut batch_defs = Vec::new();
            for &id in &group {
                let name = program.name(id).to_string();
                let vmir::Declaration::Function(f) = &program.decls[id] else {
                    unreachable!("analyze guarantees a recursive SCC contains only functions");
                };
                let start = std::time::Instant::now();
                let outcome = match declaration::verify_function(
                    program,
                    config,
                    &name,
                    id,
                    f,
                    &certs,
                    &fn_certs,
                    Some(&scc),
                    &mut base,
                    &mut alloc,
                ) {
                    Ok(None) => None,
                    Ok(Some(cert)) => {
                        batch_defs.push((id, cert));
                        Some(Ok(()))
                    }
                    Err(e) => Some(Err(e)),
                };
                let elapsed = start.elapsed();
                if let Some(outcome) = outcome {
                    if outcome.is_err() {
                        unproven.insert(id, name.clone());
                    }
                    member_times.push((name.clone(), elapsed));
                    results.push((name, outcome));
                }
            }
            for (id, cert) in batch_defs {
                fn_certs.insert(id, cert);
            }
            continue;
        }
        let id = group[0];
        let name = program.name(id).to_string();
        let start = std::time::Instant::now();
        let outcome = match &program.decls[id] {
            vmir::Declaration::Resource(r) => {
                match declaration::verify_resource(
                    program, config, id, r, &certs, &fn_certs, &mut base, &mut alloc,
                ) {
                    Ok(cert) => {
                        certs.insert(id, cert);
                        Some(Ok(()))
                    }
                    Err(e) => Some(Err(e)),
                }
            }
            vmir::Declaration::Function(f) => {
                match declaration::verify_function(
                    program, config, &name, id, f, &certs, &fn_certs, None, &mut base, &mut alloc,
                ) {
                    Ok(None) => None,
                    Ok(Some(cert)) => {
                        fn_certs.insert(id, cert);
                        // An abstract function's synthesized post axiom is not
                        // a verification — no result row for it.
                        f.body.is_some().then_some(Ok(()))
                    }
                    Err(e) => Some(Err(e)),
                }
            }
            vmir::Declaration::Method(m) => Some(declaration::verify_method(
                program, config, &name, m, &certs, &fn_certs, &mut base, &mut alloc,
            )),
            _ => None,
        };
        let elapsed = start.elapsed();
        if let Some(outcome) = outcome {
            if outcome.is_err() {
                unproven.insert(id, name.clone());
            }
            member_times.push((name.clone(), elapsed));
            results.push((name, outcome));
        }
    }
    let stats = stats::take_stats();
    (results, member_times, stats)
}

/// The member to blame if `group` depends, from outside the group, on a member
/// without a proof (see `unproven` in [`verify_with_stats`]). In-group edges are
/// recursion, verified as one batch against limited twins, so they do not count.
fn failed_dependency(
    analyzed: &vmir::AnalyzedProgram,
    group: &[vmir::MemberId],
    unproven: &crate::dhash::HashMap<vmir::MemberId, String>,
) -> Option<String> {
    group.iter().find_map(|&id| {
        analyzed
            .dep_graph
            .neighbors_directed(id, petgraph::Direction::Incoming)
            .filter(|dep| !group.contains(dep))
            .find_map(|dep| unproven.get(&dep).cloned())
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
