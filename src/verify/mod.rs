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
    // What each function exports (its contract, and its definition if the body
    // verified), cached in dependency order (callees before callers).
    // `declaration::grow_base` installs one lazy unfold rule per entry here, in the
    // graph that every later unit starts from (see `rewrite::install_unfold`). The
    // rule installs the definitional equality `f(args) == body` (behind the call's
    // `f%pre(args)` token) once a called `FuncApp(f, ..)` occurrence is seen during
    // that unit's own saturation.
    let mut fn_certs: crate::dhash::HashMap<vmir::MemberId, rewrite::PublishedDef> =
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
        // batch of functions verified together: each with its in-SCC calls routed
        // to limited twins (uninterpreted during the batch), and all their
        // certificates inserted into `fn_certs` only after the whole batch is
        // verified — so no member sees another's (or its own) unfold rule while
        // being verified, which is what makes recursion terminate.
        let recursive = is_cycle(&group);
        let scc =
            recursive.then(|| declaration::RecursiveScc::publish(program, &group, &mut alloc));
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
                    let cert = match &verified {
                        Ok(cert) => *cert,
                        // Callers still get the contract, but not the definition.
                        Err(_) => declaration::contract_post_definition(
                            &mut alloc, program, id, f, recursive,
                        ),
                    };
                    group_certs.extend(cert.map(|cert| (id, cert)));
                    // An abstract function has nothing to verify: no result row.
                    f.body.is_some().then_some(verified.map(drop))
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
