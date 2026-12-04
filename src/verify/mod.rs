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
mod error;
mod eval;
mod func_registry;
mod heap;
pub mod lang;
mod origin;
mod provenance;
mod qp_trace;
mod quant;
pub mod relation;
mod rewrite;
mod stats;
#[cfg(test)]
pub(crate) mod test_support;
mod types;
mod viz;
mod z3;

pub use error::VerifyError;
pub use stats::VerifyStats;
pub(crate) use z3::log::for_file as log_queries_for_file;
pub use z3::without_z3;

/// Result for one verification unit (method or resource): its name and whether
/// verification succeeded.
pub type VerifyResult = (String, Result<(), VerifyError>);

/// Verify an already-analyzed program in dependency order. Returns one entry
/// per verification unit. Resources are verified self-contained (well-formed
/// side conditions) ahead of the methods that use them; methods are then
/// verified, reusing the resources' established proofs.
pub fn verify(analyzed: &vmir::AnalyzedProgram) -> Vec<VerifyResult> {
    verify_with_stats(analyzed).0
}

/// Like [`verify`], but also returns per-member wall-clock verify times
/// (name + elapsed, 1:1 with the result rows) and the aggregated
/// [`VerifyStats`] (e-graph cost metrics) for the whole run — the latter used
/// by the performance regression tests.
pub fn verify_with_stats(
    analyzed: &vmir::AnalyzedProgram,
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
    // contain recursive function groups). Refine: all function/resource groups
    // before any method group (valid — nothing ever depends on a method).
    // Method groups are always singletons, so this never splits a recursive SCC.
    // Verifying methods last guarantees every function certificate exists by the
    // time the assertion-bearing methods assume the axioms.
    let (early, methods): (Vec<_>, Vec<_>) = analyzed.scc_order.iter().cloned().partition(|g| {
        !g.iter()
            .any(|&id| matches!(program.decls[id], vmir::Declaration::Method(_)))
    });
    let groups = early.into_iter().chain(methods);
    // Resources are verified before the methods that use them (dependency
    // order), so each resource's proof certificate is cached and grafted at
    // call sites rather than re-walking the body.
    let mut certs: crate::dhash::HashMap<vmir::MemberId, cert::ResourceDefinition> =
        crate::dhash::HashMap::default();
    // Verified function bodies, cached in dependency order (callees before
    // callers). Each unit's `assume_axioms` installs one lazy unfold rule per
    // entry here (see `rewrite::function_rule`), which installs the
    // definitional equality `f(args) == body` (behind the call's `f%pre(args)`
    // token) once a called `FuncApp(f, ..)` occurrence is seen during that
    // unit's own saturation.
    let mut fn_certs: crate::dhash::HashMap<
        vmir::MemberId,
        std::sync::Arc<cert::FunctionDefinition>,
    > = crate::dhash::HashMap::default();
    // Shared function-id registry: one per run so ADT/builtin ids stay
    // consistent across certificate grafts. Threaded `&mut` into each unit.
    let mut alloc = func_registry::FuncRegistry::new(program);
    // Recognize the relation axioms once per run, before any unit (recognition
    // builds throwaway contexts, which reset the per-unit instantiation memo).
    // Each unit's `assume_axioms` hands them to the `relation-closure` rule.
    if std::env::var_os("SILVER_OXIDE_NO_RELATIONS").is_none() {
        // Recognition saturates throwaway e-graphs; keep that work out of the
        // run's cost metrics, which describe the verification itself.
        let before = stats::with_stats(std::mem::take);
        let found = relation::extract_relations(program);
        drop(rewrite::take_rule_timing());
        stats::with_stats(|s| *s = before);
        if !found.axioms.is_empty() {
            alloc
                .quant_table()
                .write()
                .expect("recipe table lock")
                .relations = Some(std::sync::Arc::new(found));
        }
    }
    // Members with no proof — failed, or skipped for depending on one that
    // did — each mapped to the member whose failure is to blame. A failed
    // member installs no facts (`failed_function_exports_no_facts`), so a
    // dependent verified anyway would chase obligations about it that nothing
    // can discharge, and report the dependency's failure as its own. It is
    // skipped instead, like a dependent of a rejected unit (`pipeline`).
    let mut unproven: crate::dhash::HashMap<vmir::MemberId, String> =
        crate::dhash::HashMap::default();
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
        let recursive = group.len() > 1 || analyzed.dep_graph.contains_edge(group[0], group[0]);
        if recursive {
            let scc: crate::dhash::HashSet<vmir::MemberId> = group.iter().copied().collect();
            let mut batch_defs = Vec::new();
            for &id in &group {
                let name = program.name(id).to_string();
                let vmir::Declaration::Function(f) = &program.decls[id] else {
                    unreachable!("analyze guarantees a recursive SCC contains only functions");
                };
                trace_member_start(&name);
                let start = std::time::Instant::now();
                let outcome = match declaration::verify_function(
                    program,
                    &name,
                    id,
                    f,
                    &certs,
                    &fn_certs,
                    Some(&scc),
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
                trace_member_end(&name, elapsed, outcome.as_ref());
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
        trace_member_start(&name);
        let start = std::time::Instant::now();
        let outcome = match &program.decls[id] {
            vmir::Declaration::Resource(r) => {
                match declaration::verify_resource(program, &name, r, &certs, &fn_certs, &mut alloc)
                {
                    Ok(cert) => {
                        certs.insert(id, cert);
                        Some(Ok(()))
                    }
                    Err(e) => Some(Err(e)),
                }
            }
            vmir::Declaration::Function(f) => {
                match declaration::verify_function(
                    program, &name, id, f, &certs, &fn_certs, None, &mut alloc,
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
                program, &name, m, &certs, &fn_certs, &mut alloc,
            )),
            _ => None,
        };
        let elapsed = start.elapsed();
        trace_member_end(&name, elapsed, outcome.as_ref());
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

/// Whether `SILVER_OXIDE_TRACE_MEMBERS` asks for a stderr line as each member
/// starts and ends: progress on a file too slow to wait for the report.
fn trace_members() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("SILVER_OXIDE_TRACE_MEMBERS").is_some())
}

fn trace_member_start(name: &str) {
    if trace_members() {
        eprintln!("[member] start {name}");
    }
}

fn trace_member_end(
    name: &str,
    elapsed: std::time::Duration,
    outcome: Option<&Result<(), VerifyError>>,
) {
    if trace_members() {
        let status = match outcome {
            None => "no row",
            Some(Ok(())) => "ok",
            Some(Err(_)) => "fail",
        };
        eprintln!("[member] end {name} {status} {:.3}s", elapsed.as_secs_f64());
    }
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
