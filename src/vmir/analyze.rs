//! Static analyses over a raw `vmir::Program`, producing an
//! [`AnalyzedProgram`].
//!
//! The main analysis is the verification order: dependencies are scheduled
//! before dependents, and methods (always sinks) fall out last. Strongly
//! connected components (SCCs) of the dependency graph are computed so that
//! (mutually) recursive **functions** can be verified as a group via the
//! limited-function encoding. A cyclic SCC containing anything other than
//! functions (a recursive resource/method) is still rejected.

use petgraph::algo::tarjan_scc;
use petgraph::prelude::DiGraphMap;

use crate::vmir::check::{IllFormed, check};
use crate::vmir::{
    Declaration, HeapInst, Inst, InstKind, MemberId, Method, Precond, Program, PureInst,
    ResourceBody, Type,
};

/// Dependency graph: node = schedulable `MemberId`, edge dependency ->
/// dependent. May contain cycles among functions (recursion); those are grouped
/// into SCCs rather than rejected.
pub type DepGraph = DiGraphMap<MemberId, ()>;

/// A `Program` augmented with the results of static analyses. Extend with
/// further analysis fields as they are added.
#[derive(Debug, Clone)]
pub struct AnalyzedProgram {
    pub program: Program,
    /// Dependency graph over schedulable members. Edge dependency -> dependent.
    /// May contain function recursion cycles (see [`AnalyzedProgram::scc_order`]).
    pub dep_graph: DepGraph,
    /// The dependency graph's SCCs in **dependency-first** order: each inner
    /// `Vec` is one SCC (a singleton for a non-recursive member; a multi-member
    /// group or a self-looping singleton for (mutual) recursion). Verifying the
    /// groups in this order schedules every dependency before its dependents; a
    /// recursive group is verified as a unit (all members' certificates become
    /// available together). The single source of truth for scheduling.
    pub scc_order: Vec<Vec<MemberId>>,
}

impl AnalyzedProgram {
    /// The set of members co-recursive with `m` (the members of `m`'s SCC),
    /// **only if** that SCC is a genuine recursion cycle (multi-member, or a
    /// self-looping singleton); `None` for an ordinary non-recursive member.
    /// Call sites within a recursive function retarget in-set callees to their
    /// limited twin.
    pub fn recursive_scc(&self, m: MemberId) -> Option<crate::dhash::HashSet<MemberId>> {
        let scc = self.scc_order.iter().find(|scc| scc.contains(&m))?;
        let recursive = scc.len() > 1 || self.dep_graph.contains_edge(m, m);
        recursive.then(|| scc.iter().copied().collect())
    }
}

/// A dependency cycle that cannot be ordered for verification.
#[derive(Debug)]
pub struct Cycle {
    /// The source declarations on the cycle, in declaration order. A contract
    /// (`f#requires`, `f#ensures`) counts as the declaration it belongs to.
    pub declarations: Vec<String>,
}

impl Cycle {
    fn new(program: &Program, scc: &[MemberId]) -> Self {
        let mut members = scc.to_vec();
        members.sort();
        let mut declarations: Vec<String> = Vec::new();
        for id in members {
            let name = program.name(id);
            let source = name.split_once('#').map_or(name, |(owner, _)| owner);
            if !declarations.iter().any(|d| d == source) {
                declarations.push(source.to_string());
            }
        }
        Cycle { declarations }
    }
}

impl std::fmt::Display for Cycle {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "circular dependency of `{}`",
            self.declarations.join("`, `")
        )
    }
}

#[derive(Debug)]
pub enum AnalysisError {
    /// Cyclic dependencies that cannot be ordered for verification: a
    /// resource/method recursion, or a function recursion that drags in a
    /// non-function member. (Function-only cycles are permitted — the
    /// limited-function encoding handles them.) Carries every such cycle in the
    /// program, so that a caller can drop them all at once.
    CircularDependencies(Vec<Cycle>),
    /// A member breaks a rule of VMIR.
    IllFormed(IllFormed),
}

impl std::fmt::Display for AnalysisError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::CircularDependencies(cycles) => {
                let cycles: Vec<String> = cycles.iter().map(Cycle::to_string).collect();
                write!(f, "{}", cycles.join("; "))
            }
            Self::IllFormed(e) => write!(f, "{e}"),
        }
    }
}

/// Run all analyses over `program`, producing an [`AnalyzedProgram`].
pub fn analyze(program: Program) -> Result<AnalyzedProgram, AnalysisError> {
    let dep_graph = build_dep_graph(&program);
    // SCCs in reverse-topological order (petgraph's `tarjan_scc` contract);
    // reversing yields dependency-first order for scheduling.
    let mut scc_order: Vec<Vec<MemberId>> = tarjan_scc(&dep_graph);
    scc_order.reverse();
    // A genuine recursion cycle (multi-member SCC, or a self-looping singleton)
    // is permitted only if every member is a function — the limited-function
    // encoding handles those. Anything else (recursive resource/method, or a
    // function cycle dragging in a non-function) is rejected.
    let cycles: Vec<Cycle> = scc_order
        .iter()
        .filter(|scc| {
            let cyclic = scc.len() > 1 || dep_graph.contains_edge(scc[0], scc[0]);
            cyclic
                && !scc
                    .iter()
                    .all(|&id| matches!(program.decls[id], Declaration::Function(_)))
        })
        .map(|scc| Cycle::new(&program, scc))
        .collect();
    if !cycles.is_empty() {
        return Err(AnalysisError::CircularDependencies(cycles));
    }
    check(&program).map_err(AnalysisError::IllFormed)?;
    dump_callgraph(&dep_graph, &program);
    Ok(AnalyzedProgram {
        program,
        dep_graph,
        scc_order,
    })
}

/// Build the dependency graph over `program`'s schedulable members
/// (`Resource | Function | Method`). Edges run dependency -> dependent;
/// references to non-schedulable declarations (domains, ADTs) are dropped.
fn build_dep_graph(program: &Program) -> DepGraph {
    let mut graph = DepGraph::new();

    // One node per schedulable declaration.
    for (id, decl) in program.decls.iter_enumerated() {
        if is_schedulable(decl) {
            graph.add_node(id);
        }
    }

    // Edges: dependency -> dependent. Skip references to non-schedulable
    // declarations (which are not nodes), and to functions that give a location:
    // these are only declared, so nothing of them has to be verified first.
    let location = |id| matches!(&program.decls[id], Declaration::Function(f) if matches!(f.ret, Type::Addr { .. }));
    let mut deps = Vec::new();
    for (id, decl) in program.decls.iter_enumerated() {
        if !graph.contains_node(id) {
            continue;
        }
        deps.clear();
        decl_deps(decl, &mut deps);
        for &dep in &deps {
            if graph.contains_node(dep) && !location(dep) {
                graph.add_edge(dep, id, ());
            }
        }
    }

    graph
}

/// Env-gated (`HELIUM_VIZ`) dump of the dependency graph to
/// `<dir>/callgraph.dot` for debugging. Node labels are member names;
/// edges are unlabeled.
fn dump_callgraph(graph: &DepGraph, program: &Program) {
    use petgraph::dot::{Config, Dot};

    let dir = match crate::util::log_dir() {
        Some(d) => d,
        None => return,
    };
    let edge_attr = |_, _| String::new();
    let node_attr = |_, (id, _): (MemberId, &MemberId)| format!("label = \"{}\"", program.name(id));
    let dot = Dot::with_attr_getters(
        graph,
        &[Config::EdgeNoLabel, Config::NodeNoLabel],
        &edge_attr,
        &node_attr,
    );
    let path = format!("{dir}/callgraph.dot");
    if let Err(e) =
        std::fs::create_dir_all(&dir).and_then(|()| std::fs::write(&path, format!("{dot:?}")))
    {
        eprintln!("failed to write {path}: {e}");
    }
}

fn is_schedulable(decl: &Declaration) -> bool {
    matches!(
        decl,
        Declaration::Resource(_) | Declaration::Function(_) | Declaration::Method(_)
    )
}

/// Collect the `MemberId`s a declaration depends on (must be verified
/// first). Domain/ADT references are included verbatim; the caller drops
/// any that aren't schedulable nodes.
fn decl_deps(decl: &Declaration, out: &mut Vec<MemberId>) {
    match decl {
        Declaration::Resource(r) => {
            if let Precond::Ctx(req, _) = &r.precond {
                out.push(*req);
            }
            resource_body_deps(&r.body, out);
        }
        Declaration::Method(m) => method_deps(m, out),
        Declaration::Function(f) => {
            // A function depends on every function it calls — including its own
            // `f#requires`/`f#ensures`, which are ordinary `Function` decls. This
            // orders callees before callers (so their bodies inline) and turns any
            // (mutual) recursion into a dependency cycle, rejected by `analyze`.
            if let Some(body) = &f.body {
                inst_deps(&body.insts, out);
            }
            // Contract links: an abstract function has no body insts, but its
            // synthesized post axiom still needs the contract decls verified
            // first. (For a concrete function these edges duplicate the body's
            // call edges — harmless.)
            out.extend(f.requires);
            if let Some(en) = &f.ensures {
                out.push(en.member);
            }
        }
        Declaration::Axiom(ax) => inst_deps(&ax.body.insts, out),
        // Leaf declarations: nothing to depend on.
        Declaration::Domain(_) | Declaration::Adt(_) => {}
    }
}

/// The members a trigger pattern mentions: the function at each application head
/// it matches on (an ADT head is not a declaration the verifier schedules — its
/// ids are minted by the verifier).
fn trig_term_deps(term: &crate::vmir::TrigTerm, out: &mut Vec<MemberId>) {
    match term {
        crate::vmir::TrigTerm::App { head, args, .. } => {
            if let crate::vmir::TrigHead::Func(id) = head {
                out.push(*id);
            }
            for a in args.iter() {
                trig_term_deps(a, out);
            }
        }
        crate::vmir::TrigTerm::Read { loc, .. } => trig_term_deps(loc, out),
        crate::vmir::TrigTerm::Var(_)
        | crate::vmir::TrigTerm::Lit(_)
        | crate::vmir::TrigTerm::Wild => {}
    }
}

/// Collect the schedulable members referenced by an instruction stream: the
/// callee of each `FunctionCall`, and the resource of each
/// inhale/exhale. Shared by resource, method, and function bodies.
///
/// A resource that holds locations whose value is its own snapshot (`acc(P(this.next))` in
/// the body of a Viper predicate `P`) does not depend on itself: it calls the location
/// function, and names itself only in a type.
fn inst_deps(insts: &[Inst], out: &mut Vec<MemberId>) {
    for inst in insts {
        match &inst.kind {
            InstKind::Pure(_, PureInst::FunctionCall(fc)) => out.push(fc.function),
            InstKind::Heap(HeapInst::Inhale { call, .. } | HeapInst::Exhale { call, .. }) => {
                out.push(call.resource)
            }
            // An inline `forall` depends on whatever its body calls and its
            // triggers match on — the body is an ordinary inst stream one scope
            // down, so recurse (nested `forall`s included).
            InstKind::Pure(_, PureInst::Forall(q)) => {
                inst_deps(&q.body.insts, out);
                for group in q.triggers.iter() {
                    for term in group.patterns() {
                        trig_term_deps(term, out);
                    }
                }
            }
            // A quantified permission likewise: its condition, receiver and
            // amount call functions whose postconditions its well-formedness
            // check needs (`in_bounds(x, s) ==> acc(s[x].f)`).
            InstKind::Heap(HeapInst::AddForall { q, .. } | HeapInst::SubForall { q, .. }) => {
                inst_deps(&q.body.insts, out);
                for group in q.triggers.iter() {
                    for term in group.patterns() {
                        trig_term_deps(term, out);
                    }
                }
            }
            _ => {}
        }
    }
}

fn resource_body_deps(body: &ResourceBody, out: &mut Vec<MemberId>) {
    inst_deps(&body.insts, out);
}

fn method_deps(m: &Method, out: &mut Vec<MemberId>) {
    for b in &m.blocks {
        inst_deps(&b.join, out);
        inst_deps(&b.body, out);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dhash::HashSet;
    use crate::position::Position;
    use crate::vmir::{
        Amounts, Block, BlockId, Function, FunctionBody, FunctionCall, HeapInst, HeapVal, Inst,
        InstKind, Opening, PathConds, PermVal, Precond, Preds, Resource, ResourceCall, Val,
    };
    use lasso::{Key, Rodeo};
    use typed_index_collections::TiVec;

    /// A function whose body calls `callee` (a plain, non-address `FunctionCall`),
    /// creating a dependency edge `callee -> this`. `callee == self` yields a
    /// self-recursive function.
    fn function_calling(callee: MemberId) -> Declaration {
        let call = FunctionCall {
            function: callee,
            type_args: vec![],
            args: vec![].into(),
            export: true,
            opening: Opening::Open,
        };
        let inst = Inst {
            pc: PathConds::default(),
            heap: None,
            origin: crate::vmir::Origin::Body,
            kind: InstKind::Pure(Type::Int, PureInst::FunctionCall(call)),
            pos: Position::NOWHERE.into(),
        };
        Declaration::Function(Function {
            ty_params: 0.into(),
            name: lasso::Spur::try_from_usize(0).unwrap(),
            params: vec![].into(),
            ret: Type::Int,
            body: Some(FunctionBody {
                insts: vec![inst],
                res: Val::Temp(0),
                pos: Position::NOWHERE.into(),
            }),
            requires: None,
            ensures: None,
            unique: false,
            opaque: false,
        })
    }

    fn resource_requiring(req: Option<MemberId>) -> Declaration {
        Declaration::Resource(Resource {
            name: lasso::Spur::try_from_usize(0).unwrap(),
            params: vec![],
            precond: match req {
                Some(r) => Precond::Ctx(r, vec![]),
                None => Precond::SelfFramed,
            },
            amounts: Amounts::Exact,
            body: ResourceBody {
                insts: vec![],
                res: (
                    HeapVal::Empty,
                    Val::Literal(crate::vmir::Literal::Bool(true)),
                ),
                pos: Position::NOWHERE.into(),
            },
        })
    }

    fn method_with(op: HeapInst) -> Declaration {
        let inst = Inst::new(Position::NOWHERE, PathConds::default(), InstKind::Heap(op));
        Declaration::Method(Method {
            name: lasso::Spur::try_from_usize(0).unwrap(),
            blocks: vec![Block {
                cube: PathConds::default(),
                preds: Preds::Entry,
                join: vec![],
                body: vec![inst],
                h_out: HeapVal::Empty,
            }]
            .into(),
            entry: BlockId(0),
        })
    }

    fn program(names: &[&str], decls: Vec<Declaration>) -> Program {
        let mut interner = Rodeo::new();
        let mut name_ids = names.iter().map(|n| interner.get_or_intern(n));
        let mut final_decls = decls;
        for d in final_decls.iter_mut() {
            if let Some(n) = name_ids.next() {
                match d {
                    Declaration::Resource(r) => r.name = n,
                    Declaration::Method(m) => m.name = n,
                    Declaration::Function(f) => f.name = n,
                    Declaration::Adt(a) => a.name = n,
                    Declaration::Domain(do_) => do_.name = n,
                    Declaration::Axiom(a) => a.name = Some(n),
                }
            }
        }
        Program {
            decls: TiVec::from(final_decls),
            interner,
            groups: Rodeo::new(),
        }
    }

    #[test]
    fn exhale_outputs_must_match_the_resource() {
        use crate::vmir::ExhaleOutputs::{Heap, HeapAndSnapshot, Snapshot};
        let req = MemberId(0);
        let ens = MemberId(1);
        for (resource, outputs) in [(req, Heap), (ens, HeapAndSnapshot), (ens, Snapshot)] {
            let caller = method_with(HeapInst::Exhale {
                base: HeapVal::Empty,
                call: ResourceCall {
                    resource,
                    args: vec![],
                },
                perm: crate::vmir::PermVal::write(),
                outputs,
            });
            let mut decls = vec![
                resource_requiring(None),
                resource_requiring(Some(req)),
                caller,
            ];
            // With exact amounts, the frame-only exhale would break another rule.
            for d in &mut decls {
                if let Declaration::Resource(r) = d {
                    r.amounts = Amounts::PerShare;
                }
            }
            let p = program(&["requires", "ensures", "caller"], decls);
            let Err(AnalysisError::IllFormed(e)) = analyze(p) else {
                panic!("{resource:?} is exhaled into {outputs:?}");
            };
            assert_eq!(e.member, "caller");
            assert!(e.rule.contains("gives a snapshot"), "{e}");
        }
    }

    /// A resource with exact amounts is not used from a body whose own amounts are per
    /// share, where a whole is a share.
    #[test]
    fn exact_resource_is_not_used_per_share() {
        for (used, user, accepted) in [
            (Amounts::Exact, Amounts::Exact, true),
            (Amounts::Exact, Amounts::PerShare, false),
            (Amounts::PerShare, Amounts::Exact, true),
            (Amounts::PerShare, Amounts::PerShare, true),
        ] {
            let mut decls = vec![resource_requiring(None), resource_requiring(None)];
            let exhale = HeapInst::Exhale {
                outputs: crate::vmir::ExhaleOutputs::HeapAndSnapshot,
                base: HeapVal::Empty,
                call: ResourceCall {
                    resource: MemberId(0),
                    args: vec![],
                },
                perm: PermVal::write(),
            };
            let [Declaration::Resource(a), Declaration::Resource(b)] = &mut decls[..] else {
                unreachable!()
            };
            (a.amounts, b.amounts) = (used, user);
            b.body.insts = vec![Inst::new(
                Position::NOWHERE,
                PathConds::default(),
                InstKind::Heap(exhale),
            )];
            let result = analyze(program(&["used", "user"], decls));
            match result {
                Ok(_) => assert!(accepted, "{used:?} from {user:?}"),
                Err(AnalysisError::IllFormed(e)) => {
                    assert!(!accepted, "{used:?} from {user:?}");
                    assert_eq!(e.member, "user");
                    assert!(e.rule.contains("whose amounts are exact"), "{e}");
                }
                Err(e) => panic!("{e}"),
            }
        }
    }

    /// A function call asks for each permission of the precondition alone, so it does not
    /// show that a whole is held.
    #[test]
    fn exact_resource_is_no_precondition_of_a_function() {
        for amounts in [Amounts::Exact, Amounts::PerShare] {
            let call = method_with(HeapInst::Exhale {
                base: HeapVal::Empty,
                call: ResourceCall {
                    resource: MemberId(0),
                    args: vec![],
                },
                perm: PermVal::write(),
                outputs: crate::vmir::ExhaleOutputs::Snapshot,
            });
            let mut requires = resource_requiring(None);
            if let Declaration::Resource(r) = &mut requires {
                r.amounts = amounts;
            }
            let result = analyze(program(&["requires", "caller"], vec![requires, call]));
            assert_eq!(result.is_ok(), amounts == Amounts::PerShare, "{amounts:?}");
        }
    }

    #[test]
    fn circular_resources_rejected() {
        // A requires B, B requires A.
        let a = MemberId(0);
        let b = MemberId(1);
        let prog = program(
            &["A", "B"],
            vec![resource_requiring(Some(b)), resource_requiring(Some(a))],
        );
        match analyze(prog) {
            Err(AnalysisError::CircularDependencies(cycles)) => {
                assert_eq!(cycles.len(), 1);
                assert_eq!(cycles[0].declarations, ["A", "B"]);
            }
            other => panic!("expected circular dependency, got {other:?}"),
        }
    }

    #[test]
    fn chain_then_method_last() {
        // A requires B; method M calls A.
        let a = MemberId(0);
        let b = MemberId(1);
        let prog = program(
            &["A", "B", "M"],
            vec![
                resource_requiring(Some(b)),
                resource_requiring(None),
                method_with(HeapInst::Exhale {
                    outputs: crate::vmir::ExhaleOutputs::Heap,
                    base: HeapVal::Empty,
                    call: ResourceCall {
                        resource: a,
                        args: vec![],
                    },
                    perm: crate::vmir::PermVal::write(),
                }),
            ],
        );
        let analyzed = analyze(prog).expect("acyclic");
        let m = MemberId(2);
        // Linear chain → unique dependency-first SCC order (all singletons).
        let order: Vec<MemberId> = analyzed.scc_order.iter().map(|scc| scc[0]).collect();
        assert_eq!(order, vec![b, a, m]);
        // Stored graph carries the dependency edges.
        assert!(analyzed.dep_graph.contains_edge(b, a));
        assert!(analyzed.dep_graph.contains_edge(a, m));
        // None of these are recursive.
        assert!(analyzed.recursive_scc(a).is_none());
    }

    #[test]
    fn self_recursive_function_accepted() {
        // A function whose body calls itself: a self-looping singleton SCC —
        // permitted (limited-function encoding), grouped as a recursive SCC.
        let f = MemberId(0);
        let prog = program(&["f"], vec![function_calling(f)]);
        let analyzed = analyze(prog).expect("function recursion is accepted");
        assert!(analyzed.dep_graph.contains_edge(f, f));
        let scc = analyzed.recursive_scc(f).expect("f is recursive");
        assert_eq!(scc, HashSet::from_iter([f]));
    }

    #[test]
    fn mutually_recursive_functions_accepted() {
        // f calls g, g calls f: one two-member function SCC — permitted.
        let f = MemberId(0);
        let g = MemberId(1);
        let prog = program(&["f", "g"], vec![function_calling(g), function_calling(f)]);
        let analyzed = analyze(prog).expect("mutual function recursion is accepted");
        let scc = analyzed.recursive_scc(f).expect("f is recursive");
        assert_eq!(scc, HashSet::from_iter([f, g]));
        assert_eq!(analyzed.recursive_scc(g), Some(HashSet::from_iter([f, g])));
    }

    #[test]
    fn mutually_recursive_resources_rejected() {
        // A cyclic SCC containing a non-function (here, resources) is still
        // rejected — only function-only cycles are allowed.
        let a = MemberId(0);
        let b = MemberId(1);
        let prog = program(
            &["A", "B"],
            vec![resource_requiring(Some(b)), resource_requiring(Some(a))],
        );
        assert!(matches!(
            analyze(prog),
            Err(AnalysisError::CircularDependencies(_))
        ));
    }

    #[test]
    fn every_circular_dependency_is_reported() {
        // P <-> f#ensures and Q <-> Q; the contract is reported as `f`.
        let p = MemberId(0);
        let ens = MemberId(1);
        let q = MemberId(2);
        let prog = program(
            &["P", "f#ensures", "Q"],
            vec![
                resource_requiring(Some(ens)),
                function_calling(p),
                resource_requiring(Some(q)),
            ],
        );
        let Err(AnalysisError::CircularDependencies(cycles)) = analyze(prog) else {
            panic!("expected circular dependencies");
        };
        let mut found: Vec<Vec<String>> = cycles.into_iter().map(|c| c.declarations).collect();
        found.sort();
        assert_eq!(found, [vec!["P", "f"], vec!["Q"]]);
    }

    #[test]
    fn independent_nodes_all_scheduled() {
        // Three independent resources: all scheduled, order unconstrained.
        let prog = program(
            &["A", "B", "C"],
            vec![
                resource_requiring(None),
                resource_requiring(None),
                resource_requiring(None),
            ],
        );
        let analyzed = analyze(prog).expect("acyclic");
        let scheduled: HashSet<MemberId> = analyzed.dep_graph.nodes().collect();
        assert_eq!(
            scheduled,
            HashSet::from_iter([MemberId(0), MemberId(1), MemberId(2)])
        );
    }
}
