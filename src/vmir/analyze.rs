//! Static analyses over a raw `vmir::Program`, producing an
//! [`AnalyzedProgram`].
//!
//! The main analysis is the verification order: dependencies are scheduled
//! before dependents, and methods (always sinks) fall out last. Strongly
//! connected components (SCCs) of the dependency graph are computed so that
//! (mutually) recursive **functions** can be verified as a group via the
//! limited-function encoding. A cyclic SCC containing anything other than
//! functions (a recursive resource/method) is still rejected.

use derive_generic_visitor::Visitor;
use petgraph::algo::tarjan_scc;
use petgraph::prelude::DiGraphMap;

use crate::vmir::check::{IllFormed, check};
use crate::vmir::visit::{VmirVisitable, VmirVisitor};
use crate::vmir::{Declaration, MemberId, Program, Type};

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
            "circular dependency: `{}`",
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
        decl.drive(&mut Deps(&mut deps));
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

/// Collects the members that a declaration depends on, which must be verified first: those
/// that it calls, inhales or exhales, matches on in a trigger, or has as its contract (also
/// an abstract function: what it ensures is an axiom for its callers). ADTs are among them;
/// the caller drops what is not scheduled.
///
/// A resource that holds locations whose value is its own snapshot (`acc(P(this.next))` in
/// the body of a Viper predicate `P`) does not depend on itself: it calls the location
/// function, and names itself only in a type.
#[derive(Visitor)]
struct Deps<'a>(&'a mut Vec<MemberId>);

impl VmirVisitor for Deps<'_> {
    fn visit_member_id(&mut self, id: &MemberId) {
        self.0.push(*id);
    }
    // What only a type names is no dependency.
    fn visit_type(&mut self, _: &Type) {}
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dhash::HashSet;
    use crate::vmir::{
        Amounts, Block, BlockId, Function, FunctionBody, FunctionCall, HeapInst, HeapVal, Inst,
        InstKind, Method, Opening, PathConds, PermVal, Precond, Preds, PureInst, Resource,
        ResourceBody, ResourceCall, Val,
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
            pos: None,
        };
        Declaration::Function(Function {
            ty_params: 0.into(),
            name: lasso::Spur::try_from_usize(0).unwrap(),
            params: vec![].into(),
            ret: Type::Int,
            body: Some(FunctionBody {
                insts: vec![inst],
                res: Val::Temp(0),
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
            },
        })
    }

    fn method_with(op: HeapInst) -> Declaration {
        let inst = Inst::new(PathConds::default(), InstKind::Heap(op));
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
            b.body.insts = vec![Inst::new(PathConds::default(), InstKind::Heap(exhale))];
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
