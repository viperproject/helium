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

use crate::vmir::{
    Amounts, Declaration, HeapInst, Inst, InstKind, MemberId, Method, Opening, Precond, Program,
    PureInst, ResourceBody, Type,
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
    /// A permission temp read outside the block that defines it. Permissions are
    /// **block-local** by construction: a permission has no join (heaps own
    /// those), so nothing may carry one across a block boundary. Carries the
    /// member name and the offending `p` index.
    PermTempEscapesBlock(String, usize),
    /// A snapshot is available exactly when the exhaled resource is self-framed.
    InvalidExhaleOutputs(MemberId, crate::vmir::ExhaleOutputs),
    /// `member` uses `resource`, whose amounts are [`Amounts::Exact`], at a share of
    /// it. Carries both names.
    ShareOfExactResource { member: String, resource: String },
    /// `member` leaves a call of `callee` closed ([`Opening::Closed`]), which has a body and
    /// is not [`opaque`](crate::vmir::Function::opaque). Carries both names.
    ClosedCall { member: String, callee: String },
    /// An amount in the body of a chunk set is a `wildcard`. It stands in front of the
    /// set ([`QuantChunks::wildcard`](crate::vmir::QuantChunks::wildcard)), since it is
    /// one amount for all locations. Carries the member name.
    WildcardInSet(String),
}

impl std::fmt::Display for AnalysisError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::InvalidExhaleOutputs(target, outputs) => {
                write!(
                    f,
                    "invalid exhale outputs {outputs:?} for member {}",
                    target.0
                )
            }
            Self::CircularDependencies(cycles) => {
                let cycles: Vec<String> = cycles.iter().map(Cycle::to_string).collect();
                write!(f, "{}", cycles.join("; "))
            }
            Self::ShareOfExactResource { member, resource } => write!(
                f,
                "{member}: uses a share of `{resource}`, whose amounts are exact"
            ),
            Self::ClosedCall { member, callee } => write!(
                f,
                "{member}: closed call of `{callee}`, which has a body and is not opaque"
            ),
            Self::WildcardInSet(member) => write!(
                f,
                "{member}: a `wildcard` in the body of a chunk set, not in front of it"
            ),
            Self::PermTempEscapesBlock(name, i) => {
                write!(f, "{name}: permission temp p{i} read outside its block")
            }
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
    for id in program.decls.keys() {
        check_instructions(&program, id)?;
    }
    dump_callgraph(&dep_graph, &program);
    Ok(AnalyzedProgram {
        program,
        dep_graph,
        scc_order,
    })
}

/// Check that exhale binders agree with their resource, that each permission temporary
/// is defined earlier in its own block, that only a resource whose amounts are per
/// share is inhaled or exhaled at a share ([`Amounts`]), and that only a call of an opaque
/// function hides a body ([`Opening::Closed`]).
fn check_instructions(program: &Program, member: MemberId) -> Result<(), AnalysisError> {
    use crate::vmir::{HeapInst, PermInst, PermVal};

    // The first p index of this block, and for each p temp so far whether it is a
    // whole or nothing. Threaded across phases and blocks in stored order — the same
    // numbering the display walker and the verifier's eval state use.
    fn phase(
        insts: &[Inst],
        block_base: usize,
        wholes: &mut Vec<bool>,
        program: &Program,
        member: MemberId,
    ) -> Result<(), AnalysisError> {
        // In a body whose amounts are per share, even `write` is only a share.
        let exact = program.amounts(member) == Amounts::Exact;
        for inst in insts {
            let check = |pv: &PermVal| match pv {
                PermVal::Temp(i) if *i < block_base || *i >= wholes.len() => Err(
                    AnalysisError::PermTempEscapesBlock(program.name(member).to_string(), *i),
                ),
                _ => Ok(()),
            };
            let whole = |wholes: &[bool], pv: &PermVal| match pv {
                PermVal::Temp(i) => wholes[*i],
                pv => *pv == PermVal::write() || *pv == PermVal::none(),
            };
            match &inst.kind {
                InstKind::Perm(PermInst::Ite(_, t, e)) => {
                    check(t)?;
                    check(e)?;
                    wholes.push(whole(wholes, t) && whole(wholes, e));
                }
                InstKind::Heap(
                    HeapInst::Add { perm, .. }
                    | HeapInst::Sub { perm, .. }
                    | HeapInst::Inhale { perm, .. },
                ) => check(perm)?,
                InstKind::Heap(
                    hi @ HeapInst::Exhale {
                        call,
                        outputs,
                        perm,
                        ..
                    },
                ) => {
                    check(perm)?;
                    if !matches!(program.decls.get(call.resource),
                        Some(Declaration::Resource(r)) if r.is_self_framed() == hi.yields_val())
                    {
                        return Err(AnalysisError::InvalidExhaleOutputs(call.resource, *outputs));
                    }
                }
                InstKind::Pure(_, PureInst::FunctionCall(call))
                    if call.opening == Opening::Closed
                        && matches!(program.decls.get(call.function),
                            Some(Declaration::Function(f)) if f.body.is_some() && !f.opaque) =>
                {
                    return Err(AnalysisError::ClosedCall {
                        member: program.name(member).to_string(),
                        callee: program.name(call.function).to_string(),
                    });
                }
                // Each quantifier has its own instruction stream and temporary numbering.
                InstKind::Pure(_, PureInst::Forall(q)) => {
                    phase(&q.body.insts, 0, &mut vec![], program, member)?
                }
                InstKind::Heap(HeapInst::AddForall { q, .. } | HeapInst::SubForall { q, .. }) => {
                    phase(&q.body.insts, 0, &mut vec![], program, member)?;
                    if q.body.contains_wc_permission() {
                        let member = program.name(member).to_string();
                        return Err(AnalysisError::WildcardInSet(member));
                    }
                }
                _ => {}
            }
            if let InstKind::Heap(
                hi @ (HeapInst::Inhale { call, perm, .. } | HeapInst::Exhale { call, perm, .. }),
            ) = &inst.kind
                && let Some(Declaration::Resource(r)) = program.decls.get(call.resource)
                && r.amounts == Amounts::Exact
            {
                // A frame-only exhale takes nothing: it asks for each permission alone,
                // and not whether they are held together.
                let taken = hi.frame_exhale().is_none();
                if !(exact && taken && whole(wholes, perm)) {
                    return Err(AnalysisError::ShareOfExactResource {
                        member: program.name(member).to_string(),
                        resource: program.name(call.resource).to_string(),
                    });
                }
            }
        }
        Ok(())
    }

    match &program.decls[member] {
        Declaration::Method(m) => {
            let mut wholes = vec![];
            for blk in &m.blocks {
                let base = wholes.len();
                phase(&blk.join, base, &mut wholes, program, member)?;
                phase(&blk.body, base, &mut wholes, program, member)?;
            }
        }
        // Every other body is a single straight-line stream — one block.
        Declaration::Function(f) => {
            if let Some(b) = &f.body {
                phase(&b.insts, 0, &mut vec![], program, member)?;
            }
        }
        Declaration::Resource(r) => phase(&r.body.insts, 0, &mut vec![], program, member)?,
        Declaration::Axiom(a) => phase(&a.body.insts, 0, &mut vec![], program, member)?,
        _ => {}
    }
    Ok(())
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
    // declarations (which are not nodes).
    let mut deps = Vec::new();
    for (id, decl) in program.decls.iter_enumerated() {
        if !graph.contains_node(id) {
            continue;
        }
        deps.clear();
        decl_deps(decl, &mut deps);
        for &dep in &deps {
            if graph.contains_node(dep) {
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
/// ids are minted by the verifier). A location head (`TrigHead::Loc`) is not one,
/// for the reason an address-typed call is not (see [`inst_deps`]): a predicate
/// quantifying over its own instances, triggered on them, would be a self-cycle.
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
/// callee of each non-address `FunctionCall`, and the resource of each
/// inhale/exhale. Shared by resource, method, and function bodies.
///
/// An **address-typed** `FunctionCall` (result `Type::Addr`) is NOT a dependency:
/// forming an address needs no certificate, and a predicate's address function is
/// the predicate's own id, so treating it as a dependency would make a recursive
/// predicate (`acc(P(this.next))` in `P`'s body) a self-cycle.
///
/// This is what keeps a desugared `fold`/`unfold` scheduled correctly now that
/// neither is a variant: the pair's resource half is an inhale/exhale naming the
/// predicate, so the dependency is recorded there, while its `P@addr(args)` half
/// is address-typed and skipped by the rule above.
fn inst_deps(insts: &[Inst], out: &mut Vec<MemberId>) {
    for inst in insts {
        match &inst.kind {
            InstKind::Pure(ty, PureInst::FunctionCall(fc)) if !matches!(ty, Type::Addr { .. }) => {
                out.push(fc.function)
            }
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
    use crate::vmir::{
        Block, BlockId, Function, FunctionBody, FunctionCall, HeapInst, HeapVal, Inst, InstKind,
        PathConds, PermVal, Precond, Preds, Resource, ResourceCall, Val,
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
            let p = program(
                &["requires", "ensures", "caller"],
                vec![
                    resource_requiring(None),
                    resource_requiring(Some(req)),
                    caller,
                ],
            );
            assert!(matches!(analyze(p),
                Err(AnalysisError::InvalidExhaleOutputs(id, found)) if (id, found) == (resource, outputs)));
        }
    }

    /// A resource with exact amounts is used as a whole, and not from a body whose own
    /// amounts are per share, where a whole is a share.
    #[test]
    fn exact_resource_is_not_scaled() {
        let half = num::BigRational::new(1.into(), 2.into());
        let half = PermVal::Amount(Val::Literal(crate::vmir::Literal::Real(half)));
        for (used, user, perm, accepted) in [
            (Amounts::Exact, Amounts::Exact, PermVal::write(), true),
            (Amounts::Exact, Amounts::Exact, half.clone(), false),
            (Amounts::Exact, Amounts::Exact, PermVal::Wildcard, false),
            (Amounts::Exact, Amounts::PerShare, PermVal::write(), false),
            (Amounts::PerShare, Amounts::Exact, half.clone(), true),
            (
                Amounts::PerShare,
                Amounts::PerShare,
                PermVal::Wildcard,
                true,
            ),
        ] {
            let mut decls = vec![resource_requiring(None), resource_requiring(None)];
            let inhale = HeapInst::Inhale {
                bind: crate::vmir::Bind::Fresh,
                base: HeapVal::Empty,
                call: ResourceCall {
                    resource: MemberId(0),
                    args: vec![],
                },
                perm: perm.clone(),
            };
            let [Declaration::Resource(a), Declaration::Resource(b)] = &mut decls[..] else {
                unreachable!()
            };
            (a.amounts, b.amounts) = (used, user);
            b.body.insts = vec![Inst::new(PathConds::default(), InstKind::Heap(inhale))];
            let result = analyze(program(&["used", "user"], decls));
            match result {
                Ok(_) => assert!(accepted, "{used:?} from {user:?} at {perm:?}"),
                Err(AnalysisError::ShareOfExactResource { member, resource }) => {
                    assert!(!accepted, "{used:?} from {user:?} at {perm:?}");
                    assert_eq!((&*member, &*resource), ("user", "used"));
                }
                Err(e) => panic!("{e}"),
            }
        }
    }

    /// The `wildcard` of a chunk set stands in front of it, not in its body, and not in a
    /// permission temp of its body.
    #[test]
    fn wildcard_in_a_set_is_rejected() {
        use crate::vmir::{Bind, PermInst, PermVal, QuantBody, QuantChunks};

        let arm = PermInst::Ite(
            Val::Literal(crate::vmir::Literal::Bool(true)),
            PermVal::Wildcard,
            PermVal::none(),
        );
        let arm = Inst::new(PathConds::default(), InstKind::Perm(arm));
        for (insts, perm, accepted) in [
            (vec![], PermVal::write(), true),
            (vec![], PermVal::Wildcard, false),
            (vec![arm], PermVal::Temp(0), false),
        ] {
            let q = QuantChunks {
                binder_base: 0,
                bound: Box::new([Type::Ref]),
                triggers: Box::new([]),
                loc_ty: Type::Int,
                wildcard: true,
                body: QuantBody {
                    insts,
                    loc: Val::Temp(0),
                    perm,
                },
            };
            let inhale = method_with(HeapInst::AddForall {
                base: HeapVal::Empty,
                q: Box::new(q),
                bind: Bind::Fresh,
            });
            match analyze(program(&["m"], vec![inhale])) {
                Ok(_) => assert!(accepted),
                Err(AnalysisError::WildcardInSet(member)) => {
                    assert!(!accepted);
                    assert_eq!(member, "m");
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
        // A requires B, B requires C; method M calls A.
        let a = MemberId(0);
        let b = MemberId(1);
        let c = MemberId(2);
        let prog = program(
            &["A", "B", "C", "M"],
            vec![
                resource_requiring(Some(b)),
                resource_requiring(Some(c)),
                resource_requiring(None),
                method_with(HeapInst::Inhale {
                    bind: crate::vmir::Bind::Fresh,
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
        let m = MemberId(3);
        // Linear chain → unique dependency-first SCC order (all singletons).
        let order: Vec<MemberId> = analyzed.scc_order.iter().map(|scc| scc[0]).collect();
        assert_eq!(order, vec![c, b, a, m]);
        // Stored graph carries the dependency edges.
        assert!(analyzed.dep_graph.contains_edge(c, b));
        assert!(analyzed.dep_graph.contains_edge(b, a));
        assert!(analyzed.dep_graph.contains_edge(a, m));
        // None of these are recursive.
        assert!(analyzed.recursive_scc(a).is_none());
    }

    /// A call may hide the body of an opaque function only.
    #[test]
    fn closed_call_needs_an_opaque_callee() {
        for (opaque, opening, accepted) in [
            (false, Opening::Open, true),
            (false, Opening::Closed, false),
            (true, Opening::Open, true),
            (true, Opening::Closed, true),
        ] {
            let mut decls = vec![function_calling(MemberId(0)), function_calling(MemberId(0))];
            let [Declaration::Function(callee), Declaration::Function(caller)] = &mut decls[..]
            else {
                unreachable!()
            };
            callee.opaque = opaque;
            let body = caller.body.as_mut().unwrap();
            let InstKind::Pure(_, PureInst::FunctionCall(call)) = &mut body.insts[0].kind else {
                unreachable!()
            };
            call.opening = opening;
            match analyze(program(&["callee", "caller"], decls)) {
                Ok(_) => assert!(accepted, "{opening:?} call, opaque: {opaque}"),
                Err(AnalysisError::ClosedCall { member, callee }) => {
                    assert!(!accepted, "{opening:?} call, opaque: {opaque}");
                    assert_eq!((&*member, &*callee), ("caller", "callee"));
                }
                Err(e) => panic!("{e}"),
            }
        }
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
