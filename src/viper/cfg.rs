//! Control-flow analysis of a typed Viper method body.
//!
//! Builds a basic-block CFG from the structured `If`/`Block` statements and the
//! `Label`/`Goto` jumps. We analyse Viper here; VMIR is always emitted flat, so
//! a later linearization pass walks this CFG (topologically, with the back edges
//! cut) to emit PathCond-gated straight-line VMIR.
//!
//! Loops are **detected**, not rejected: a `goto` forming a back edge (and a
//! `while`, which is desugared into that same shape here) makes the block graph
//! cyclic, and [`viper::loops`](crate::viper::loops) identifies the back edges.
//! Cutting them leaves a DAG, so [`Loops::order`] and [`Cfg::predecessors`]
//! — and hence the `preds precede` invariant the VMIR lowering and the verifier
//! both assume — stay valid whether or not the method loops. Every loop head is
//! normalised to a single in-edge by a pre-header, and an edge that leaves a loop is
//! the only one into its block.
//!
//! Only a loop that is entered at more than one point is rejected, as
//! [`CfgError::JumpIntoLoop`]: a cycle, or a `while` with a jump past its head.

use crate::dhash::{HashMap, HashSet};
use std::collections::BTreeSet;

use derive_more::{From, Into};
use lasso::Spur;
use petgraph::prelude::DiGraphMap;
use typed_index_collections::TiVec;

use crate::viper::typed::{PureMethodExp, SpatialMethodExp, Statement, StmtBlock, TypedIdent};

/// The loop structure of a method body, over its block ids.
pub type Loops = crate::viper::loops::Loops<BlockId>;

/// One natural loop of a method body.
pub type Loop = crate::viper::loops::Loop<BlockId>;

/// Index of a basic block within a [`Cfg`].
#[derive(Debug, From, Into, Eq, PartialEq, PartialOrd, Ord, Hash, Clone, Copy)]
pub struct BlockId(pub usize);

/// How a basic block transfers control to its successor(s).
#[derive(Debug, Clone)]
pub enum Terminator {
    /// Unconditional successor (a fall-through or an explicit `goto`).
    Goto(BlockId),
    /// Two-way branch on a pure condition (from an `if`).
    Branch {
        cond: PureMethodExp,
        then_: BlockId,
        else_: BlockId,
    },
    /// Method exit — control falls off the end of the body.
    Return,
}

/// A maximal straight-line run of statements with a single entry and a single
/// terminator.
#[derive(Debug, Clone)]
pub struct BasicBlock {
    pub stmts: Vec<Statement>,
    pub term: Terminator,
    /// The source label this block is the target of, if any (also an `old[L]`
    /// heap-capture point).
    pub label: Option<Spur>,
    /// The invariant declared on this `while` head or label (`label L invariant A`),
    /// all clauses conjoined.
    pub invariant: Option<SpatialMethodExp>,
    /// The head of the innermost `while` whose body has this block.
    pub in_while: Option<BlockId>,
}

/// The basic-block control-flow graph of a method body. Cyclic exactly when the
/// method can loop; `loops.back_edges` are the edges to cut to get a DAG back.
#[derive(Debug, Clone)]
pub struct Cfg {
    pub blocks: TiVec<BlockId, BasicBlock>,
    pub entry: BlockId,
    pub labels: HashMap<Spur, BlockId>,
    /// Loop structure and order of the blocks that can be reached. Dead code
    /// behind a `goto` stays in `blocks` and `labels`, but it is in no loop, not in
    /// the order, and nobody's predecessor.
    pub loops: Loops,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CfgError {
    /// A loop entered at more than one point. The label is one in the loop, not
    /// always the target of the jump. Rust MIR from `loop`/`while`/`for` is always reducible, so this only
    /// arises from hand-written `goto` spaghetti.
    JumpIntoLoop(Spur),
    /// A `goto` targets a label that is never declared.
    UndefinedLabel(Spur),
}

/// Which outgoing edge of a predecessor reaches a block: an unconditional
/// `goto`/fall-through, or the then/else arm of a `Branch` (the branch
/// condition must hold / must not hold to take it).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EdgeSide {
    Goto,
    Then,
    Else,
}

impl Cfg {
    /// For each block, its predecessors in the order of their ids, paired with
    /// the edge that reaches it.
    ///
    /// **Back edges are excluded.** A loop head's entry state is the cut state —
    /// the havoc plus the invariant — not a merge of where control came from, so
    /// a back edge contributes nothing to reach it. That is what lets a head be
    /// lowered from its single forward predecessor.
    pub fn predecessors(&self) -> TiVec<BlockId, Vec<(BlockId, EdgeSide)>> {
        let mut preds: TiVec<BlockId, Vec<(BlockId, EdgeSide)>> =
            self.blocks.iter().map(|_| Vec::new()).collect();
        let mut live = self.loops.order.clone();
        live.sort();
        for id in live {
            let mut push = |t: BlockId, side| {
                if !self.loops.is_back_edge(id, t) {
                    preds[t].push((id, side));
                }
            };
            match &self.blocks[id].term {
                Terminator::Goto(t) => push(*t, EdgeSide::Goto),
                Terminator::Branch { then_, else_, .. } => {
                    push(*then_, EdgeSide::Then);
                    push(*else_, EdgeSide::Else);
                }
                Terminator::Return => {}
            }
        }
        preds
    }

    /// The variables that are declared in code that is never reached.
    pub fn skipped_declarations(&self) -> impl Iterator<Item = &TypedIdent> {
        let live: HashSet<BlockId> = self.loops.order.iter().copied().collect();
        let dead = self
            .blocks
            .iter_enumerated()
            .filter(move |(id, _)| !live.contains(id));
        let stmts = dead.flat_map(|(_, block)| &block.stmts);
        stmts.flat_map(|stmt| match stmt {
            Statement::Var(vars, _) => vars.as_slice(),
            _ => &[],
        })
    }
}

/// Build the basic-block CFG of a method body, rejecting irreducible control
/// flow and `goto`s to undefined labels.
pub fn build_cfg(body: &StmtBlock) -> Result<Cfg, CfgError> {
    let mut builder = Builder::default();
    let entry = builder.new_block();
    // Control reaching the end of the body (any still-open block) returns.
    if let Some(tail) = builder.process(&body.0, Some(entry)) {
        builder.open_seal(tail, Terminator::Return);
    }
    builder.finish(entry)
}

#[derive(Default)]
struct Builder {
    blocks: TiVec<BlockId, BlockData>,
    /// Block for each label seen (declared or merely referenced by a `goto`).
    labels: HashMap<Spur, BlockId>,
    /// Labels actually declared by a `label` statement (a subset of `labels`).
    defined: HashSet<Spur>,
    /// The head of the `while` whose body is being processed.
    in_while: Option<BlockId>,
}

#[derive(Default)]
struct BlockData {
    stmts: Vec<Statement>,
    term: Option<Terminator>,
    label: Option<Spur>,
    invariant: Option<SpatialMethodExp>,
    in_while: Option<BlockId>,
}

impl Builder {
    fn new_block(&mut self) -> BlockId {
        self.blocks.push_and_get_key(BlockData {
            in_while: self.in_while,
            ..Default::default()
        })
    }

    /// The block for label `l`, created on first reference (a `goto` may precede
    /// the `label` declaration).
    fn label_block(&mut self, l: Spur) -> BlockId {
        if let Some(&b) = self.labels.get(&l) {
            return b;
        }
        let b = self.new_block();
        self.blocks[b].label = Some(l);
        self.labels.insert(l, b);
        b
    }

    /// Set a block's terminator, but only if it is still open (the first
    /// terminator wins).
    fn open_seal(&mut self, b: BlockId, t: Terminator) {
        if self.blocks[b].term.is_none() {
            self.blocks[b].term = Some(t);
        }
    }

    /// The current open block, creating a fresh one at an unreachable point
    /// (`*cur == None`, e.g. just after a `goto`) so a statement is not dropped.
    fn ensure(&mut self, cur: &mut Option<BlockId>) -> BlockId {
        if let Some(b) = *cur {
            return b;
        }
        let b = self.new_block();
        *cur = Some(b);
        b
    }

    /// Process a statement sequence starting in `cur` (an open block, or `None`
    /// at an unreachable point). Returns the open block control reaches after
    /// the sequence, or `None` if it ends unreachable (e.g. after a `goto`).
    fn process(&mut self, stmts: &[Statement], mut cur: Option<BlockId>) -> Option<BlockId> {
        for s in stmts {
            match s {
                Statement::If(cond, then, els) => {
                    let b = self.ensure(&mut cur);
                    let then_e = self.new_block();
                    let else_e = self.new_block();
                    self.open_seal(
                        b,
                        Terminator::Branch {
                            cond: cond.clone(),
                            then_: then_e,
                            else_: else_e,
                        },
                    );
                    let then_x = self.process(&then.0, Some(then_e));
                    let else_stmts = els.as_ref().map(|b| b.0.as_slice()).unwrap_or(&[]);
                    let else_x = self.process(else_stmts, Some(else_e));
                    // Arms that fall through merge; arms ending in goto/return
                    // (returned `None`) do not.
                    let merge = self.new_block();
                    if let Some(tx) = then_x {
                        self.open_seal(tx, Terminator::Goto(merge));
                    }
                    if let Some(ex) = else_x {
                        self.open_seal(ex, Terminator::Goto(merge));
                    }
                    cur = Some(merge);
                }
                Statement::Block(inner) => {
                    cur = self.process(&inner.0, cur);
                }
                Statement::Label(l, invariant) => {
                    self.defined.insert(*l);
                    let lb = self.label_block(*l);
                    // The block may already exist (a `goto` referenced the label
                    // before its declaration); the declaration is what carries
                    // the invariant and says where the block belongs.
                    self.blocks[lb].invariant = invariant.clone();
                    self.blocks[lb].in_while = self.in_while;
                    if let Some(b) = cur {
                        self.open_seal(b, Terminator::Goto(lb));
                    }
                    cur = Some(lb);
                }
                Statement::Goto(l) => {
                    let lb = self.label_block(*l);
                    let b = self.ensure(&mut cur);
                    self.open_seal(b, Terminator::Goto(lb));
                    cur = None;
                }
                // `while (c) invariant A { BODY }` becomes the block structure a
                // hand-written `goto` loop already produces. The blocks of the body
                // also note their head, because a `while` is a loop as a whole:
                //
                //   pred ──> head[invs] ──c──> body ──> (back edge) ──> head
                //                        └─!c─> exit
                //
                // Desugared here rather than upstream because the head needs no
                // name: the CFG identifies blocks by `BlockId` and invariants ride
                // on the block, so a `label`+`goto` rewrite would mint a synthetic
                // identifier for nothing.
                Statement::While(cond, invariant, body) => {
                    let b = self.ensure(&mut cur);
                    let head = self.new_block();
                    self.blocks[head].invariant = invariant.clone();
                    self.open_seal(b, Terminator::Goto(head));

                    let body_e = self.new_block();
                    let exit = self.new_block();
                    self.blocks[body_e].in_while = Some(head);
                    self.open_seal(
                        head,
                        Terminator::Branch {
                            cond: cond.clone(),
                            then_: body_e,
                            else_: exit,
                        },
                    );
                    // The back edge — the whole point of the construct. A body
                    // that ends unreachable (`goto`/`return`) has none, exactly
                    // as with an `if` arm.
                    let outer = self.in_while.replace(head);
                    if let Some(bx) = self.process(&body.0, Some(body_e)) {
                        self.open_seal(bx, Terminator::Goto(head));
                    }
                    self.in_while = outer;
                    cur = Some(exit);
                }
                // Everything else is straight-line: append to the current block.
                _ => {
                    let b = self.ensure(&mut cur);
                    self.blocks[b].stmts.push(s.clone());
                }
            }
        }
        cur
    }

    fn finish(self, entry: BlockId) -> Result<Cfg, CfgError> {
        let Builder {
            blocks,
            labels,
            defined,
            in_while: _,
        } = self;

        // Every referenced label must be declared.
        for &l in labels.keys() {
            if !defined.contains(&l) {
                return Err(CfgError::UndefinedLabel(l));
            }
        }

        // Finalize: a still-open block falls off the end → Return.
        let blocks: TiVec<BlockId, BasicBlock> = blocks
            .into_iter()
            .map(|bd| BasicBlock {
                stmts: bd.stmts,
                term: bd.term.unwrap_or(Terminator::Return),
                label: bd.label,
                invariant: bd.invariant,
                in_while: bd.in_while,
            })
            .collect();

        // Detect loops rather than reject them. Cutting the back edges leaves a
        // DAG, which gives the order in which a block's predecessors precede it
        // (the VMIR lowering and the verifier both assume that).
        let mut blocks = blocks;
        let mut loops = detect(&blocks, entry)?;

        // Give every loop head a single in-edge, so the lowering has one place
        // to establish the invariant and one frame to restore on exit. Distinct
        // in-edges would otherwise each carry their own residual heap.
        if insert_preheaders(&mut blocks, &loops, entry) {
            // Block ids moved; re-derive rather than patching the structure.
            loops = detect(&blocks, entry)?;
        }
        if split_shared_exits(&mut blocks, &loops) {
            loops = detect(&blocks, entry)?;
        }

        Ok(Cfg {
            blocks,
            entry,
            labels,
            loops,
        })
    }
}

/// Natural-loop detection over the block graph.
fn detect(blocks: &TiVec<BlockId, BasicBlock>, entry: BlockId) -> Result<Loops, CfgError> {
    let graph = block_graph(blocks, entry);
    // The heads of the `while`s around a block, the innermost first. One whose head is
    // not reached is no loop; what is reached of its body belongs to those around it.
    let whiles_around = |id: BlockId| {
        std::iter::successors(blocks[id].in_while, |&head| blocks[head].in_while)
            .filter(|&head| graph.contains_node(head))
    };
    let mut whiles: HashMap<BlockId, Vec<BlockId>> = HashMap::default();
    for id in graph.nodes() {
        if let Some(head) = whiles_around(id).next() {
            whiles.entry(head).or_default().push(id);
        }
    }
    Loops::detect(&graph, entry, &whiles).map_err(|cycle| {
        // A jump from outside of a `while` into its body (the target of the edge from
        // the head has no label). Without one, every way
        // through a `while` passes its head, so what closes the cycle is a jump to a
        // label in it.
        let into_a_while = graph.all_edges().find_map(|(from, to, _)| {
            let mut heads = whiles_around(to);
            heads
                .any(|head| whiles_around(from).all(|other| other != head))
                .then_some(blocks[to].label?)
        });
        let in_the_cycle = || cycle.into_iter().find_map(|id| blocks[id].label);
        let label = into_a_while.or_else(in_the_cycle);
        CfgError::JumpIntoLoop(label.expect("only a jump gives a loop a second entry"))
    })
}

/// Insert a pre-header before every loop head reached by more than one forward
/// (non-back) edge: a fresh block that all those edges are redirected to, which
/// then falls through to the head.
///
/// Returns whether anything was inserted.
///
/// A head is left alone when it already has a single in-edge — the common case,
/// and the one where adding a block would only cost a redundant join.
fn insert_preheaders(
    blocks: &mut TiVec<BlockId, BasicBlock>,
    loops: &Loops,
    entry: BlockId,
) -> bool {
    let mut inserted = false;
    for l in &loops.loops {
        let head = l.head;
        // Forward predecessors only: a back edge is the loop repeating, not an
        // entry into it.
        let is_entry = |&id: &BlockId| {
            successors(&blocks[id].term).contains(&head) && !loops.is_back_edge(id, head)
        };
        let in_edges: Vec<BlockId> = loops.order.iter().copied().filter(is_entry).collect();
        // The entry block being the head means control also arrives from outside
        // the graph, which counts as an in-edge.
        if in_edges.len() + usize::from(head == entry) <= 1 {
            continue;
        }
        insert_before(blocks, head, in_edges);
        inserted = true;
    }
    inserted
}

/// Give every edge that leaves a loop a block of its own if other edges enter its
/// target too, so that the lowering has one place to give back the frame of the loop.
///
/// Returns whether anything was inserted.
fn split_shared_exits(blocks: &mut TiVec<BlockId, BasicBlock>, loops: &Loops) -> bool {
    let mut sources: TiVec<BlockId, Vec<BlockId>> = blocks.iter().map(|_| Vec::new()).collect();
    for &id in &loops.order {
        for target in successors(&blocks[id].term) {
            sources[target].push(id);
        }
    }
    let mut inserted = false;
    for (target, sources) in sources.into_iter_enumerated() {
        if sources.len() > 1 {
            for source in sources {
                if loops.classify(source, target).is_exit() {
                    insert_before(blocks, target, [source]);
                    inserted = true;
                }
            }
        }
    }
    inserted
}

/// Send the edges from `sources` to `target` through a new block.
fn insert_before(
    blocks: &mut TiVec<BlockId, BasicBlock>,
    target: BlockId,
    sources: impl IntoIterator<Item = BlockId>,
) {
    let in_while = blocks[target].in_while;
    let new = blocks.push_and_get_key(BasicBlock {
        stmts: Vec::new(),
        term: Terminator::Goto(target),
        label: None,
        invariant: None,
        in_while,
    });
    for source in sources {
        retarget(&mut blocks[source].term, target, new);
    }
}

/// Repoint every `from` successor of a terminator at `to`.
fn retarget(term: &mut Terminator, from: BlockId, to: BlockId) {
    match term {
        Terminator::Goto(b) => {
            if *b == from {
                *b = to;
            }
        }
        Terminator::Branch { then_, else_, .. } => {
            if *then_ == from {
                *then_ = to;
            }
            if *else_ == from {
                *else_ = to;
            }
        }
        Terminator::Return => {}
    }
}

/// The blocks a terminator transfers control to.
fn successors(t: &Terminator) -> Vec<BlockId> {
    match t {
        Terminator::Goto(b) => vec![*b],
        Terminator::Branch { then_, else_, .. } => vec![*then_, *else_],
        Terminator::Return => vec![],
    }
}

/// The blocks that can be reached from `entry`, and the edges between them. Both
/// are added in the order of the ids. Where several topological orders are possible,
/// that decides which one is taken, and an `old[L]` can depend on it.
fn block_graph(blocks: &TiVec<BlockId, BasicBlock>, entry: BlockId) -> DiGraphMap<BlockId, ()> {
    let mut live = BTreeSet::new();
    let mut stack = vec![entry];
    while let Some(id) = stack.pop() {
        if live.insert(id) {
            stack.extend(successors(&blocks[id].term));
        }
    }
    let mut g = DiGraphMap::new();
    for &id in &live {
        g.add_node(id);
    }
    for &id in &live {
        for succ in successors(&blocks[id].term) {
            g.add_edge(id, succ, ());
        }
    }
    g
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::viper::typed::{Literal, PureExpKind, Statement, StmtBlock, Type, TypedPureExp};
    use lasso::Rodeo;

    /// A trivial straight-line statement (contents irrelevant to the CFG).
    fn nop() -> Statement {
        Statement::Var(vec![], None)
    }

    /// A trivial pure condition for `if`s.
    fn cond() -> PureMethodExp {
        TypedPureExp {
            ty: Type::Bool,
            exp: Box::new(PureExpKind::Const(Literal::Bool(true))),
        }
    }

    fn block(stmts: Vec<Statement>) -> StmtBlock {
        StmtBlock(stmts)
    }

    #[test]
    fn straight_line_is_one_block() {
        let cfg = build_cfg(&block(vec![nop(), nop()])).unwrap();
        assert_eq!(cfg.blocks.len(), 1);
        let entry = &cfg.blocks[cfg.entry];
        assert_eq!(entry.stmts.len(), 2);
        assert!(matches!(entry.term, Terminator::Return));
    }

    #[test]
    fn if_else_branches_and_merges() {
        let body = block(vec![Statement::If(
            cond(),
            block(vec![nop()]),
            Some(block(vec![nop()])),
        )]);
        let cfg = build_cfg(&body).unwrap();
        // entry(branch) + then + else + merge.
        assert_eq!(cfg.blocks.len(), 4);
        let Terminator::Branch { then_, else_, .. } = cfg.blocks[cfg.entry].term else {
            panic!("entry should branch");
        };
        // Both arms fall through to the same merge block, which returns.
        let Terminator::Goto(tm) = cfg.blocks[then_].term else {
            panic!("then arm should fall through")
        };
        let Terminator::Goto(em) = cfg.blocks[else_].term else {
            panic!("else arm should fall through")
        };
        assert_eq!(tm, em);
        assert!(matches!(cfg.blocks[tm].term, Terminator::Return));
    }

    #[test]
    fn if_without_else_routes_else_to_merge() {
        let body = block(vec![Statement::If(cond(), block(vec![nop()]), None)]);
        let cfg = build_cfg(&body).unwrap();
        assert_eq!(cfg.blocks.len(), 4);
        let Terminator::Branch { then_, else_, .. } = cfg.blocks[cfg.entry].term else {
            panic!("entry should branch");
        };
        // Both arms reach the same merge block.
        let Terminator::Goto(tm) = cfg.blocks[then_].term else {
            panic!()
        };
        let Terminator::Goto(em) = cfg.blocks[else_].term else {
            panic!()
        };
        assert_eq!(tm, em);
    }

    #[test]
    fn forward_goto_is_acyclic() {
        let mut r = Rodeo::default();
        let l = r.get_or_intern("L");
        let body = block(vec![
            Statement::Goto(l),
            nop(),
            Statement::Label(l, None),
            nop(),
        ]);
        let cfg = build_cfg(&body).unwrap();
        assert_eq!(cfg.labels.get(&l).copied(), Some(BlockId(1)));
        assert!(matches!(cfg.blocks[cfg.entry].term, Terminator::Goto(b) if b == BlockId(1)));
    }

    #[test]
    fn backward_goto_is_detected_as_a_loop() {
        let mut r = Rodeo::default();
        let l = r.get_or_intern("L");
        let body = block(vec![Statement::Label(l, None), nop(), Statement::Goto(l)]);
        let cfg = build_cfg(&body).expect("a back edge is a loop, not an error");
        assert_eq!(cfg.loops.loops.len(), 1);
        let head = cfg.loops.loops[0].head;
        assert_eq!(cfg.blocks[head].label, Some(l), "the label is the head");
        assert_eq!(cfg.loops.back_edges.len(), 1);
    }

    #[test]
    fn order_is_total_over_a_loop() {
        let mut r = Rodeo::default();
        let l = r.get_or_intern("L");
        let body = block(vec![Statement::Label(l, None), nop(), Statement::Goto(l)]);
        let cfg = build_cfg(&body).unwrap();
        assert_eq!(cfg.loops.order.len(), cfg.blocks.len());
    }

    /// A loop head's entry state is the cut state, so a back edge is not one of
    /// its predecessors.
    #[test]
    fn back_edge_is_not_a_predecessor() {
        let mut r = Rodeo::default();
        let l = r.get_or_intern("L");
        let body = block(vec![Statement::Label(l, None), nop(), Statement::Goto(l)]);
        let cfg = build_cfg(&body).unwrap();
        let head = cfg.loops.loops[0].head;
        let preds = cfg.predecessors();
        let (tail, _) = *cfg.loops.back_edges.iter().next().unwrap();
        assert!(
            !preds[head].iter().any(|(p, _)| *p == tail),
            "the back-edge tail must not reach the head as a predecessor"
        );
    }

    /// `while` becomes head/body/back-edge blocks, with the invariants on the
    /// head and no label minted for it.
    #[test]
    fn while_lowers_to_a_loop_head_without_a_label() {
        let body = block(vec![Statement::While(cond(), None, block(vec![nop()]))]);
        let cfg = build_cfg(&body).unwrap();
        assert_eq!(cfg.loops.loops.len(), 1);
        let head = cfg.loops.loops[0].head;
        assert!(
            cfg.blocks[head].label.is_none(),
            "a while head needs no name"
        );
        assert!(matches!(cfg.blocks[head].term, Terminator::Branch { .. }));
        assert!(cfg.labels.is_empty());
    }

    /// Two forward edges into one head collapse onto a single pre-header, so the
    /// lowering has one place to establish the invariant and one frame.
    #[test]
    fn multiple_in_edges_get_a_preheader() {
        let mut r = Rodeo::default();
        let l = r.get_or_intern("L");
        // if (c) { goto L } ; label L ; nop ; goto L
        let body = block(vec![
            Statement::If(cond(), block(vec![Statement::Goto(l)]), None),
            Statement::Label(l, None),
            nop(),
            Statement::Goto(l),
        ]);
        let cfg = build_cfg(&body).unwrap();
        let head = cfg.loops.loops[0].head;
        let preds = cfg.predecessors();
        assert_eq!(
            preds[head].len(),
            1,
            "every forward edge into the head goes through one pre-header"
        );
    }

    #[test]
    fn irreducible_control_flow_is_rejected() {
        let mut r = Rodeo::default();
        let (a, b) = (r.get_or_intern("A"), r.get_or_intern("B"));
        // if (c) { goto A } else { goto B } ; label A ; goto B ; label B ; goto A
        let body = block(vec![
            Statement::If(
                cond(),
                block(vec![Statement::Goto(a)]),
                Some(block(vec![Statement::Goto(b)])),
            ),
            Statement::Label(a, None),
            Statement::Goto(b),
            Statement::Label(b, None),
            Statement::Goto(a),
        ]);
        assert!(matches!(build_cfg(&body), Err(CfgError::JumpIntoLoop(_))));
    }

    /// The Prusti-emitted goto shape: an `if` whose arms both `goto` leaves an
    /// unreachable fall-through continuation, and the block it flows into sits in
    /// a loop. That dead edge is not a second entry, so the loop is reducible.
    /// Nor is the dead block part of the loop.
    #[test]
    fn dead_if_continuation_flowing_into_a_loop_is_accepted() {
        let mut r = Rodeo::default();
        let (h, x, y, e) = (
            r.get_or_intern("H"),
            r.get_or_intern("X"),
            r.get_or_intern("Y"),
            r.get_or_intern("E"),
        );
        // label H ; if (c) { goto E } else { goto X } ; label X ; goto Y ;
        // label Y ; goto H ; label E
        //
        // The block after the `if` is unreachable and falls through into `X`,
        // which is inside the `H` loop.
        let body = block(vec![
            Statement::Label(h, None),
            Statement::If(
                cond(),
                block(vec![Statement::Goto(e)]),
                Some(block(vec![Statement::Goto(x)])),
            ),
            Statement::Label(x, None),
            Statement::Goto(y),
            Statement::Label(y, None),
            Statement::Goto(h),
            Statement::Label(e, None),
        ]);
        let cfg = build_cfg(&body).expect("a dead in-edge does not make the loop irreducible");
        assert_eq!(cfg.loops.loops.len(), 1);
        let body = &cfg.loops.loops[0].body;
        assert!(body.iter().all(|b| cfg.loops.order.contains(b)));
    }

    #[test]
    fn goto_undefined_label_rejected() {
        let mut r = Rodeo::default();
        let l = r.get_or_intern("L");
        let body = block(vec![Statement::Goto(l)]);
        assert!(matches!(build_cfg(&body), Err(CfgError::UndefinedLabel(ll)) if ll == l));
    }

    #[test]
    fn arm_ending_in_goto_leaves_one_merge_predecessor() {
        let mut r = Rodeo::default();
        let l = r.get_or_intern("L");
        // if (c) { goto L } ; label L ; nop
        let body = block(vec![
            Statement::If(cond(), block(vec![Statement::Goto(l)]), None),
            Statement::Label(l, None),
            nop(),
        ]);
        let cfg = build_cfg(&body).unwrap();
        // No loop, label defined, builds fine.
        assert!(cfg.labels.contains_key(&l));
        let Terminator::Branch { then_, .. } = cfg.blocks[cfg.entry].term else {
            panic!("entry should branch");
        };
        // The then-arm jumps to the label, not the merge.
        assert!(
            matches!(cfg.blocks[then_].term, Terminator::Goto(b) if Some(&b) == cfg.labels.get(&l))
        );
    }
}
