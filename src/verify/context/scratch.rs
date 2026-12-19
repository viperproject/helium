//! The per-block scratch e-graph: ground plus the block cube, plus what the rules
//! derive from the two. Nothing else may enter it, so its graph is private and
//! the only writes are [`BlockScratch::build`] (clone ground, assume the cube),
//! the mirrors of a ground `add`/`union`, [`BlockScratch::import`] of a ground
//! term, rule runs, and [`BlockScratch::refine`] (hand the scratch to a block
//! whose cube is stronger, assuming the extra cube literals). There is deliberately no way to assume a fact in the
//! scratch alone: it would hold on every path of the block
//! (`tests/cases/failing/scratch_drops_guards/`). Reads are queries by
//! [`ScratchId`]; the graph itself is never handed out.
//!
//! The scratch records the cube it assumed ([`BlockScratch::assumed`]): anything
//! read off it holds under that cube only. Its ids are [`ScratchId`]s, so a scratch
//! id cannot be handed to ground (or a ground id to the scratch) by accident.

use crate::dhash::HashMap;
use crate::verify::context::graph_utils::{self, ProbeGraph};
use crate::verify::egraph::{EGraph as Graph, FALSE, Id, Level, TRUE};
use crate::verify::{lang::Symbolic, stats};
use crate::vmir::{Literal, Polarity};

/// An e-class id in a [`BlockScratch`]'s id space, never ground's.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) struct ScratchId(Id);

impl ScratchId {
    /// The id in a [`BlockScratch::detached_clone`] (a clone keeps its source's
    /// ids). The only way a scratch id becomes a plain id.
    pub(super) fn in_clone(self) -> Id {
        self.0
    }
}

/// A parallel "scratch" e-graph for one method block: a clone of ground taken at
/// build time with the block cube assumed, kept in sync with ground through the
/// `VerifyContext::add`/`VerifyContext::union` hooks. It saturates under the
/// full rule set (independently of ground), so it can discharge every obligation
/// in the block without re-cloning ground per obligation.
///
/// Id-space handling: ids present at build time are identical in both graphs
/// (clone preserves them), so a ground id below `watermark` translates to itself.
/// Ids minted after the build are mirrored through the `add`/`union` hooks into
/// `map`. A ground id at-or-above `watermark` that is *not* in the map (a
/// rule-derived operand, or an unmirrored recipe `build`) is imported on demand
/// from [`Graph::term`] — the term minted at that exact uncanonical id, never a
/// canonical-class representative.
pub(super) struct BlockScratch {
    egraph: Graph,
    /// The cube assumed at build time, as ground literals: everything the scratch
    /// derives holds only under it.
    assumed: Vec<(Id, Polarity)>,
    /// ground id → scratch id, for mints recorded since the clone.
    map: HashMap<Id, ScratchId>,
    /// Number of ids ground had minted at build time — the id-space boundary.
    watermark: usize,
}

impl BlockScratch {
    /// Clone `ground` and assume `cube`. A contradictory cube makes the graph
    /// inconsistent, not a panic.
    pub(super) fn build(ground: &Graph, cube: &[(Id, Polarity)]) -> Self {
        let mut egraph = ground.scratch_clone();
        // Ids are minted in order and never reused, so this is the id-space
        // boundary.
        let watermark = egraph.len();
        for (id, pol) in cube {
            egraph.union(*id, literal(*pol));
        }
        egraph.rebuild();
        Self {
            egraph,
            assumed: cube.to_vec(),
            map: HashMap::default(),
            watermark,
        }
    }

    /// Whether this scratch may be handed to a block whose cube is `cube`:
    /// every literal it assumed is in `cube`, so `cube ⇒ assumed` and all it
    /// derived still holds there. Syntactic on raw ids, which is all the
    /// hand-over needs. The translator's BDD can phrase a child's cube
    /// differently from its parent's, and then the child builds afresh.
    pub(super) fn serves(&self, cube: &[(Id, Polarity)]) -> bool {
        self.assumed.iter().all(|lit| cube.contains(lit))
    }

    /// Hand this scratch to a block with the stronger cube `cube`: assume the
    /// literals it lacks and record `cube` as assumed. Consumes `self`, because
    /// once the new literals are in, the graph is wrong for every other block,
    /// and a sibling (which assumes the opposite branch literal) in particular.
    ///
    /// This is the one write besides [`Self::build`] that assumes anything, and
    /// what it assumes is the new owner's cube, not an arbitrary fact. Panics
    /// unless [`Self::serves`] holds: refining a scratch the cube does not
    /// imply would leak the old cube's consequences into the new block.
    pub(super) fn refine(mut self, ground: &Graph, cube: &[(Id, Polarity)]) -> Self {
        assert!(
            self.serves(cube),
            "a block scratch was handed to a block whose cube does not imply it"
        );
        for lit @ (id, pol) in cube {
            if self.assumed.contains(lit) {
                continue;
            }
            // `id` is a ground id that may postdate the build: translate it.
            let s = self.import(ground, *id);
            self.egraph.union(s.0, literal(*pol));
        }
        self.egraph.rebuild();
        self.assumed = cube.to_vec();
        self
    }

    /// The cube this scratch assumed: what it derives holds under it only.
    pub(super) fn assumed(&self) -> &[(Id, Polarity)] {
        &self.assumed
    }

    /// Whether the scratch holds `true == false` (the cube is unsatisfiable, or a
    /// mirrored union conflicts under it).
    pub(super) fn is_inconsistent(&self) -> bool {
        self.egraph.is_inconsistent()
    }

    /// Whether `id` is in the `true` class.
    pub(super) fn is_true(&self, id: ScratchId) -> bool {
        self.same_class(id, ScratchId(TRUE))
    }

    pub(super) fn same_class(&self, a: ScratchId, b: ScratchId) -> bool {
        self.egraph.find(a.0) == self.egraph.find(b.0)
    }

    /// The literal `id`'s class folds to, if any.
    pub(super) fn known(&self, id: ScratchId) -> Option<Literal> {
        self.egraph.known(id.0)
    }

    /// A throwaway copy to assume more in (a probe); read ids into it with
    /// [`ScratchId::in_clone`].
    pub(super) fn detached_clone(&self) -> ProbeGraph {
        ProbeGraph::clone_of(&self.egraph)
    }

    /// `(terms, classes, terms in the true class)`, for tracing.
    pub(super) fn sizes(&self) -> (usize, usize, usize) {
        super::graph_sizes(&self.egraph)
    }

    pub(super) fn watermark(&self) -> usize {
        self.watermark
    }

    pub(super) fn needs_saturate(&self) -> bool {
        !self.egraph.is_settled(Level::Full)
    }

    pub(super) fn needs_reduce(&self) -> bool {
        !self.egraph.is_settled(Level::Reduced)
    }

    /// Translate a **ground** id into the scratch's id space, importing the ground
    /// term if the scratch lacks it. Adds a term, never a fact.
    pub(super) fn import(&mut self, ground: &Graph, g: Id) -> ScratchId {
        // NB: **no** ground `find` here. Ground canonicalization is not
        // meaning-preserving for the scratch: the first union that merges a term
        // into the `true` class makes ground `find` return the `true` leader for it,
        // so canonicalizing first would translate *every* such term to the scratch's
        // `true` — silently turning each mirrored union/assume into `true == true`.
        // The raw id a caller holds is a stable name: an id is never reused, and
        // `term` returns the term minted at it. Ground does not grow only
        // through mirrored ops — `prove_under_pc` saturates it in-block, and recipe
        // builds write to it directly — so ids past the watermark can be
        // unmirrored; the import below handles those.
        if let Some(&s) = self.map.get(&g) {
            return s;
        }
        if usize::from(g) < self.watermark {
            // The program may have named it since the clone.
            if ground.image_of(g).is_none() {
                self.egraph.mark_real(g);
            }
            return ScratchId(g);
        }
        // The term *minted at that id*, not some member of its class, which is
        // `true` once any union merged `g` into that class.
        let terms_before = self.egraph.len();
        let s = self.add_ground_node(ground, ground.term(g));
        self.map.insert(g, s);
        match ground.image_of(g) {
            Some(address) if usize::from(s.0) >= terms_before => {
                let address = self.import(ground, address);
                self.egraph.mark_image(s.0, address.0);
            }
            Some(_) => {}
            None => self.egraph.mark_real(s.0),
        }
        s
    }

    /// Add a ground node (its children are ground ids), translating the children.
    fn add_ground_node(&mut self, ground: &Graph, mut node: Symbolic) -> ScratchId {
        for c in node.children_mut() {
            *c = self.import(ground, *c).0;
        }
        ScratchId(self.egraph.add(node))
    }

    /// Repeat a ground `add` of `node`, which produced ground id `ground_id`.
    pub(super) fn mirror_add(&mut self, ground: &Graph, ground_id: Id, node: Symbolic) {
        // Key on the id `add` returned, raw — see the `find` note in `import`.
        if self.map.contains_key(&ground_id) {
            return;
        }
        let s = self.add_ground_node(ground, node);
        self.map.insert(ground_id, s);
    }

    /// Repeat a ground `union(a, b)`. A conflict under the cube folds to
    /// `Inconsistent`, which makes the block's goals vacuously provable.
    pub(super) fn mirror_union(&mut self, ground: &Graph, a: Id, b: Id) {
        let (ta, tb) = (self.import(ground, a), self.import(ground, b));
        self.egraph.union(ta.0, tb.0);
    }

    /// Run every rule over the scratch, recorded in the stats.
    pub(super) fn saturate(&mut self) {
        let t = std::time::Instant::now();
        let before = stats::with_stats(|s| s.sat_iterations);
        let (n0, c0) = (self.egraph.len(), self.egraph.number_of_classes());
        graph_utils::run(&mut self.egraph, Level::Full, None);
        if std::env::var_os("HELIUM_TRACE_SCRATCH").is_some() {
            let (n1, c1, t1) = self.sizes();
            eprintln!(
                "[scratch-sat] {n0}n/{c0}c -> {n1}n/{c1}c true={t1} ({} iters)",
                stats::with_stats(|s| s.sat_iterations) - before,
            );
        }
        stats::bump(|s| s.block_scratch_saturations += 1);
        stats::bump(|s| s.block_scratch_iterations += s.sat_iterations - before);
        stats::bump(|s| s.graph_timing.0.scratch += t.elapsed().as_secs_f64());
    }

    /// Run the terminating reductions over the scratch, recorded in the stats.
    pub(super) fn reduce(&mut self) {
        let t = std::time::Instant::now();
        let (n0, c0) = (self.egraph.len(), self.egraph.number_of_classes());
        graph_utils::run(&mut self.egraph, Level::Reduced, None);
        if std::env::var_os("HELIUM_TRACE_SCRATCH").is_some() {
            let (n1, c1, _) = self.sizes();
            eprintln!("[scratch-red] {n0}n/{c0}c -> {n1}n/{c1}c");
        }
        stats::bump(|s| s.graph_timing.0.scratch += t.elapsed().as_secs_f64());
    }
}

/// What a literal of the cube is merged with.
fn literal(pol: Polarity) -> Id {
    match pol {
        Polarity::Positive => TRUE,
        Polarity::Negative => FALSE,
    }
}
