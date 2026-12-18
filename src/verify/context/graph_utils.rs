//! Running the rules over a graph, with the books kept.

use crate::verify::egraph::{EGraph, Id, Level};
use crate::verify::stats;

/// Run the rules of `graph` up to `level`, recorded in the stats. `goal` as in
/// [`EGraph::saturate`]: only for a graph that is thrown away afterwards.
pub(super) fn run(graph: &mut EGraph, level: Level, goal: Option<Id>) {
    let log = graph.saturate(level, goal);
    stats::bump(|s| s.record_run(&log));
}

/// [`run`] to saturation within `size` on a probe, or until `goal` is known to be
/// true.
pub(super) fn run_probe(probe: &mut EGraph, size: usize, goal: Option<Id>) {
    let t = std::time::Instant::now();
    let iters_before = stats::with_stats(|s| s.sat_iterations);
    run(probe, Level::Within(size), goal);
    stats::bump(|s| {
        s.graph_timing.0.probe += t.elapsed().as_secs_f64();
        s.probe_saturations += 1;
        s.probe_iterations += s.sat_iterations - iters_before;
    });
}

/// [`run`] of the terminating reductions on a probe.
pub(super) fn run_reduce(probe: &mut EGraph) {
    let t = std::time::Instant::now();
    run(probe, Level::Reduced, None);
    stats::bump(|s| {
        s.graph_timing.0.probe += t.elapsed().as_secs_f64();
        s.probe_reduces += 1;
    });
}

/// A throwaway copy of a graph whose creation and drop are timed as probe work
/// (`graph_timing.probe`), wherever it goes out of scope.
pub(super) struct ProbeGraph(Option<EGraph>);

impl ProbeGraph {
    pub(super) fn clone_of(source: &EGraph) -> Self {
        let t = std::time::Instant::now();
        let graph = source.scratch_clone();
        stats::bump(|s| s.graph_timing.0.probe += t.elapsed().as_secs_f64());
        Self(Some(graph))
    }
}

const LIVE: &str = "a probe holds its graph until it is dropped";

impl std::ops::Deref for ProbeGraph {
    type Target = EGraph;
    fn deref(&self) -> &EGraph {
        self.0.as_ref().expect(LIVE)
    }
}

impl std::ops::DerefMut for ProbeGraph {
    fn deref_mut(&mut self) -> &mut EGraph {
        self.0.as_mut().expect(LIVE)
    }
}

impl Drop for ProbeGraph {
    fn drop(&mut self) {
        let t = std::time::Instant::now();
        drop(self.0.take());
        stats::bump(|s| s.graph_timing.0.probe += t.elapsed().as_secs_f64());
    }
}
