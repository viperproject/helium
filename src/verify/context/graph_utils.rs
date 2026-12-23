//! Running the rules over a graph, with the books kept.

use crate::verify::egraph::{EGraph, Level};
use crate::verify::stats;

/// Run the rules of `graph` up to `level`, recorded in the stats.
pub(super) fn run(graph: &mut EGraph, level: Level) {
    let log = graph.saturate(level);
    stats::bump(|s| s.record_run(&log));
}

/// [`run`] to saturation on a probe.
pub(super) fn run_probe(probe: &mut EGraph) {
    let t = std::time::Instant::now();
    let iters_before = stats::with_stats(|s| s.sat_iterations);
    run(probe, Level::Full);
    stats::bump(|s| {
        s.graph_timing.probe += t.elapsed().as_secs_f64();
        s.probe_saturations += 1;
        s.probe_iterations += s.sat_iterations - iters_before;
    });
}

/// A throwaway copy of a graph whose creation and drop are timed as probe work
/// (`graph_timing.probe`), wherever it goes out of scope.
pub(super) struct ProbeGraph(Option<EGraph>);

impl ProbeGraph {
    pub(super) fn clone_of(source: &EGraph) -> Self {
        let t = std::time::Instant::now();
        let graph = source.scratch_clone();
        stats::bump(|s| s.graph_timing.probe += t.elapsed().as_secs_f64());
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
        stats::bump(|s| s.graph_timing.probe += t.elapsed().as_secs_f64());
    }
}
