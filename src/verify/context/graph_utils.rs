//! Running the rules over a graph, with the books kept.

use crate::verify::egraph::{EGraph, FALSE, Id, Level, TRUE};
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
pub(crate) struct ProbeGraph<'b>(Option<EGraph<'b>>);

impl<'b> ProbeGraph<'b> {
    pub(crate) fn clone_of(source: &EGraph<'b>) -> Self {
        let t = std::time::Instant::now();
        let graph = source.scratch_clone();
        stats::bump(|s| s.graph_timing.probe += t.elapsed().as_secs_f64());
        Self(Some(graph))
    }

    /// Assume that each of `case` has this truth value and derive what follows. Whether that
    /// can be.
    pub(crate) fn assume(&mut self, case: &[(Id, bool)]) -> bool {
        for &(id, value) in case {
            if self.truth(id) == Some(!value) {
                return false;
            }
            self.union(id, if value { TRUE } else { FALSE });
        }
        run_probe(self);
        !self.is_inconsistent()
    }
}

const LIVE: &str = "a probe holds its graph until it is dropped";

impl<'b> std::ops::Deref for ProbeGraph<'b> {
    type Target = EGraph<'b>;
    fn deref(&self) -> &EGraph<'b> {
        self.0.as_ref().expect(LIVE)
    }
}

impl<'b> std::ops::DerefMut for ProbeGraph<'b> {
    fn deref_mut(&mut self) -> &mut EGraph<'b> {
        self.0.as_mut().expect(LIVE)
    }
}

impl Drop for ProbeGraph<'_> {
    fn drop(&mut self) {
        let t = std::time::Instant::now();
        drop(self.0.take());
        stats::bump(|s| s.graph_timing.probe += t.elapsed().as_secs_f64());
    }
}
