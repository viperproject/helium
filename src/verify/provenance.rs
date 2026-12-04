//! Quantifier **provenance**: which quantifiers built a term, and how often.
//!
//! An e-class's provenance ([`ClassData::provenance`]) counts, per quantifier
//! ([`RecipeId`]), how many of its instances lie on the chain that built the
//! class's terms: empty for a term the program built, `{Q: 1}` for a term an
//! instance of `Q` built from program terms, `{Q: 1, R: 1}` for one an instance
//! of `R` then built from that, and so on. The forall rule refuses an instance
//! of `Q` whose trigger match reads a class that already counts `Q` at the
//! repeat limit: the instance would only continue a loop through `Q`.
//!
//! The counts follow [`ClassData::generation`]'s rules, with the pointwise
//! maximum for its `max` and the pointwise minimum for its `min`: a node is
//! created with the [join](ProvTable::join) of its children's and the building
//! instance's counts, and a union keeps the [meet](ProvTable::meet) of the two
//! classes', since either class's terms justify the merged one. The meet only
//! lowers counts, so an instance refused now may be built after a later union,
//! exactly like an instance deferred at the generation bound.
//!
//! Counts never exceed the repeat limit: an instance is built only below it, and
//! the join and meet of bounded counts are bounded. So there are finitely many
//! provenances, and they are interned: a class stores a [`ProvId`], and the
//! table caches every join, meet and increment it has computed.
//!
//! [`ClassData::provenance`]: crate::verify::analysis::ClassData::provenance
//! [`ClassData::generation`]: crate::verify::analysis::ClassData::generation

use crate::dhash::HashMap;
use crate::verify::lang::RecipeId;

/// An interned provenance: an index into a [`ProvTable`]. Only meaningful with
/// the table that interned it (the e-graph's own, cloned with it).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub struct ProvId(u32);

impl ProvId {
    /// The provenance of a term the program built: no quantifier at all.
    pub const EMPTY: ProvId = ProvId(0);

    pub fn is_empty(self) -> bool {
        self == Self::EMPTY
    }
}

/// Per-quantifier instance counts, sorted by recipe, every count positive.
type Counts = Box<[(RecipeId, u32)]>;

/// The interned provenances of one e-graph, with the operations on them.
#[derive(Debug, Clone)]
pub struct ProvTable {
    /// `maps[p]` is the provenance `ProvId(p)` stands for.
    maps: Vec<Counts>,
    ids: HashMap<Counts, ProvId>,
    /// Keyed by the ordered pair: both operations are commutative.
    joins: HashMap<(ProvId, ProvId), ProvId>,
    meets: HashMap<(ProvId, ProvId), ProvId>,
    bumps: HashMap<(ProvId, RecipeId), ProvId>,
}

impl Default for ProvTable {
    fn default() -> Self {
        let empty: Counts = Box::new([]);
        let mut ids = HashMap::default();
        ids.insert(empty.clone(), ProvId::EMPTY);
        Self {
            maps: vec![empty],
            ids,
            joins: HashMap::default(),
            meets: HashMap::default(),
            bumps: HashMap::default(),
        }
    }
}

impl ProvTable {
    /// The counts `p` stands for.
    pub fn counts(&self, p: ProvId) -> &[(RecipeId, u32)] {
        &self.maps[p.0 as usize]
    }

    /// How many instances of `q` built the terms of provenance `p`.
    pub fn count(&self, p: ProvId, q: RecipeId) -> u32 {
        let counts = self.counts(p);
        counts
            .binary_search_by_key(&q, |&(r, _)| r)
            .map_or(0, |i| counts[i].1)
    }

    /// A term built from terms of provenances `a` and `b`: the larger count of
    /// each quantifier.
    pub fn join(&mut self, a: ProvId, b: ProvId) -> ProvId {
        if a == b || b.is_empty() {
            return a;
        }
        if a.is_empty() {
            return b;
        }
        let key = (a.min(b), a.max(b));
        if let Some(&p) = self.joins.get(&key) {
            return p;
        }
        let p = self.combine(a, b, u32::max, true);
        self.joins.insert(key, p);
        p
    }

    /// The class merging classes of provenances `a` and `b`: the smaller count
    /// of each quantifier (absent counts as 0).
    pub fn meet(&mut self, a: ProvId, b: ProvId) -> ProvId {
        if a == b {
            return a;
        }
        if a.is_empty() || b.is_empty() {
            return ProvId::EMPTY;
        }
        let key = (a.min(b), a.max(b));
        if let Some(&p) = self.meets.get(&key) {
            return p;
        }
        let p = self.combine(a, b, u32::min, false);
        self.meets.insert(key, p);
        p
    }

    /// `p` with one more instance of `q`.
    pub fn bump(&mut self, p: ProvId, q: RecipeId) -> ProvId {
        if let Some(&r) = self.bumps.get(&(p, q)) {
            return r;
        }
        let mut counts = self.counts(p).to_vec();
        match counts.binary_search_by_key(&q, |&(r, _)| r) {
            Ok(i) => counts[i].1 = counts[i].1.saturating_add(1),
            Err(i) => counts.insert(i, (q, 1)),
        }
        let r = self.intern(counts);
        self.bumps.insert((p, q), r);
        r
    }

    /// Merge the sorted counts of `a` and `b`: `both` combines a quantifier
    /// both count; one only one of them counts is kept when `keep_single`.
    fn combine(
        &mut self,
        a: ProvId,
        b: ProvId,
        both: impl Fn(u32, u32) -> u32,
        keep_single: bool,
    ) -> ProvId {
        let (xs, ys) = (self.counts(a), self.counts(b));
        let mut out = Vec::with_capacity(xs.len().max(ys.len()));
        let (mut i, mut j) = (0, 0);
        while i < xs.len() || j < ys.len() {
            match (xs.get(i), ys.get(j)) {
                (Some(&(q, x)), Some(&(r, y))) if q == r => {
                    out.push((q, both(x, y)));
                    i += 1;
                    j += 1;
                }
                (Some(&(q, x)), Some(&(r, _))) if q < r => {
                    if keep_single {
                        out.push((q, x));
                    }
                    i += 1;
                }
                (Some(_), Some(&(r, y))) | (None, Some(&(r, y))) => {
                    if keep_single {
                        out.push((r, y));
                    }
                    j += 1;
                }
                (Some(&(q, x)), None) => {
                    if keep_single {
                        out.push((q, x));
                    }
                    i += 1;
                }
                (None, None) => unreachable!("loop condition"),
            }
        }
        self.intern(out)
    }

    fn intern(&mut self, counts: Vec<(RecipeId, u32)>) -> ProvId {
        debug_assert!(counts.is_sorted_by_key(|&(q, _)| q));
        debug_assert!(counts.iter().all(|&(_, c)| c > 0));
        let counts: Counts = counts.into_boxed_slice();
        if let Some(&p) = self.ids.get(&counts) {
            return p;
        }
        let p = ProvId(u32::try_from(self.maps.len()).expect("fewer than 2^32 provenances"));
        self.maps.push(counts.clone());
        self.ids.insert(counts, p);
        p
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn q(n: usize) -> RecipeId {
        RecipeId(n)
    }

    #[test]
    fn join_is_pointwise_max_and_meet_pointwise_min() {
        let mut t = ProvTable::default();
        let a = t.bump(ProvId::EMPTY, q(1));
        let a = t.bump(a, q(1)); // {1: 2}
        let b = t.bump(ProvId::EMPTY, q(1));
        let b = t.bump(b, q(2)); // {1: 1, 2: 1}
        let j = t.join(a, b);
        assert_eq!(t.counts(j), &[(q(1), 2), (q(2), 1)]);
        let m = t.meet(a, b);
        assert_eq!(t.counts(m), &[(q(1), 1)]);
        assert_eq!(t.meet(a, ProvId::EMPTY), ProvId::EMPTY);
        assert_eq!(t.join(a, ProvId::EMPTY), a);
        // Interned: the same counts are the same id, whichever way built.
        let c = t.bump(ProvId::EMPTY, q(2));
        let c = t.bump(c, q(1));
        assert_eq!(c, b);
        assert_eq!(t.join(b, a), j);
    }

    #[test]
    fn count_reads_absent_as_zero() {
        let mut t = ProvTable::default();
        let a = t.bump(ProvId::EMPTY, q(3));
        assert_eq!(t.count(a, q(3)), 1);
        assert_eq!(t.count(a, q(4)), 0);
        assert_eq!(t.count(ProvId::EMPTY, q(3)), 0);
    }
}
