//! The generation of a term: what its derivation from the input went through.
//!
//! A term of the input has generation [`INPUT`]. A quantifier instance is one
//! step past the deepest term its trigger matched, and so is every term it
//! builds. A generation records two things about the instances on the way:
//!
//! - its **depth**, the longest chain of them;
//! - for each [`TriggerSet`] that has a limit, how many of them were made by a
//!   match of that set.
//!
//! Both only bound what is instantiated (see
//! [`MAX_GENERATION`](crate::verify::rewrite::MAX_GENERATION) and
//! [`RecipeTable::limits`](crate::verify::quant::RecipeTable::limits)), so they
//! are taken pessimistically where a match goes through several terms: the
//! greatest of each, [`Generations::max`].
//!
//! Where one term has several derivations there is no least generation in
//! general: one may be shallower in depth or for this trigger set, the other
//! for that. Two cases are treated differently:
//!
//! - Two terms that become congruent, or two classes that merge, get the
//!   least of each ([`Generations::min`]). That can be shallower than either
//!   derivation, which is sound, and happens once for a pair of terms.
//! - A term that is built again gets the generation it is built at now only
//!   if that is no deeper in any respect; otherwise it keeps the one it has
//!   ([`Symbols::generation_shallower`](super::symbols::Symbols::generation_shallower),
//!   `Host::built_again`). Building again is what every instance does, and
//!   under the least of each both trigger sets would match again each time.
//!
//! Generations are interned: the database and the host keep the `u32` id.

use crate::dhash::HashMap;
use crate::verify::lang::RecipeId;
use indexmap::IndexSet;
use rustc_hash::FxBuildHasher;

/// The generation of a term of the input.
pub(crate) const INPUT: u32 = 0;

/// One trigger set of a quantifier (a trigger group of its recipe): what a
/// match is made by, and what the instance it makes is counted against.
///
/// The quantifier is the recipe, so quantifiers that differ only in the values
/// they capture (one postcondition at two call sites, one loop invariant
/// before and after an iteration) share a count. Counted each on its own, the
/// invariants of one loop fed each other from state to state: a file that
/// takes 0.3 GB took 2.8 GB.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct TriggerSet {
    /// The recipe the trigger set is counted as
    /// ([`RecipeTable::quantifier`](crate::verify::quant::RecipeTable::quantifier)): the
    /// same for the recipes that differ only in their limits.
    pub(crate) recipe: RecipeId,
    /// Its index among the recipe's trigger groups.
    pub(crate) group: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct Generation {
    depth: u32,
    /// The instances by the trigger set that made them, sorted by set; a set
    /// with none is absent.
    through: Box<[(TriggerSet, u32)]>,
}

/// The generations in use, by id.
pub(crate) struct Generations {
    known: IndexSet<Generation, FxBuildHasher>,
    /// [`Self::min`] (`false`) and [`Self::max`] (`true`) already done, by the
    /// operand ids in order.
    combined: HashMap<(bool, u32, u32), u32>,
}

impl Default for Generations {
    fn default() -> Self {
        let mut known = IndexSet::default();
        let input = Generation {
            depth: 0,
            through: Box::new([]),
        };
        assert_eq!(known.insert_full(input).0, INPUT as usize);
        Self {
            known,
            combined: HashMap::default(),
        }
    }
}

impl Generations {
    fn get(&self, id: u32) -> &Generation {
        &self.known[id as usize]
    }

    fn intern(&mut self, generation: Generation) -> u32 {
        self.known.insert_full(generation).0 as u32
    }

    /// How many instances deep `id` is.
    pub(crate) fn depth(&self, id: u32) -> u32 {
        self.get(id).depth
    }

    /// How many instances made by `set` are on the way to `id`.
    pub(crate) fn count(&self, id: u32, set: TriggerSet) -> u32 {
        let through = &self.get(id).through;
        through
            .binary_search_by_key(&set, |&(s, _)| s)
            .map_or(0, |at| through[at].1)
    }

    /// The generation of an instance made from a match as deep as `id`, by
    /// `counted` if that set has a limit to count it against.
    pub(crate) fn instance(&mut self, id: u32, counted: Option<TriggerSet>) -> u32 {
        let Generation { depth, through } = self.get(id);
        let mut through = through.to_vec();
        if let Some(set) = counted {
            match through.binary_search_by_key(&set, |&(s, _)| s) {
                Ok(at) => through[at].1 += 1,
                Err(at) => through.insert(at, (set, 1)),
            }
        }
        let generation = Generation {
            depth: depth + 1,
            through: through.into(),
        };
        self.intern(generation)
    }

    /// The generation as deep as `id` that went through no trigger set.
    pub(crate) fn uncounted(&mut self, id: u32) -> u32 {
        let depth = self.get(id).depth;
        self.intern(Generation {
            depth,
            through: Box::new([]),
        })
    }

    /// The least of two generations, in depth and for each trigger set: that of
    /// a term with both derivations.
    pub(crate) fn min(&mut self, a: u32, b: u32) -> u32 {
        self.combine(false, a, b)
    }

    /// The greatest of two generations, in depth and for each trigger set: that
    /// of something that needs both terms.
    pub(crate) fn max(&mut self, a: u32, b: u32) -> u32 {
        self.combine(true, a, b)
    }

    fn combine(&mut self, greatest: bool, a: u32, b: u32) -> u32 {
        let key = (greatest, a.min(b), a.max(b));
        if let Some(&done) = self.combined.get(&key) {
            return done;
        }
        let pick = |x: u32, y: u32| if greatest { x.max(y) } else { x.min(y) };
        let (x, y) = (self.get(a), self.get(b));
        let mut through = Vec::with_capacity(x.through.len().max(y.through.len()));
        let (mut xs, mut ys) = (x.through.iter().peekable(), y.through.iter().peekable());
        loop {
            // A set one side lacks counts 0 there.
            let (set, n) = match (xs.peek(), ys.peek()) {
                (None, None) => break,
                (Some(&&(s, n)), Some(&&(t, m))) if s == t => {
                    xs.next();
                    ys.next();
                    (s, pick(n, m))
                }
                (Some(&&(s, n)), Some(&&(t, _))) if s < t => {
                    xs.next();
                    (s, pick(n, 0))
                }
                (Some(&&(s, n)), None) => {
                    xs.next();
                    (s, pick(n, 0))
                }
                (_, Some(&&(t, m))) => {
                    ys.next();
                    (t, pick(0, m))
                }
            };
            if n > 0 {
                through.push((set, n));
            }
        }
        let generation = Generation {
            depth: pick(x.depth, y.depth),
            through: through.into(),
        };
        let id = self.intern(generation);
        self.combined.insert(key, id);
        id
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn set(recipe: usize, group: u32) -> TriggerSet {
        TriggerSet {
            recipe: RecipeId(recipe),
            group,
        }
    }

    #[test]
    fn an_instance_is_one_deeper_and_counts_its_trigger_set() {
        let mut g = Generations::default();
        let (p, q) = (set(0, 0), set(0, 1));
        let once = g.instance(INPUT, Some(p));
        let twice = g.instance(once, Some(p));
        let other = g.instance(twice, Some(q));
        assert_eq!(
            (g.depth(once), g.count(once, p), g.count(once, q)),
            (1, 1, 0)
        );
        assert_eq!((g.depth(twice), g.count(twice, p)), (2, 2));
        assert_eq!(
            (g.depth(other), g.count(other, p), g.count(other, q)),
            (3, 2, 1)
        );
        // Interned: the same derivation is the same generation.
        assert_eq!(g.instance(INPUT, Some(p)), once);
        // A set without a limit only makes its instances deeper.
        let uncounted = g.instance(once, None);
        assert_eq!((g.depth(uncounted), g.count(uncounted, p)), (2, 1));
    }

    #[test]
    fn min_and_max_go_by_depth_and_by_each_set() {
        let mut g = Generations::default();
        let (p, q) = (set(3, 0), set(7, 0));
        let pp = g.instance(INPUT, Some(p));
        let pp = g.instance(pp, Some(p));
        let pq = g.instance(INPUT, Some(p));
        let pq = g.instance(pq, Some(q));
        let pq = g.instance(pq, Some(q));

        let least = g.min(pp, pq);
        assert_eq!(
            (g.depth(least), g.count(least, p), g.count(least, q)),
            (2, 1, 0)
        );
        let greatest = g.max(pp, pq);
        assert_eq!(
            (
                g.depth(greatest),
                g.count(greatest, p),
                g.count(greatest, q)
            ),
            (3, 2, 2)
        );
        assert_eq!((g.min(pq, pp), g.max(pq, pp)), (least, greatest));
        assert_eq!((g.min(pp, INPUT), g.max(pp, INPUT)), (INPUT, pp));
        assert_eq!((g.min(pp, pp), g.max(pp, pp)), (pp, pp));
    }
}
