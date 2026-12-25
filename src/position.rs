//! Where something stands in the text of a program.

use std::hash::{Hash, Hasher};
use std::ops::Range;

/// Where the text of a node stands: the offsets in bytes of its start and its end.
///
/// All positions are equal, so that two nodes are the same wherever they stand. That is
/// needed where a trigger is looked for in the body of its quantifier. To compare two
/// positions, compare what they hold.
#[derive(Debug, Clone, Copy)]
pub struct Position {
    start: u32,
    end: u32,
}

impl Position {
    /// For trees that a test makes without a text.
    #[cfg(test)]
    pub const NOWHERE: Self = Self { start: 0, end: 0 };

    pub fn of(text: Range<usize>) -> Self {
        let offset = |at: usize| at.try_into().expect("a program has less than 4 GB");
        Self {
            start: offset(text.start),
            end: offset(text.end),
        }
    }

    pub fn start(self) -> usize {
        self.start as usize
    }

    pub fn end(self) -> usize {
        self.end as usize
    }
}

impl PartialEq for Position {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for Position {}

impl Hash for Position {
    fn hash<H: Hasher>(&self, _: &mut H) {}
}
