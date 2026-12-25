//! Where something stands in the text of a program.

use std::fmt::{self, Display, Formatter};
use std::hash::{Hash, Hasher};
use std::ops::Range;

/// Where the text of a node stands: the offsets in bytes of its start and its end.
///
/// All positions are equal, so that two nodes are the same wherever they stand. That is
/// needed where a trigger is looked for in the body of its quantifier, and where a
/// quantifier that is written twice is found again. To compare two positions, compare
/// what they hold.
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

/// A line and a column, both counted from 1, the column in characters.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LineColumn {
    pub line: usize,
    pub column: usize,
}

impl Display for LineColumn {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.line, self.column)
    }
}

/// Finds the line and the column of an offset in a text.
pub struct Lines<'a> {
    text: &'a str,
    /// The offsets at which the lines start.
    starts: Vec<usize>,
}

impl<'a> Lines<'a> {
    pub fn of(text: &'a str) -> Self {
        let after_newline = text.match_indices('\n').map(|(at, _)| at + 1);
        let starts = std::iter::once(0).chain(after_newline).collect();
        Self { text, starts }
    }

    pub fn find(&self, offset: usize) -> LineColumn {
        let line = self.starts.partition_point(|&start| start <= offset);
        let before = &self.text[self.starts[line - 1]..offset];
        let column = before.chars().count() + 1;
        LineColumn { line, column }
    }
}

#[test]
fn columns_count_characters() {
    let text = "a\né é b";
    let at = Lines::of(text).find(text.find('b').unwrap());
    assert_eq!(at.to_string(), "2:5");
}
