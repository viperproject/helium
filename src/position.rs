//! Where something stands in the text of a program.

use std::fmt::{self, Display, Formatter};
use std::hash::{Hash, Hasher};
use std::ops::Range;
use std::sync::Arc;

/// Where the text of a node stands: the offsets in bytes of its start and its end. For code
/// from the body of a macro they are those of an expansion, see [`Expansions`].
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

/// The uses of macros in a program whose bodies took their place.
///
/// As in rustc, code from a body keeps its place there and knows the use, which can stand in
/// the body of a macro itself. As in clang, each expansion has a range of offsets of its own
/// behind the end of the text, so that a position does not get larger: its offset says which
/// expansion it is from.
#[derive(Debug)]
pub struct Expansions {
    /// Ordered by `start`.
    expansions: Vec<Expansion>,
    /// Behind the text and all ranges.
    end: u32,
}

#[derive(Debug)]
struct Expansion {
    name: String,
    used_at: Position,
    /// Where the definition of the macro starts in the text.
    definition: u32,
    /// The offset in the range of this expansion that stands for `definition`.
    start: u32,
}

/// The way from a position in the body of a macro to the one in an expansion.
#[derive(Debug, Clone, Copy)]
pub struct Shift(u32);

impl Shift {
    pub fn apply(self, position: &mut Position) {
        position.start += self.0;
        position.end += self.0;
    }
}

impl Expansions {
    /// Those of a program with the text `source`, none yet.
    pub fn of(source: &str) -> Self {
        Self {
            expansions: Vec::new(),
            end: Position::of(0..source.len() + 1).end,
        }
    }

    /// Adds a use of the macro `name` at `used_at`. The macro is defined at `definition`.
    pub fn add(&mut self, name: String, used_at: Position, definition: Position) -> Shift {
        let start = self.end;
        // An empty text at the end of the definition has an offset, too.
        let length = definition.end - definition.start + 1;
        self.end = start
            .checked_add(length)
            .expect("the macros of a program expand to less than 4 GB");
        self.expansions.push(Expansion {
            name,
            used_at,
            definition: definition.start,
            start,
        });
        Shift(start - definition.start)
    }

    /// Where `position` stands in the text, and the uses of macros that put it into the
    /// program, the innermost first, each with the name of the macro.
    pub fn resolve(&self, position: Position) -> (Position, Vec<(Position, &str)>) {
        let (position, mut inside) = self.one_level(position);
        let mut uses = Vec::new();
        while let Some(expansion) = inside {
            let (used_at, outer) = self.one_level(expansion.used_at);
            uses.push((used_at, &expansion.name[..]));
            inside = outer;
        }
        (position, uses)
    }

    fn one_level(&self, position: Position) -> (Position, Option<&Expansion>) {
        let behind = |expansion: &Expansion| expansion.start <= position.start;
        let Some(index) = self.expansions.partition_point(behind).checked_sub(1) else {
            return (position, None);
        };
        let expansion = &self.expansions[index];
        let in_text = |offset| offset - expansion.start + expansion.definition;
        let position = Position {
            start: in_text(position.start),
            end: in_text(position.end),
        };
        (position, Some(expansion))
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

/// The pieces of the text that say one thing together: one, or for example each `ensures` of
/// a method. As with [`Position`], all are equal.
#[derive(Debug, Clone)]
pub enum Positions {
    One(Position),
    Several(Arc<[Position]>),
}

impl Positions {
    /// At least one.
    pub fn pieces(&self) -> &[Position] {
        match self {
            Self::One(position) => std::slice::from_ref(position),
            Self::Several(positions) => positions,
        }
    }

    pub fn first(&self) -> Position {
        self.pieces()[0]
    }
}

impl FromIterator<Position> for Positions {
    fn from_iter<I: IntoIterator<Item = Position>>(positions: I) -> Self {
        Self::Several(positions.into_iter().collect())
    }
}

impl From<Position> for Positions {
    fn from(position: Position) -> Self {
        Self::One(position)
    }
}

impl PartialEq for Positions {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for Positions {}

impl Hash for Positions {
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

    /// The lines from the one with the offset `first` to the one with `last`: their text, the
    /// offset at which it starts, and the number of the first line.
    pub fn between(&self, first: usize, last: usize) -> (&'a str, usize, usize) {
        let first = self.line_of(first);
        let start = self.starts[first - 1];
        let end = self.starts.get(self.line_of(last)).copied();
        (
            &self.text[start..end.unwrap_or(self.text.len())],
            start,
            first,
        )
    }

    fn line_of(&self, offset: usize) -> usize {
        self.starts.partition_point(|&start| start <= offset)
    }

    pub fn find(&self, offset: usize) -> LineColumn {
        let line = self.line_of(offset);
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

#[test]
fn expansions_of_expansions() {
    let text = "define a b  define b 1  use a";
    let find = |part: &str| {
        let start = text.find(part).unwrap();
        Position::of(start..start + part.len())
    };
    let mut expansions = Expansions::of(text);
    let use_of_a = Position::of(28..29);
    let into_a = expansions.add("a".into(), use_of_a, find("define a b"));
    let mut use_of_b = Position::of(9..10);
    into_a.apply(&mut use_of_b);
    let into_b = expansions.add("b".into(), use_of_b, find("define b 1"));
    let mut one = find("1");
    into_b.apply(&mut one);

    let (one, uses) = expansions.resolve(one);
    assert_eq!((one.start, one.end), (21, 22));
    let uses: Vec<_> = uses.iter().map(|(at, name)| (at.start, *name)).collect();
    assert_eq!(uses, [(9, "b"), (28, "a")]);
    assert!(expansions.resolve(use_of_a).1.is_empty());
}
