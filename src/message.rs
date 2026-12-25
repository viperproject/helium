//! What a user is told about a program: errors and warnings, as rustc writes them.
//!
//! Every phase makes its messages here and none prints one. `verify` draws them with
//! `annotate-snippets`, as rustc does since version 1.94, or puts them into its JSON
//! report.
//!
//! The style is that of rustc: the text says what is wrong and stands on its own, in
//! lower case and without a full stop, and code is in backticks. A label says in a few
//! words what is special about its place. For the same problem there is one message.

use annotate_snippets as draw;

use crate::position::{Expansions, Lines, Position, Positions};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Level {
    /// The program is wrong, or a proof failed.
    Error,
    /// Helium does not implement what the program uses. For a user this is an error.
    Unsupported,
    /// The verdicts are right, but say less than a reader may think.
    Warning,
}

impl Level {
    pub fn name(self) -> &'static str {
        match self {
            Level::Error => "error",
            Level::Unsupported => "unsupported",
            Level::Warning => "warning",
        }
    }
}

#[derive(Debug, Clone)]
pub struct Message {
    pub level: Level,
    pub text: String,
    /// The declarations it is about, in the order of the source.
    pub members: Vec<String>,
    /// What it is about, and why. In a box, so that a `Result` with a message stays small.
    pub place: Box<Place>,
    /// What else has to do with it.
    pub context: Vec<Place>,
    pub notes: Vec<String>,
}

/// A place in the program, with a label that can be empty.
#[derive(Debug, Clone, Default)]
pub struct Place {
    /// `None` for what no text says, such as a setting.
    pub pos: Option<Positions>,
    pub label: String,
}

impl Place {
    /// Each piece of it. The label is on the last.
    pub fn pieces(&self) -> impl Iterator<Item = (Position, &str)> {
        let pieces = self.pos.as_ref().map_or(&[][..], Positions::pieces);
        let last = pieces.len().saturating_sub(1);
        let label = move |at| if at == last { &self.label[..] } else { "" };
        (pieces.iter().enumerate()).map(move |(at, piece)| (*piece, label(at)))
    }
}

impl Message {
    fn new(level: Level, text: String) -> Self {
        Self {
            level,
            text,
            members: Vec::new(),
            place: Box::default(),
            context: Vec::new(),
            notes: Vec::new(),
        }
    }

    pub fn error(text: impl Into<String>) -> Self {
        Self::new(Level::Error, text.into())
    }

    /// `what` is a construct of Viper that Helium does not implement.
    pub fn unsupported(what: impl std::fmt::Display) -> Self {
        Self::new(Level::Unsupported, format!("{what} is not supported"))
    }

    pub fn warning(text: impl Into<String>) -> Self {
        Self::new(Level::Warning, text.into())
    }

    pub fn label(mut self, label: impl Into<String>) -> Self {
        self.place.label = label.into();
        self
    }

    pub fn note(mut self, note: impl Into<String>) -> Self {
        self.notes.push(note.into());
        self
    }

    /// Puts this message at `position`, unless it has a place: one that was given
    /// further inside says more.
    pub fn at(mut self, pos: impl Into<Positions>) -> Self {
        self.place.pos.get_or_insert_with(|| pos.into());
        self
    }

    pub fn context(mut self, pos: impl Into<Positions>, label: impl Into<String>) -> Self {
        self.context.push(Place {
            pos: Some(pos.into()),
            label: label.into(),
        });
        self
    }

    /// This message with its places in the text, and with each use of a macro that put one of
    /// them into the program.
    pub fn resolved(mut self, expansions: &Expansions) -> Self {
        let mut uses = Vec::new();
        for place in std::iter::once(&mut *self.place).chain(&mut self.context) {
            let Some(pos) = &mut place.pos else { continue };
            let resolved = pos.pieces().iter().map(|&piece| {
                let (piece, by) = expansions.resolve(piece);
                uses.extend(by);
                piece
            });
            *pos = resolved.collect();
        }
        // Two places can come from one use.
        let at = |(used_at, _): &(Position, _)| (used_at.start(), used_at.end());
        uses.sort_by_key(at);
        uses.dedup_by_key(|used| at(used));
        for (used_at, name) in uses {
            self = self.context(used_at, format!("in this use of `{name}`"));
        }
        self
    }

    /// This message about the declaration `member`.
    pub fn about(mut self, member: impl Into<String>) -> Self {
        self.members.push(member.into());
        self
    }

    /// This message as text for a terminal, with the lines of the file `path` that it is
    /// about.
    pub fn draw(&self, path: &str, lines: &Lines) -> String {
        let level = match self.level {
            Level::Error | Level::Unsupported => draw::Level::ERROR,
            Level::Warning => draw::Level::WARNING,
        };
        let mut group = level
            .primary_title(&self.text)
            .elements(None::<draw::Element>);

        let primary = (self.place.pieces()).map(|piece| (draw::AnnotationKind::Primary, piece));
        let context = (self.context.iter().flat_map(Place::pieces))
            .map(|piece| (draw::AnnotationKind::Context, piece));
        let pieces: Vec<_> = primary.chain(context).collect();
        let starts = pieces.iter().map(|(_, (position, _))| position.start());
        let ends = pieces.iter().map(|(_, (position, _))| position.end());
        if let (Some(start), Some(end)) = (starts.min(), ends.max()) {
            // Only these lines: the text can be large, and there can be many messages.
            let (text, offset, line) = lines.between(start, end);
            let annotations = pieces.iter().map(|(kind, (position, label))| {
                let label = Some(*label).filter(|label| !label.is_empty());
                kind.span(position.start() - offset..position.end() - offset)
                    .label(label)
            });
            let snippet = draw::Snippet::source(text).line_start(line).path(path);
            group = group.element(snippet.annotations(annotations));
        }

        let notes = self.notes.iter();
        group = group.elements(notes.map(|note| draw::Level::NOTE.message(note)));
        draw::Renderer::styled().render(&[group])
    }
}

/// `name` got the wrong number of `what`, such as arguments.
pub fn wrong_number(name: &str, what: &str, expected: usize, found: usize) -> Message {
    let plural = if expected == 1 { "" } else { "s" };
    Message::error(format!(
        "`{name}` takes {expected} {what}{plural}, not {found}"
    ))
}

#[test]
fn draws_only_the_lines_it_is_about() {
    let text = "// Not about this.\nrequires a > 0\n\n\n\nassert b &&\n  c\n";
    let find = |part: &str| {
        let start = text.find(part).unwrap();
        Position::of(start..start + part.len())
    };
    let message = Message::error("wrong")
        .at(find("b &&\n  c"))
        .label("this")
        .context(find("a > 0"), "because of this")
        .note("more");
    let drawn = message.draw("x.vpr", &Lines::of(text));
    let expected = "\
error: wrong
 --> x.vpr:6:8
  |
2 |   requires a > 0
  |            ----- because of this
...
6 |   assert b &&
  |  ________^
7 | |   c
  | |___^ this
  |
  = note: more";
    assert_eq!(anstream::adapter::strip_str(&drawn).to_string(), expected);
}
