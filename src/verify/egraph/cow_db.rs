//! egglog's database, as an e-graph holds it: its own, or lent by a graph that outlives it.

use std::borrow::Cow;

use egglog_bridge::{EGraph as Db, FunctionId};
use egglog_core_relations::{Offset, TableId, TaggedRowBuffer, Value};
use egglog_numeric_id::NumericId as _;

/// A database that is lent for `'b`, until the first change makes a copy of it. A clone of
/// a lent one is lent, too.
///
/// The lender cannot change it meanwhile, since it is borrowed. Nor can the borrower:
/// egglog stages rows and unions even through a `&Db`, so this type never hands one out.
/// It has a method for each question that a lent database is asked, and everything else
/// goes through [`Self::to_mut`].
#[derive(Clone)]
pub(super) struct CowDb<'b>(Cow<'b, Db>);

impl<'b> CowDb<'b> {
    pub(super) fn new(db: Db) -> Self {
        Self(Cow::Owned(db))
    }

    pub(super) fn lend(&self) -> CowDb<'_> {
        CowDb(Cow::Borrowed(&*self.0))
    }

    /// This database, copied if it is lent.
    pub(super) fn into_owned(self) -> CowDb<'static> {
        CowDb(Cow::Owned(self.0.into_owned()))
    }

    /// The database to change, copied first if it is lent.
    pub(super) fn to_mut(&mut self) -> &mut Db {
        self.0.to_mut()
    }

    #[cfg(test)]
    pub(super) fn is_lent(&self) -> bool {
        matches!(self.0, Cow::Borrowed(_))
    }

    pub(super) fn lookup_id(&self, func: FunctionId, key: &[Value]) -> Option<Value> {
        self.0.lookup_id(func, key)
    }

    /// Call `f` on every row of `func`: the key columns, then the output.
    pub(super) fn for_each(&self, func: FunctionId, mut f: impl FnMut(&[Value])) {
        self.0.for_each(func, |row| f(row.vals));
    }

    /// How many unions there were.
    pub(super) fn union_count(&self) -> usize {
        self.0
            .with_execution_state(None, |state| state.get_table(union_find()).len())
    }

    /// The unions after the first `seen`: an id that stopped being a root, and a class it
    /// is in.
    pub(super) fn unions_since(&self, seen: usize) -> Vec<[Value; 2]> {
        self.0.with_execution_state(None, |state| {
            let table = state.get_table(union_find());
            let new = table.updates_since(Offset::from_usize(seen));
            let mut unions = Vec::new();
            let mut rows = TaggedRowBuffer::new(table.spec().arity());
            let mut at = Offset::new(0);
            loop {
                let next = table.scan_bounded(new.as_ref(), at, 256, &mut rows);
                unions.extend(rows.iter().map(|(_, row)| [row[0], row[1]]));
                rows.clear();
                match next {
                    Some(next) => at = next,
                    None => break unions,
                }
            }
        })
    }
}

/// egglog's union-find, the first table of its database. Its rows are an
/// append-only log.
fn union_find() -> TableId {
    TableId::from_usize(0)
}
