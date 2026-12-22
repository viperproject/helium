//! egglog's database, shared between copies of an e-graph until one of them changes it.

use std::sync::Arc;

use egglog_bridge::{EGraph as Db, FunctionId};
use egglog_core_relations::{TableId, Value, WrappedTable};

/// A database that is cheap to clone: the first change to a clone copies it.
///
/// egglog also lets a `&Db` stage rows and unions. All clones would get those, so a
/// shared database can only be read here, and everything else goes through
/// [`Self::own`].
#[derive(Clone)]
pub(super) struct SharedDb(Arc<Db>);

impl SharedDb {
    pub(super) fn new(db: Db) -> Self {
        Self(Arc::new(db))
    }

    /// The database to change, copied first if a clone shares it.
    pub(super) fn own(&mut self) -> &mut Db {
        Arc::make_mut(&mut self.0)
    }

    pub(super) fn lookup_id(&self, func: FunctionId, key: &[Value]) -> Option<Value> {
        self.0.lookup_id(func, key)
    }

    /// `f` must not stage anything through the table.
    pub(super) fn read_table<R>(&self, table: TableId, f: impl FnOnce(&WrappedTable) -> R) -> R {
        self.0
            .with_execution_state(None, |state| f(state.get_table(table)))
    }
}
