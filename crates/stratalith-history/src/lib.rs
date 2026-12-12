//! [`OperationLog`] retains committed records in the order they were accepted.
//! [`UndoHistory`] tracks the local groups available for undo and redo.
//! Discarding a redo branch does not remove records from a history.

mod operation_log;
mod record_index;
mod boundary;
mod undo;

pub use operation_log::{ApplyOutcome, OperationLog, RecordError, RevisionId};
pub use boundary::HistoryCommand;
pub use undo::UndoHistory;
