//! [`OperationLog`] retains committed records in the order they were accepted.
//! [`UndoHistory`] tracks the local groups available for undo and redo.
//! Discarding a redo branch does not remove records from a history.

mod operation_log;
mod undo;

pub use operation_log::{OperationLog, RecordError, RecordOutcome, RevisionId};
pub use undo::{HistoryCommand, UndoHistory};
