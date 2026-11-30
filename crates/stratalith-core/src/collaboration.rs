//! Replicated edits to document trees and Unicode text.
//! Resolve offsets on the originating replica, then deliver the same operation
//! to each peer. Undo and redo address the original operation by ID.

#[cfg(any(feature = "sync", test))]
mod operation_format;
pub(crate) mod tree;

pub use stratalith_history::ApplyOutcome;
pub use stratalith_replica::text::ApplyError;
pub(crate) use stratalith_replica::text::OperationId;
use stratalith_replica::text::{ElementId, ElementSpan, TextEdit};
pub use tree::DocumentOperation;
pub(crate) use tree::{DocumentEdit, NodeEdit};
