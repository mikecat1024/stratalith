//! Start an editing session with [`EditorEngine::new`], then dispatch [`Command`]s.
//! To exchange edits with peers, call [`EditorEngine::start_sharing`] and deliver
//! the operations returned by [`EditorEngine::execute`] through [`EditorEngine::apply_remote`].

pub mod collaboration;
mod engine;

pub use engine::{Command, EditorEngine, EditorError, EditorView, Selection};
pub use stratalith_document::{
    Affinity, BlockKind, BlockSpan, Document, HeadingLevel, InlineKind, ListKind, NodeId, NodeKind,
    TextBlockPosition, builder, kind,
};
use stratalith_document::{Edit, EditError, PositionError, Transaction};
