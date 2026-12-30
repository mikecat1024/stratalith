//! Start an editing session with [`EditorEngine::new`], then dispatch [`Command`]s.
//! The default `collaboration` feature supports local sessions with optional synchronization.

pub mod collaboration;
mod engine;

pub use engine::{
    BlockSelection, CheckpointReader, Command, EditorEngine, EditorError, EditorView, Selection,
    SelectionAction, TextMotion, TextSelection, is_web_url,
};
pub use stratalith_document::{
    Affinity, BlockKind, BlockSpan, Document, HeadingLevel, InlineKind, ListKind, NodeId, NodeKind,
    TextBlockPosition, builder, kind,
};
use stratalith_document::{Edit, EditError, PositionError, Transaction};
