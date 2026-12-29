//! Start an editing session with [`EditorEngine::new`], then dispatch [`Command`]s.
//! Enable `collaboration` to exchange committed operations with peers.

pub mod collaboration;
mod engine;
#[cfg(feature = "unicode")]
mod navigation;

#[cfg(feature = "unicode")]
pub use navigation::unicode_boundary;

pub use engine::{
    BlockSelection, Command, EditorEngine, EditorError, EditorView, Selection, SelectionAction,
    TextMotion, TextSelection, is_web_url,
};
pub use stratalith_document::{
    Affinity, BlockKind, BlockSpan, Document, HeadingLevel, InlineKind, ListKind, NodeId, NodeKind,
    TextBlockPosition, builder, kind,
};
use stratalith_document::{Edit, EditError, PositionError, Transaction};
