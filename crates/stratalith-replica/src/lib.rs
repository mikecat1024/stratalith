//! Stratalith's replicated text and selective undo. Local edits and edits
//! received from peers use the same [`text::TextReplica`].

pub mod operation_log;
pub mod text;
pub mod undo;
