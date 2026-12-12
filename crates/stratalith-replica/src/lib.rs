//! Stratalith's replicated text and selective undo. Local edits and edits
//! received from peers use the same [`text::TextReplica`].

pub mod text;
pub mod undo;
