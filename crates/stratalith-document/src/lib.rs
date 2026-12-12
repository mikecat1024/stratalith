//! Construct, inspect, and edit the block and inline tree of a rich-text document.
//!
//! - To import parsed content, assemble paragraphs, lists, and formatted text with
//!   [`builder`]. To render it, start at [`Document::blocks`] and visit each
//!   [`Node`]'s children in order.
//! - To copy a selection, pass its [`BlockSpan`] to [`Document::extract`].
//!   The resulting fragment keeps the formatting around the selected text.
//! - To implement an editor command, group its [`Edit`]s in a [`Transaction`].
//!   For example, when the user types at the end of a paragraph, use the
//!   updated selection to place the caret after the inserted character.
//!
//! ```
//! use stratalith_document::{builder, Affinity, TextBlockPosition, Edit, BlockSpan, Transaction};
//!
//! let mut doc = builder::document([builder::paragraph([builder::text("Hello")])])?;
//! let end = TextBlockPosition { block: doc.blocks()[0], offset: 5, affinity: Affinity::Downstream };
//! let edit = Edit::InsertText { at: end, text: "!".into() };
//! let mut selection = BlockSpan::caret(end);
//!
//! Transaction::new([edit]).apply(&mut doc, Some(&mut selection))?;
//!
//! assert_eq!(selection.focus().offset, 6);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! Use [`Transaction::apply`] with `None` when no selection needs updating.
//! Use [`Transaction::stage`] to inspect the result before updating the live document.
//!
//! ```compile_fail,E0624
//! use stratalith_document::{Document, NodeId};
//! fn remove_directly(doc: &mut Document, node: NodeId) {
//!     doc.remove_node(node).unwrap();
//! }
//! ```

pub mod binary;

pub mod builder;
mod document;
pub mod kind;
mod coordinates;
mod remap;
mod position;
mod selection;
mod commit;
mod stage;
mod command;
mod transaction;

pub use document::{CursorNode, Document, DocumentError, Node, NodeId, TextBlock};
pub use kind::{
    BlockKind, CursorKind, CursorLen, HeadingLevel, InlineFormat, InlineKind, ListKind, NodeKind,
};
pub use remap::{Affinity, Change, TextBlockPosition};
pub use position::NodePosition;
pub use document::PositionError;
pub use commit::BlockSpan;
pub use transaction::{
    AfterEditPosition, BeforeEditPosition, ChangeSet, Edit, EditError, ListTarget,
    SplitPlacement, Transaction,
};
