use crate::{BlockSpan, Document, NodeId, TextBlockPosition};

/// A document change within a [`crate::Transaction`]. Coordinates refer to the tree
/// produced by the preceding edits in that transaction.
///
/// ```
/// use stratalith_document::{builder, Affinity, TextBlockPosition, Edit, HeadingLevel, BlockSpan, Transaction};
/// let mut doc = builder::document([builder::paragraph([builder::text("# Title")])])?;
/// let block = doc.blocks()[0];
/// let at = |offset| TextBlockPosition { block, offset, affinity: Affinity::Downstream };
/// let edits = [
///     Edit::Delete(BlockSpan::new(at(0), at(2))),
///     Edit::SetHeading { block, level: HeadingLevel::H1 },
/// ];
/// let mut selection = BlockSpan::caret(at(7));
///
/// Transaction::new(edits).apply(&mut doc, Some(&mut selection))?;
///
/// assert_eq!(selection.focus(), at(5));
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub enum Edit {
    /// Insert a childless node using the next fresh ID or move a node removed
    /// in this transaction. IDs retired by earlier transactions are unavailable.
    /// A [`crate::ProjectedDocument`] can restore a node with its original shared key.
    InsertNode {
        id: NodeId,
        parent: Option<NodeId>,
        index: usize,
        kind: crate::NodeKind,
    },
    /// Remove the subtree. Reinserting a retired ID in the same transaction
    /// preserves references to that node.
    RemoveNode(NodeId),
    /// Insert into the text or inline context selected by affinity.
    InsertText {
        at: TextBlockPosition,
        text: String,
    },
    /// Insert an inline hard break, or a literal newline in a code block.
    InsertHardBreak(TextBlockPosition),
    /// Replace the contents of one text leaf or code block, retaining its ID.
    ReplaceNodeText {
        node: NodeId,
        text: String,
    },
    IndentListItem(NodeId),
    OutdentListItem(NodeId),
    /// Delete between either ordering of endpoints. Across blocks, retain the
    /// start block and append the surviving suffix. When one endpoint is in
    /// code and the other in rich text, keep the surviving blocks separate.
    Delete(BlockSpan),
    /// Split the paragraph at the given block offset.
    /// The content before the offset stays in the original paragraph, which
    /// keeps its ID. The rest moves into a new paragraph immediately after it.
    /// For example, `abc|def` becomes two paragraphs, `abc` and `def`.
    SplitParagraph(TextBlockPosition),
    SplitBlock {
        at: TextBlockPosition,
        placement: SplitPlacement,
    },
    LiftFromQuote(NodeId),
    UnwrapListItem(NodeId),
    SetHeading {
        block: NodeId,
        level: crate::HeadingLevel,
    },
    SetParagraph(NodeId),
    ConvertToCodeBlock(NodeId),
    WrapInQuote(NodeId),
    WrapInList {
        block: NodeId,
        list: ListTarget,
    },
    InsertParagraphBefore {
        block: NodeId,
        outside_quote: bool,
    },
    InsertThematicBreakBefore(NodeId),
    ReplaceEmptyBlockWithParagraph(NodeId),
    Format {
        block: NodeId,
        range: std::ops::Range<usize>,
        style: crate::InlineFormat,
    },
    Link {
        target: BlockSpan,
        url: String,
    },
    /// Insert the fragment at the selection. A position beyond the replaced
    /// range follows the original suffix even when it moves to a separate block.
    ///
    /// ```
    /// use stratalith_document::kind;
    /// use stratalith_document::{builder::*, Affinity, TextBlockPosition, Edit, HeadingLevel, BlockSpan, Transaction};
    /// let mut doc = document([paragraph([text("abc")])])?;
    /// let at = |offset| TextBlockPosition { block: doc.blocks()[0], offset, affinity: Affinity::Downstream };
    /// let start = at(0);
    /// let suffix = at(2);
    /// let fragment = document([
    ///     text_block(kind::Heading { level: HeadingLevel::H1 }, [text("first")]),
    ///     text_block(kind::Heading { level: HeadingLevel::H2 }, [text("last")]),
    /// ])?;
    /// let edit = Edit::InsertFragment { target: BlockSpan::caret(start), fragment };
    /// let upstream = TextBlockPosition { affinity: Affinity::Upstream, ..start };
    /// let mut mapped = BlockSpan::new(upstream, suffix);
    ///
    /// Transaction::new([edit]).apply(&mut doc, Some(&mut mapped))?;
    ///
    /// assert_eq!(mapped.anchor().block, doc.blocks()[0]);
    /// assert_eq!(mapped.focus(), TextBlockPosition { block: doc.blocks()[2], ..suffix });
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    InsertFragment {
        target: BlockSpan,
        fragment: Document,
    },
    SplitCodeBlock(BlockSpan),
    /// Append the right paragraph's content to the left and remove the right
    /// paragraph. Both must have the same parent (or both be top-level), and
    /// `right` must immediately follow `left`. The left paragraph keeps its ID.
    /// For example, `abc` and `def` become `abcdef`.
    JoinParagraphs {
        left: NodeId,
        right: NodeId,
    },
}

/// Placement of the paragraph created by splitting an inline-content block.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub enum SplitPlacement {
    Sibling,
    NewListItem,
    OutsideQuote,
}

/// Insert into a new list or append an item to an existing list.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub enum ListTarget {
    New(crate::ListKind),
    Existing(NodeId),
}
