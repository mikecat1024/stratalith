use crate::Markdown;
use stratalith_core::Command;
use stratalith_document::{
    Affinity, Document, Edit, NodeId, NodeKind, TextBlockPosition, Transaction, kind,
};

/// A preview is local to a view. Recompute it against the current document before committing.
pub struct ParagraphExit {
    pub after: NodeId,
    pub command: Command,
}

pub enum ParagraphIntent {
    /// The host has reached the last visual line. Zero is the innermost stop.
    Down(usize),
    /// Insert immediately, even if there is another block below.
    Insert,
}

impl Markdown<'_> {
    /// Walk outward through legal paragraph positions without editing the document.
    /// A paragraph already occupies its own level, so start outside its container.
    ///
    /// ```
    /// use stratalith_document::builder::{document, paragraph};
    /// use stratalith_markdown_core::{Markdown, ParagraphIntent};
    /// let md = Markdown::builder().build()?;
    /// let doc = document([paragraph([])])?;
    ///
    /// let stop = md.paragraph_exit(&doc, doc.blocks()[0], ParagraphIntent::Down(0), "");
    ///
    /// assert!(stop.is_none());
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn paragraph_exit(
        &self,
        doc: &Document,
        block: NodeId,
        intent: ParagraphIntent,
        text: &str,
    ) -> Option<ParagraphExit> {
        let mut node = doc.node(block)?;
        if !node.kind().is_text_block() {
            return None;
        }
        let mut remaining = match intent {
            ParagraphIntent::Down(level) => level,
            ParagraphIntent::Insert => 0,
        };
        let id = doc.unissued_node_ids().next()?;
        loop {
            let parent = node.parent().and_then(|id| doc.node(id));
            let siblings = parent.map_or(doc.blocks(), |p| p.children());
            let index = siblings.iter().position(|id| *id == node.id())? + 1;
            let insert = || Edit::InsertNode {
                id,
                parent: node.parent(),
                index,
                kind: kind::Paragraph.into(),
            };
            let mut ancestors =
                std::iter::successors(parent, |n| n.parent().and_then(|id| doc.node(id)));
            let allowed = NodeKind::from(kind::Paragraph)
                .can_be_placed_under(ancestors.clone().map(|n| n.kind()));
            // A fixed-shape extension may constrain the subtree beyond its immediate children.
            let constrained = ancestors.any(|n| matches!(n.kind(), NodeKind::ExtensionBlock(_)));
            let candidate = !node.is_kind(kind::Paragraph)
                || (parent.is_none() && matches!(intent, ParagraphIntent::Insert));
            if allowed
                && candidate
                && (!constrained
                    || Transaction::new([insert()])
                        .stage(doc)
                        .is_ok_and(|(preview, _)| self.accepts_structure(doc, &preview)))
            {
                if matches!(intent, ParagraphIntent::Down(_)) && index < siblings.len() {
                    return None;
                }
                if remaining == 0 {
                    return Some(ParagraphExit {
                        after: node.id(),
                        command: insert_paragraph(id, insert(), text),
                    });
                }
                remaining -= 1;
            }
            node = parent?;
        }
    }
}

fn insert_paragraph(block: NodeId, insert: Edit, text: &str) -> Command {
    let mut caret = TextBlockPosition {
        block,
        offset: 0,
        affinity: Affinity::Downstream,
    };
    let mut edits = vec![insert];
    if !text.is_empty() {
        edits.push(Edit::InsertText {
            at: caret,
            text: text.into(),
        });
        caret.offset = text.chars().count();
        caret.affinity = Affinity::Upstream;
    }
    Command::ApplyTransaction {
        transaction: Transaction::new(edits),
        caret,
    }
}

/// Move to a new paragraph after a container, optionally removing its empty
/// final child or replacing the entire container in the same undo step.
///
/// ```
/// use stratalith_document::builder::{document, paragraph};
/// use stratalith_markdown_core::exit_block;
/// let doc = document([paragraph([])])?;
/// let node = doc.node(doc.blocks()[0]).unwrap();
///
/// let command = exit_block(&doc, node, None);
///
/// assert!(command.is_some());
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub fn exit_block(
    doc: &Document,
    node: &stratalith_document::Node,
    remove: Option<NodeId>,
) -> Option<Command> {
    let parent = node.parent();
    let siblings = parent
        .and_then(|id| doc.node(id))
        .map_or(doc.blocks(), |parent| parent.children());
    let index = siblings.iter().position(|id| *id == node.id())?;
    let block = doc.unissued_node_ids().next()?;
    Some(Command::ApplyTransaction {
        transaction: Transaction::new(remove.into_iter().map(Edit::RemoveNode).chain([
            Edit::InsertNode {
                id: block,
                parent,
                index: index + usize::from(remove != Some(node.id())),
                kind: kind::Paragraph.into(),
            },
        ])),
        caret: TextBlockPosition {
            block,
            offset: 0,
            affinity: Affinity::Downstream,
        },
    })
}
