use super::{Document, NodeId, cursor};
use crate::{BlockSpan, TextBlockPosition};
#[cfg(verus_keep_ghost)]
use crate::{ancestor::is_block, wrap::sound, wrapping::in_bounds};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug)]
#[cfg_attr(test, derive(PartialEq))]
pub enum PositionError {
    ForeignEndpoint,
    NodeNotFound(NodeId),
    NotTextBlock(NodeId),
    NoCursorPosition(NodeId),
    OffsetOutOfBounds { offset: usize, len: usize },
}

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn checkable(doc: Document, span: BlockSpan) -> bool {
    sound(doc) && measurable(doc, span.anchor) && measurable(doc, span.focus)
}

spec fn endpoint_result(doc: Document, p: TextBlockPosition) -> Result<(), PositionError> {
    let m = doc.arena.nodes@;
    if !m.contains_key(p.block.0) {
        Err(PositionError::NodeNotFound(p.block))
    } else if !is_block(m[p.block.0].kind) {
        Err(PositionError::NotTextBlock(p.block))
    } else {
        let len = cursor::subtree_width(m, p.block);
        if p.offset > len {
            Err(PositionError::OffsetOutOfBounds { offset: p.offset, len: len as usize })
        } else {
            Ok(())
        }
    }
}

pub closed spec fn validation_result(doc: Document, span: BlockSpan) -> Result<(), PositionError> {
    match endpoint_result(doc, span.anchor) {
        Ok(()) => endpoint_result(doc, span.focus),
        Err(error) => Err(error),
    }
}

pub closed spec fn valid_span(doc: Document, span: BlockSpan) -> bool {
    in_bounds(doc, span.anchor) && in_bounds(doc, span.focus)
}

pub(super) proof fn span_bounds(doc: Document, span: BlockSpan)
    ensures
        checkable(doc, span) == (sound(doc) && measurable(doc, span.anchor) && measurable(doc, span.focus)),
        valid_span(doc, span) == (in_bounds(doc, span.anchor) && in_bounds(doc, span.focus)),
{}

pub(super) open spec fn measurable(doc: Document, p: TextBlockPosition) -> bool {
    let m = doc.arena.nodes@;
    m.contains_key(p.block.0) && is_block(m[p.block.0].kind)
        ==> cursor::subtree_width(m, p.block) <= usize::MAX
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires sound(*doc), measurable(*doc, p),
    ensures r.is_ok() == in_bounds(*doc, p), r == endpoint_result(*doc, p),
))]
fn check_endpoint(doc: &Document, p: TextBlockPosition) -> Result<(), PositionError> {
    let Some(node) = doc.arena.get(p.block) else {
        return Err(PositionError::NodeNotFound(p.block));
    };
    if !node.kind.is_text_block() {
        return Err(PositionError::NotTextBlock(p.block));
    }
    let (len, _) = cursor::scan_until(&doc.arena, p.block, None, Some(p.offset));
    if p.offset > len {
        return Err(PositionError::OffsetOutOfBounds { offset: p.offset, len });
    }
    Ok(())
}

impl BlockSpan {
    /// Checks that both endpoints resolve to text positions in this document.
    ///
    /// ```
    /// use stratalith_document::{builder::*, Affinity, BlockSpan, TextBlockPosition};
    /// let doc = document([paragraph([text("a")])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 2, affinity: Affinity::Upstream };
    ///
    /// let result = BlockSpan::caret(at).validate(&doc);
    ///
    /// assert!(result.is_err());
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires checkable(*document, self),
        ensures r.is_ok() == valid_span(*document, self), r == validation_result(*document, self),
    ))]
    pub fn validate(self, document: &Document) -> Result<(), PositionError> {
        check_endpoint(document, self.anchor)?;
        if self.anchor.block != self.focus.block || self.focus.offset > self.anchor.offset {
            check_endpoint(document, self.focus)?;
        }
        Ok(())
    }
}
