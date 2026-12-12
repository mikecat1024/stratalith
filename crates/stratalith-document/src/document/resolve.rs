use super::{Document, NodeId, cursor, node::Node, offset, walk};
use crate::{Affinity, NodeKind, PositionError, TextBlockPosition};
#[cfg(verus_keep_ghost)]
use crate::{
    ancestor::is_block, forest::forest, resolve_scan::{self as scan, scanning},
    validation::measurable, wrap::sound, wrapping::in_bounds,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn point(q: NodePosition) -> (NodeId, nat) {
    (q.node, q.node_offset as nat)
}

pub closed spec fn checkable(doc: Document, p: TextBlockPosition) -> bool {
    sound(doc) && measurable(doc, p)
}

pub closed spec fn resolved(
    doc: Document, p: TextBlockPosition, r: Result<NodePosition, PositionError>,
) -> bool {
    match crate::validation::endpoint_result(doc, p) {
        Err(error) => r == Err(error),
        Ok(()) => r.is_ok() && scan::correct(doc, p, point(r.unwrap())),
    }
}

pub(super) proof fn ready(doc: Document, p: TextBlockPosition)
    ensures checkable(doc, p) == (sound(doc) && measurable(doc, p)),
        sound(doc) && in_bounds(doc, p) ==> checkable(doc, p),
{}

pub(super) proof fn result(doc: Document, p: TextBlockPosition, r: Result<NodePosition, PositionError>)
    requires checkable(doc, p), resolved(doc, p, r),
    ensures r.is_ok() == in_bounds(doc, p),
        r.is_ok() ==> scan::correct(doc, p, point(r.unwrap())),
        r matches Err(e) ==> crate::validation::endpoint_result(doc, p) == Err(e),
{}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires doc.arena.indexed(),
    ensures ({
        let m = doc.arena.nodes@;
        if !m.contains_key(id.0) { r == Err(PositionError::NodeNotFound(id)) }
        else if !is_block(m[id.0].kind) { r == Err(PositionError::NotTextBlock(id)) }
        else { r == Ok(&m[id.0]) }
    }),
))]
pub(super) fn text_block(doc: &Document, id: NodeId) -> Result<&Node<NodeKind>, PositionError> {
    let node = doc.arena.get(id).ok_or(PositionError::NodeNotFound(id))?;
    if !node.kind.is_text_block() {
        return Err(PositionError::NotTextBlock(id));
    }
    Ok(node)
}

/// Locate a caret within a particular text run or atomic inline, for example
/// when translating a paragraph offset into a cursor in a rendered text run.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct NodePosition {
    node: NodeId,
    node_offset: usize,
}

impl NodePosition {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == point(*self).0))]
    pub fn node(&self) -> NodeId {
        self.node
    }

    /// The offset from the start of the node, in the same units as [`TextBlockPosition`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == point(*self).1))]
    pub fn node_offset(&self) -> usize {
        self.node_offset
    }
}

impl TextBlockPosition {
    /// Resolves this position to a node and node-relative offset in `document`.
    ///
    /// At an inline boundary, upstream includes the end of a leaf and
    /// downstream continues past it. At the end of the walk the last leaf
    /// supplies its end, or the block supplies offset zero if it has no leaves.
    /// A missing block, non-text block or excessive offset returns an error.
    ///
    /// # Examples
    ///
    /// A hard break contributes one unit, as does each Unicode scalar value
    /// in a text node.
    ///
    /// ```
    /// use stratalith_document::kind;
    /// use stratalith_document::builder::{document, inline, paragraph, text};
    /// use stratalith_document::{Affinity, TextBlockPosition};
    ///
    /// let mut hard_break = None;
    /// let doc = document([paragraph([
    ///     text("€😀"),
    ///     inline(kind::HardBreak, []).capture(&mut hard_break),
    /// ])]).unwrap();
    ///
    /// let end = TextBlockPosition {
    ///     block: doc.blocks()[0],
    ///     offset: 3,
    ///     affinity: Affinity::Upstream,
    /// }.to_node_position(&doc).unwrap();
    ///
    /// assert_eq!((end.node(), end.node_offset()), (hard_break.unwrap(), 1));
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires checkable(*document, self),
        ensures resolved(*document, self, r),
    ))]
    pub fn to_node_position(self, document: &Document) -> Result<NodePosition, PositionError> {
        let Self {
            block,
            offset,
            affinity,
        } = self;
        text_block(document, block)?;
        let mut stack = Vec::new();
        stack.push(block);
        let mut start = 0usize;
        let mut last = NodePosition {
            node: block,
            node_offset: 0,
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost m = document.arena.nodes@;
            let ghost d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
            let ghost mut seen = Seq::<NodeId>::empty();
            scan::start(*document, self, d);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                document.arena.nodes@ == m, checkable(*document, self),
                self.block == block, self.offset == offset, self.affinity == affinity,
                scanning(*document, self, d, seen, stack@, start as nat, point(last)),
            decreases m.dom().len() - seen.len(),
        ))]
        while !stack.is_empty() {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost pending = stack@;
                let ghost fallback = point(last);
                scan::current(*document, self, d, seen, pending, start as nat, fallback);
            }
            let visit = walk::next(&document.arena, &mut stack, &cursor::step)
                .expect("nonempty cursor stack");
            let leaf = matches!(visit, cursor::Walk::Node(_));
            let (id, len) = cursor::measure(visit);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(leaf == cursor::atomic(m[id.0].kind));
                assert(len == cursor::node_width(m[id.0].kind));
                assert(stack@ == crate::traversal::advance(m, pending, !leaf));
            }
            if leaf {
                let upstream = matches!(affinity, Affinity::Upstream);
                if let Some(node_offset) = crate::coordinates::local(offset, start, len, upstream) {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        scan::found(*document, self, d, seen, pending, start as nat, fallback, node_offset as nat);
                    }
                    return Ok(NodePosition {
                        node: id,
                        node_offset,
                    });
                }
                last = NodePosition {
                    node: id,
                    node_offset: len,
                };
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                scan::skip(*document, self, d, seen, pending, start as nat, fallback);
                seen = seen.push(id);
            }
            start += len;
        }
        #[cfg(verus_keep_ghost)]
        proof! { scan::finish(*document, self, d, seen, stack@, start as nat, point(last)); }
        if offset == start {
            Ok(last)
        } else {
            Err(PositionError::OffsetOutOfBounds { offset, len: start })
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn can_locate(doc: Document, id: NodeId) -> bool {
    &&& doc.arena.indexed()
    &&& exists|d: Map<u64, nat>| #[trigger] offset::measurable(doc.arena.nodes@, d, id)
}

pub closed spec fn located(
    doc: Document, id: NodeId, r: Result<TextBlockPosition, PositionError>,
) -> bool {
    let m = doc.arena.nodes@;
    if !m.contains_key(id.0) { r == Err(PositionError::NodeNotFound(id)) }
    else {
        forall|d: Map<u64, nat>| #[trigger] forest(m, d) ==> match offset::location(m, d, id) {
            Some(p) => r == Ok(p),
            None => r == Err(PositionError::NoCursorPosition(id)),
        }
    }
}

pub(super) proof fn locate_ready(doc: Document, id: NodeId, d: Map<u64, nat>)
    requires doc.arena.indexed(), offset::measurable(doc.arena.nodes@, d, id),
    ensures can_locate(doc, id),
{}

pub(super) proof fn location(
    doc: Document, id: NodeId, d: Map<u64, nat>, r: Result<TextBlockPosition, PositionError>,
)
    requires located(doc, id, r), forest(doc.arena.nodes@, d), doc.arena.nodes@.contains_key(id.0),
    ensures r == match offset::location(doc.arena.nodes@, d, id) {
        Some(p) => Ok(p),
        None => Err(PositionError::NoCursorPosition(id)),
    },
{}
}

impl Document {
    /// Returns the start of the node in its text block with [`crate::Affinity::Downstream`].
    /// An inline container starts before its children, even when empty. The
    /// block itself starts at zero. Images occupy one unit and their descendants
    /// have no position. Missing nodes return [`PositionError::NodeNotFound`].
    /// Image descendants and nodes outside text blocks return [`PositionError::NoCursorPosition`].
    ///
    /// ```
    /// use stratalith_document::builder::{document, paragraph, strong, text};
    /// let mut target = None;
    /// let mut bold = None;
    /// let doc = document([paragraph([
    ///     text("猫😀"), strong([text("abc").capture(&mut target)]).capture(&mut bold),
    /// ])])?;
    /// let block = doc.blocks()[0];
    ///
    /// let location = doc.offset_in_text_block(target.unwrap()).unwrap();
    /// let container = doc.offset_in_text_block(bold.unwrap()).unwrap();
    /// let start = doc.offset_in_text_block(block).unwrap();
    ///
    /// assert_eq!(location.block, block);
    /// assert_eq!(location.offset, 2);
    /// assert_eq!(location.affinity, stratalith_document::Affinity::Downstream);
    /// assert_eq!(container.block, block);
    /// assert_eq!(container.offset, location.offset);
    /// assert_eq!(start.block, block);
    /// assert_eq!(start.offset, 0);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires can_locate(*self, id),
        ensures located(*self, id, r),
    ))]
    pub fn offset_in_text_block(&self, id: NodeId) -> Result<TextBlockPosition, PositionError> {
        match offset::locate(&self.arena, id) {
            Ok(Some(p)) => Ok(p),
            Ok(None) => Err(PositionError::NoCursorPosition(id)),
            Err(missing) => Err(PositionError::NodeNotFound(missing)),
        }
    }
}
