use super::{Document, NodeId, PositionError, walk};
use crate::{BlockSpan, TextBlockPosition};
#[cfg(verus_keep_ghost)]
use crate::{preorder::{self, preorder}, span_order, validation, wrap::sound};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn endpoints(span: BlockSpan) -> (TextBlockPosition, TextBlockPosition) {
    (span.anchor, span.focus)
}

pub(crate) proof fn positions(span: BlockSpan)
    ensures endpoints(span) == (span.anchor, span.focus),
{}
}

impl BlockSpan {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == endpoints(*self).0))]
    pub fn anchor(&self) -> TextBlockPosition {
        self.anchor
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == endpoints(*self).1))]
    pub fn focus(&self) -> TextBlockPosition {
        self.focus
    }

    /// Find the first and last positions to copy or replace, regardless of
    /// which way the user dragged. Both endpoints must resolve in this document.
    ///
    /// # Examples
    ///
    /// In a backward selection, the focus is the start of the range.
    ///
    /// ```
    /// use stratalith_document::builder::{document, paragraph, text};
    /// use stratalith_document::{Affinity, TextBlockPosition, BlockSpan};
    ///
    /// let doc = document([paragraph([text("one")]), paragraph([text("two")])]).unwrap();
    /// let (first, second) = (doc.blocks()[0], doc.blocks()[1]);
    /// let anchor = TextBlockPosition { block: second, offset: 2, affinity: Affinity::Downstream };
    /// let focus = TextBlockPosition { block: first, offset: 1, ..anchor };
    /// let selection = BlockSpan::new(anchor, focus);
    ///
    /// let [start, end] = selection.ordered_endpoints(&doc).unwrap();
    ///
    /// assert_eq!((start.block, start.offset), (first, 1));
    /// assert_eq!((end.block, end.offset), (second, 2));
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires validation::checkable(*document, self),
        ensures
            r.is_ok() == validation::valid_span(*document, self),
            r.is_ok() ==> span_order::ordered(*document, self, r.unwrap()),
            r matches Err(e) ==> validation::validation_result(*document, self) == Err(e),
    ))]
    pub fn ordered_endpoints(
        self,
        document: &Document,
    ) -> Result<[TextBlockPosition; 2], PositionError> {
        self.validate(document)?;
        #[cfg(verus_keep_ghost)]
        proof! { validation::span_bounds(*document, self); }
        Ok(self.order_valid_endpoints(document))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires sound(*document), validation::valid_span(*document, self),
        ensures span_order::ordered(*document, self, r),
    ))]
    pub(crate) fn order_valid_endpoints(self, document: &Document) -> [TextBlockPosition; 2] {
        #[cfg(verus_keep_ghost)]
        proof! { validation::span_bounds(*document, self); }
        let (anchor, focus) = (self.anchor(), self.focus());
        let anchor_first = if anchor.block == focus.block {
            anchor.offset <= focus.offset
        } else {
            before(document, anchor.block, focus.block)
        };
        let ordered = if anchor_first { [anchor, focus] } else { [focus, anchor] };
        #[cfg(verus_keep_ghost)]
        proof! { span_order::arrange(*document, self, anchor_first, ordered); }
        ordered
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires sound(*doc), a != b,
        doc.arena.nodes@.contains_key(a.0), doc.arena.nodes@.contains_key(b.0),
    ensures span_order::before(*doc, a, b, r),
))]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn before(doc: &Document, a: NodeId, b: NodeId) -> bool {
    let mut stack = Vec::new();
    walk::descend(&mut stack, doc.blocks.as_slice());
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        preorder::complete(*doc);
        let ghost (ids, stacks) = choose|ids: Seq<NodeId>, stacks: Seq<Seq<NodeId>>|
            #[trigger] preorder(*doc, ids, stacks);
        let ghost mut i = 0int;
        assert(stack@ =~= doc.blocks@.reverse());
        assert(ids.contains(a));
        assert(ids.contains(b));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            doc.arena.indexed(), preorder(*doc, ids, stacks), stack@ == stacks[i], a != b,
            ids.contains(a), ids.contains(b),
            0 <= i <= ids.index_of(a) < ids.len(),
            0 <= i <= ids.index_of(b) < ids.len(),
        decreases ids.len() - i,
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(stacks[i].last() == ids[i]);
            assert(ids.contains(ids[i]));
            assert(doc.arena.nodes@.contains_key(ids[i].0));
        }
        let node = walk::pop_live(&doc.arena, &mut stack).expect("validated block is reachable");
        if node.id == a || node.id == b {
            #[cfg(verus_keep_ghost)]
            proof! { span_order::found(*doc, ids, stacks, i, a, b); }
            return node.id == a;
        }
        walk::descend(&mut stack, node.children.as_slice());
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(ids[ids.index_of(a)] == a);
            assert(ids[ids.index_of(b)] == b);
            assert(i < ids.index_of(a) && i < ids.index_of(b));
            assert(stack@ == stacks[i+1]);
            i = i + 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::BlockSpan;
    use crate::builder::{document, emphasis, paragraph, strong, text};
    use crate::kind;
    use crate::{Affinity, Document, NodeId, PositionError, TextBlockPosition};

    fn nested() -> (Document, NodeId, NodeId, NodeId) {
        let (mut left, mut right) = (None, None);
        let doc = document([paragraph([
            text("€😀").capture(&mut left),
            strong([emphasis([text("e\u{301}s").capture(&mut right)])]),
        ])])
        .unwrap();
        let block = doc.blocks()[0];
        (doc, block, left.unwrap(), right.unwrap())
    }

    #[test]
    fn validation_matches_resolving_both_endpoints_in_order() {
        let mut leaf = None;
        let mut doc = document([
            paragraph([strong([emphasis([text("猫😀").capture(&mut leaf)])])]),
            paragraph([]),
            paragraph([text("removed")]),
        ])
        .unwrap();
        let (block, empty, removed) = (doc.blocks()[0], doc.blocks()[1], doc.blocks()[2]);
        doc.remove_node(removed).unwrap();
        let mut positions = Vec::new();
        for block in [block, empty, leaf.unwrap(), removed] {
            for offset in [0, 1, 2, 3, usize::MAX] {
                for affinity in [Affinity::Upstream, Affinity::Downstream] {
                    positions.push(TextBlockPosition { block, offset, affinity });
                }
            }
        }
        for &anchor in &positions {
            for &focus in &positions {
                let expected = anchor.to_node_position(&doc)
                    .and_then(|_| focus.to_node_position(&doc))
                    .map(|_| ());
                let span = BlockSpan::new(anchor, focus);
                assert_eq!(span.validate(&doc), expected, "{span:?}");
            }
        }
    }

    #[test]
    fn reversed_selection_crosses_nested_inlines() {
        let (doc, block, left, right) = nested();
        let anchor = TextBlockPosition {
            block,
            offset: 4,
            affinity: Affinity::Downstream,
        };
        let focus = TextBlockPosition {
            offset: 1,
            ..anchor
        };

        let [start, end] = BlockSpan::new(anchor, focus)
            .ordered_endpoints(&doc)
            .unwrap();

        let start_node = start.to_node_position(&doc).unwrap();
        let end_node = end.to_node_position(&doc).unwrap();

        assert_eq!((start, end), (focus, anchor));
        assert_eq!((start_node.node(), start_node.node_offset()), (left, 1));
        assert_eq!((end_node.node(), end_node.node_offset()), (right, 2));
    }

    #[test]
    fn range_uses_document_order_instead_of_id_allocation_order() {
        let (mut doc, later, _, _) = nested();
        let quote = doc.insert_top_level_block(0, kind::BlockQuote).unwrap();
        let earlier = doc.insert_child(quote, 0, kind::Paragraph.into()).unwrap();
        let anchor = TextBlockPosition {
            block: later,
            offset: 0,
            affinity: Affinity::Downstream,
        };
        let focus = TextBlockPosition {
            block: earlier,
            affinity: Affinity::Upstream,
            ..anchor
        };

        for span in [BlockSpan::new(anchor, focus), BlockSpan::new(focus, anchor)] {
            assert_eq!(span.ordered_endpoints(&doc).unwrap(), [focus, anchor]);
        }
    }

    #[test]
    fn equal_block_offsets_keep_anchor_before_focus() {
        let (doc, block, _, _) = nested();
        let anchor = TextBlockPosition {
            block,
            offset: 2,
            affinity: Affinity::Upstream,
        };
        let focus = TextBlockPosition {
            affinity: Affinity::Downstream,
            ..anchor
        };

        let [start, end] = BlockSpan::new(anchor, focus)
            .ordered_endpoints(&doc)
            .unwrap();

        assert_eq!((start, end), (anchor, focus));
    }

    #[test]
    fn range_rejects_an_out_of_bounds_offset_at_either_endpoint() {
        let (doc, block, _, _) = nested();
        let valid = TextBlockPosition {
            block,
            offset: 0,
            affinity: Affinity::Downstream,
        };
        let invalid = TextBlockPosition { offset: 6, ..valid };

        for (anchor, focus) in [(invalid, valid), (valid, invalid)] {
            let result = BlockSpan::new(anchor, focus).ordered_endpoints(&doc);

            assert_eq!(
                result.err(),
                Some(PositionError::OffsetOutOfBounds { offset: 6, len: 5 })
            );
        }
    }
}
