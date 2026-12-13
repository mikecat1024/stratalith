use crate::{Document, Edit, NodeId, NodeKind, TextBlockPosition, kind};
#[cfg(not(verus_keep_ghost))]
use super::replacement;
#[cfg(verus_keep_ghost)]
use crate::command_replacement as replacement;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn child(doc: Document, block: NodeId) -> Option<NodeId> {
    let m = doc.arena.nodes@;
    if m.contains_key(block.0) && m[block.0].children@.len() == 0
        && (m[block.0].kind is Paragraph || m[block.0].kind is Heading)
        && doc.next_unissued() < u64::MAX {
        Some(NodeId(doc.next_unissued()))
    } else { None }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires doc.can_lookup(),
    ensures r == child(*doc, block),
))]
fn first_child(doc: &Document, block: NodeId) -> Option<NodeId> {
    let node = doc.node(block)?;
    if !node.children().is_empty() || !matches!(node.kind(), NodeKind::Paragraph(_) | NodeKind::Heading(_)) {
        return None;
    }
    let mut fresh = doc.unissued_node_ids();
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost before = fresh; }
    let next = fresh.next();
    #[cfg(verus_keep_ghost)]
    proof! {
        if doc.next_unissued() < u64::MAX {
            assert(before.produces()[0]);
            assert(before.remaining()[0].0 == doc.next_unissued());
        }
    }
    next
}

// A childless paragraph or heading needs a new leaf and no inline splitting.
// If the allocator is exhausted, ordinary insertion reports the original error.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires doc.can_lookup(),
    ensures ({
        let fresh = child(*doc, start.block);
        if start == end && start.offset == 0 && text@.len() > 0 && fresh.is_some() {
            r@ == seq![Edit::InsertNode {
                id: fresh.unwrap(), parent: Some(start.block), index: 0, kind: NodeKind::Text(kind::Text(text)),
            }]
        } else {
            &&& r@.len() == (if start == end { 0int } else { 1int })
                + (if text@.len() == 0 { 0int } else { 1int })
            &&& start != end ==> r@[0] == Edit::Delete(crate::BlockSpan { anchor: start, focus: end })
            &&& text@.len() > 0 ==> r@.last() == (Edit::InsertText { at: start, text })
        }
    }),
))]
pub(super) fn edits(
    doc: &Document,
    start: TextBlockPosition,
    end: TextBlockPosition,
    text: String,
) -> Vec<Edit> {
    if start == end && start.offset == 0 && !text.is_empty() {
        if let Some(id) = first_child(doc, start.block) {
            return vec![Edit::InsertNode {
                id,
                parent: Some(start.block),
                index: 0,
                kind: NodeKind::Text(kind::Text(text)),
            }];
        }
    }
    replacement::edits(start, end, text)
}

// A structural insertion creates a new leaf. There is no existing text
// replica to splice. A deletion still needs a splice with an empty payload.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        (r.is_none() == (edits.len() > 0 && edits@.last() is InsertNode)),
        r matches Some(s) ==> s@ == if edits.len() == 0 { seq![] } else {
            match edits@.last() {
                Edit::InsertText { text, .. } => text@,
                _ => seq![],
            }
        },
))]
pub(super) fn splice_text(edits: &[Edit]) -> Option<&str> {
    #[cfg(verus_keep_ghost)]
    proof! { reveal_strlit(""); }
    match edits.last() {
        Some(Edit::InsertNode { .. }) => None,
        Some(Edit::InsertText { text, .. }) => Some(text.as_str()),
        _ => Some(""),
    }
}
