#[cfg(not(verus_keep_ghost))]
use super::super::TextReplica;
#[cfg(not(verus_keep_ghost))]
use super::{Anchor, ElementId, NodeMap, OperationId, side};
use crate::{Document, TextBlockPosition};
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use crate::{
    Affinity, ElementId, NodeMap, OperationId, TextReplica,
    anchor_side::{self as side, Address, Side}, cursor::node_width, endpoint::{Anchor, Target},
    resolve, resolve_choice::Point, resolve_scan::correct, text_reads::{self, Texts},
    wrap::sound, wrapping::in_bounds,
};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq};

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn width(texts: &Texts, node: OperationId) -> nat {
    if texts@.contains_key(node) { texts@[node].visible_ids().len() } else { 0 }
}

pub(super) open spec fn ready(doc: Document, ids: NodeMap, texts: &Texts, p: TextBlockPosition) -> bool {
    &&& sound(doc) && in_bounds(doc, p)
    &&& ids.valid() && ids.covers(doc) && text_reads::valid(texts)
    &&& forall|q: Point| #[trigger] correct(doc, p, q) && side::replicated(doc.arena.nodes@[q.0.0].kind)
        ==> node_width(doc.arena.nodes@[q.0.0].kind) == width(texts, ids.key(q.0).unwrap())
}

pub(super) open spec fn bound(
    doc: Document, ids: NodeMap, texts: &Texts, p: TextBlockPosition, q: Point, a: Anchor,
) -> bool {
    let k = doc.arena.nodes@[q.0.0].kind;
    let upstream = p.affinity == Affinity::Upstream;
    &&& ids.key(p.block) == Some(a.block) && ids.back(a.block) == Some(p.block)
    &&& match a.target {
        Target::Character { node, id, side, at_edge } => {
            let len = width(texts, node);
            &&& ids.key(q.0) == Some(node) && ids.back(node) == Some(q.0)
            &&& side::replicated(k) && texts@.contains_key(node) && node_width(k) == len
            &&& exists|index: int| 0 <= index < len
                && #[trigger] texts@[node].visible_ids()[index] == id
                && index + (if side == Side::After { 1int } else { 0int }) == q.1
            &&& at_edge == (if upstream { q.1 == 0 } else { q.1 == len })
            &&& !at_edge ==> (side == Side::After) == upstream
            &&& at_edge && side == Side::Before ==> q.1 == 0
            &&& at_edge && side == Side::After ==> q.1 == len
        },
        Target::Boundary { node, side } => {
            &&& ids.key(q.0) == Some(node) && ids.back(node) == Some(q.0)
            &&& side::replicated(k) ==> width(texts, node) == 0 && node_width(k) == 0
            &&& (side == Side::Before) == if q.0 == p.block || side::replicated(k) {
                upstream
            } else { q.1 == 0 }
        },
    }
}

pub(super) open spec fn stored(
    doc: Document, ids: NodeMap, texts: &Texts, p: TextBlockPosition, a: Anchor,
) -> bool {
    exists|q: Point| #[trigger] correct(doc, p, q) && bound(doc, ids, texts, p, q, a)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires ready(*doc, *ids, texts, pos),
    ensures stored(*doc, *ids, texts, pos, r),
))]
pub(super) fn capture(
    doc: &Document,
    ids: &NodeMap,
    texts: &BTreeMap<OperationId, TextReplica>,
    pos: TextBlockPosition,
) -> Anchor {
    #[cfg(verus_keep_ghost)]
    proof! { resolve::ready(*doc, pos); }
    let point = pos.to_node_position(doc);
    #[cfg(verus_keep_ghost)]
    proof! { resolve::result(*doc, pos, point); }
    let point = point.expect("valid selection");
    let local = point.node();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(correct(*doc, pos, resolve::point(point)));
        assert(doc.arena.nodes@.contains_key(pos.block.0));
        assert(doc.arena.nodes@.contains_key(local.0));
    }
    let (block, node) = ids.anchor_keys(pos.block, local);
    let text = texts.get(&node);
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::operation_order::order_laws();
        lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq(texts, &node, text);
    }
    let len = match text {
        Some(t) => t.visible_len(),
        None => 0,
    };
    let kind = doc.node(local).unwrap().kind();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(len == width(texts, node));
        assert(side::replicated(*kind) ==> node_width(*kind) == len);
    }
    let address = side::address(pos, local, kind, point.node_offset(), len);
    let at = {
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            requires text.is_some(), text.unwrap().ready(), index < text.unwrap().visible_ids().len(),
            ensures r == Some(text.unwrap().visible_ids()[index as int]),
        ))]
        |index: usize| -> Option<ElementId> {
            match text {
                Some(t) => t.element_at(index),
                None => None,
            }
        }
    };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost index = match address {
            Address::Character { index, .. } => index,
            _ => 0usize,
        };
    }
    let anchor = Anchor::bind(block, node, address, at);
    #[cfg(verus_keep_ghost)]
    proof! {
        if let Target::Character { id, .. } = anchor.target {
            assert(at.ensures((index,), Some(id)));
            assert(texts@[node].visible_ids()[index as int] == id);
        }
        assert(bound(*doc, *ids, texts, pos, resolve::point(point), anchor));
    }
    anchor
}
