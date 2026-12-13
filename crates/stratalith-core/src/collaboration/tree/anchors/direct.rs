//! Resolve a live text character or a text block boundary. The caller
//! handles relocated targets before lookup and deleted targets afterwards.
#[cfg(not(verus_keep_ghost))]
use super::{
    super::{NodeMap, TextReplica}, ElementId, OperationId, Target, side::{self, Side},
};
use crate::{Document, NodeId};
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use stratalith_document::TextBlock;
#[cfg(verus_keep_ghost)]
use crate::{
    ElementId, NodeMap, OperationId, TextReplica, ancestor::is_block, anchor_side::{self as side, Side},
    cursor::subtree_width, endpoint::Target, forest::forest, offset, resolve,
    text_block::TextBlock, text_reads, wrap::sound,
};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq};

type Texts = BTreeMap<OperationId, TextReplica>;

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn scalar(
    xs: Seq<ElementId>, id: ElementId, side: Side, edge: bool, local: int,
) -> bool {
    exists|i: int| 0 <= i < xs.len() && #[trigger] xs[i] == id &&
        local == if side == Side::Before {
            if edge { 0int } else { i }
        } else {
            if edge { xs.len() as int } else { i + 1 }
        }
}

pub(super) open spec fn located(
    doc: Document, ids: NodeMap, texts: &Texts, target: Target, answer: (NodeId, usize),
) -> bool {
    let m = doc.arena.nodes@;
    match target {
        Target::Boundary { node, side } => {
            let block = answer.0;
            let width = subtree_width(m, block);
            &&& ids.back(node) == Some(block) && m.contains_key(block.0)
            &&& is_block(m[block.0].kind) && width <= usize::MAX
            &&& answer.1 == if side == Side::Before { 0nat } else { width }
        },
        Target::Character { node, id, side, at_edge } => {
            let leaf = ids.back(node).unwrap();
            &&& ids.back(node).is_some() && m.contains_key(leaf.0)
            &&& side::replicated(m[leaf.0].kind) && texts@.contains_key(node)
            &&& exists|d: Map<u64, nat>| {
                let start = offset::location(m, d, leaf);
                &&& #[trigger] offset::measurable(m, d, leaf)
                &&& start.is_some() && start.unwrap().block == answer.0
                &&& scalar(texts@[node].visible_ids(), id, side, at_edge, answer.1 - start.unwrap().offset)
            }
        },
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires text.ready(),
    ensures forall|n: int| #[trigger] scalar(text.visible_ids(), id, side, edge, n) ==>
        r.is_some() && r.unwrap() == n,
))]
fn local(text: &TextReplica, id: ElementId, side: Side, edge: bool) -> Option<usize> {
    if edge {
        return Some(side::pick(side, 0, text.visible_len()));
    }
    let found = text.visible_range_of(id);
    #[cfg(verus_keep_ghost)]
    proof! {
        let xs = text.visible_ids();
        assert forall|n: int| #[trigger] scalar(text.visible_ids(), id, side, edge, n) implies
            found.is_some() && n == (if side == Side::Before {
                found.unwrap().start
            } else { found.unwrap().end }) by {
            let i = choose|i: int| 0 <= i < xs.len() && #[trigger] xs[i] == id &&
                n == if side == Side::Before {
                    if edge { 0int } else { i }
                } else {
                    if edge { xs.len() as int } else { i + 1 }
                };
            assert(xs[i] == id);
        }
    }
    let range = found?;
    Some(side::pick(side, range.start, range.end))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires sound(*doc), ids.valid(), text_reads::valid(texts),
        exists|answer: (NodeId, usize)| #[trigger] located(*doc, *ids, texts, target, answer),
    ensures forall|answer: (NodeId, usize)| #[trigger] located(*doc, *ids, texts, target, answer)
        ==> r == Some(answer),
))]
pub(super) fn read(
    doc: &Document, ids: &NodeMap, texts: &Texts, target: Target,
) -> Option<(NodeId, usize)> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost answer = choose|answer: (NodeId, usize)| #[trigger] located(*doc, *ids, texts, target, answer);
        let ghost m = doc.arena.nodes@;
    }
    match target {
        Target::Boundary { node, side } => {
            let id = ids.local_id(node)?;
            let block = match TextBlock::new(doc, id) {
                Ok(block) => block,
                Err(_) => return None,
            };
            let offset = match side {
                Side::Before => 0,
                Side::After => block.cursor_len(),
            };
            Some((id, offset))
        }
        Target::Character { node, id, side, at_edge } => {
            let leaf = ids.local_id(node)?;
            if !side::supports_replicated_text(doc.node(leaf)?.kind()) {
                return None;
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost rank = choose|d: Map<u64, nat>| {
                    let start = offset::location(m, d, leaf);
                    &&& #[trigger] offset::measurable(m, d, leaf)
                    &&& start.is_some() && start.unwrap().block == answer.0
                    &&& scalar(texts@[node].visible_ids(), id, side, at_edge, answer.1 - start.unwrap().offset)
                };
            }
            #[cfg(verus_keep_ghost)]
            proof! { resolve::locate_ready(*doc, leaf, rank); }
            let location = doc.offset_in_text_block(leaf);
            #[cfg(verus_keep_ghost)]
            proof! { resolve::location(*doc, leaf, rank, location); }
            let start = match location {
                Ok(start) => start,
                Err(_) => return None,
            };
            let replica = texts.get(&node);
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::operation_order::order_laws();
                lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq(texts, &node, replica);
                assert(texts@[node].ready());
            }
            let text = replica?;
            let pos = local(text, id, side, at_edge);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|a: (NodeId, usize)| #[trigger] located(*doc, *ids, texts, target, a)
                    implies pos.is_some() && a.0 == start.block && start.offset + pos.unwrap() == a.1 by {
                    let d = choose|d: Map<u64, nat>| {
                        let p = offset::location(m, d, leaf);
                        &&& #[trigger] offset::measurable(m, d, leaf)
                        &&& p.is_some() && p.unwrap().block == a.0
                        &&& scalar(texts@[node].visible_ids(), id, side, at_edge, a.1 - p.unwrap().offset)
                    };
                    assert(forest(m, d));
                    resolve::location(*doc, leaf, d, location);
                    assert(scalar(text.visible_ids(), id, side, at_edge, a.1 - start.offset));
                }
                assert(start.offset + pos.unwrap() == answer.1);
            }
            Some(side::compose(start, pos?))
        }
    }
}
