use crate::{
    Document, NodeMap, PositionError, ProjectedDocument, TextBlockPosition,
    anchor_side::{self as side, Address, Side, replicated},
    anchor_visible, attachment::forest, cursor::{self, atomic, node_width, subtree_width},
    element::{ElementId, OperationId}, endpoint::{Anchor, Endpoint, SessionId, Target}, kind, mark_bounds::search, resolve::point, resolve_choice::Point,
    resolve_kind, resolve_pair, resolve_scan::correct, run::Run, tail_index::cached,
    undo_update::Groups, visible, wrap::sound, wrapping::in_bounds,
};
use std::collections::BTreeMap;
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

verus! {
// The supplied replica index must have the chosen text node's visible width.
// No offset, character identity or side is assumed here.
spec fn matches_width(doc: Document, p: TextBlockPosition, len: usize) -> bool {
    forall|x: Point| #[trigger] correct(doc, p, x) ==> {
        let k = doc.arena.nodes@[x.0.0].kind;
        replicated(k) ==> node_width(k) == len
    }
}

proof fn block_boundary(doc: Document, p: TextBlockPosition, x: Point)
    requires correct(doc, p, x), x.0 == p.block,
        replicated(doc.arena.nodes@[x.0.0].kind) ==> node_width(doc.arena.nodes@[x.0.0].kind) == 0,
    ensures subtree_width(doc.arena.nodes@, p.block) == 0,
{
    let m = doc.arena.nodes@;
    resolve_kind::shape(doc, p, x);
    if atomic(m[p.block.0].kind) {
        assert(node_width(m[p.block.0].kind) == 0);
        assert(crate::traversal::advance(m, seq![p.block], false).len() == 0);
        reveal_with_fuel(cursor::pending_width, 2);
    }
}

// Compose the local functions used to create and immediately resolve an
// anchor. Both lookups use the same node, visible index and character ID.
fn unchanged<F: Fn(&BTreeMap<ElementId, Run>, ElementId) -> Option<(ElementId, usize)>>(
    doc: &Document, p: TextBlockPosition, runs: &BTreeMap<ElementId, Run>, roots: &[ElementId],
    groups: &Groups, order: &[(ElementId, usize)], read: F,
    session: SessionId, ids: &NodeMap,
) -> (r: TextBlockPosition)
    requires sound(*doc), in_bounds(*doc, p), matches_width(*doc, p, visible::length(order@)),
        ids.valid(), ids.covers(*doc),
        btree_map_wf(runs), forest(runs@, roots@), cached(runs@, roots@, groups, order@), search(read),
    ensures r == p,
{
    let (q, start) = resolve_pair::roundtrip(doc, p).unwrap();
    let id = q.node();
    assert(doc.arena.nodes@.contains_key(p.block.0));
    assert(doc.arena.nodes@.contains_key(id.0));
    let (block, shared) = ids.anchor_keys(p.block, id);
    let offset = q.node_offset();
    let node = doc.arena.get(id).unwrap();
    let len = visible::total(order);
    proof {
        assert(correct(*doc, p, point(q)));
        assert(replicated(node.kind) ==> node_width(node.kind) == len);
    }
    proof { anchor_visible::valid(runs@, roots@, groups, order@); }
    let at = |i: usize| -> (r: Option<ElementId>)
        requires i < visible::length(order@),
        ensures r.is_some(), visible::represents(order@, i as int, r.unwrap()),
    { visible::visible_at(order, i) };
    let address = side::address(p, id, &node.kind, offset, len);
    let ghost index = match address {
        Address::Character { index, .. } => index,
        _ => 0usize,
    };
    let anchor = Anchor::bind(block, shared, address, at);
    let endpoint = Endpoint { session, anchor, affinity: p.affinity };
    let owner = ids.local_id(endpoint.anchor.block).unwrap();
    assert(owner == p.block);
    let (target, side) = match endpoint.anchor.target {
        Target::Boundary { node: n, side } => {
            assert(n == shared);
            (ids.local_id(n).unwrap(), side)
        },
        Target::Character { node: n, id: scalar, side, at_edge: edge } => {
            assert(n == shared);
            let leaf = ids.local_id(n).unwrap();
            assert(leaf == id);
            assert(at.ensures((index,), Some(scalar)));
            let range = anchor_visible::by_id(runs, roots, groups, order, scalar, Ghost(index), read);
            let local = if edge {
                side::pick(side, 0, len)
            } else {
                side::pick(side, range.start, range.end)
            };
            assert(local == offset);
            return endpoint.at(side::compose(start, local));
        },
    };
    assert(target == id);
    if target == owner {
        proof { block_boundary(*doc, p, point(q)); }
        let end = cursor::length(&doc.arena, target);
        assert(end == 0);
        return endpoint.at((target, side::pick(side, 0, end)));
    }
    proof {
        resolve_kind::shape(*doc, p, point(q));
        assert(atomic(node.kind));
        assert(node_width(node.kind) == if replicated(node.kind) { 0nat } else { 1nat });
    }
    let kind = kind::classify_cursor(&node.kind).unwrap();
    let local = match side {
        Side::Before => 0,
        Side::After => kind::measure(&kind),
    };
    assert(local == offset);
    endpoint.at(side::compose(start, local))
}

// Projection checks bindings for every live node before anchoring.
fn projected<F: Fn(&BTreeMap<ElementId, Run>, ElementId) -> Option<(ElementId, usize)>>(
    doc: Document, p: TextBlockPosition, runs: &BTreeMap<ElementId, Run>, roots: &[ElementId],
    groups: &Groups, order: &[(ElementId, usize)], read: F,
    session: SessionId, ids: &NodeMap,
) -> (r: Result<(ProjectedDocument<OperationId>, TextBlockPosition), PositionError>)
    requires sound(doc), in_bounds(doc, p), matches_width(doc, p, visible::length(order@)),
        ids.valid(), btree_map_wf(runs), forest(runs@, roots@),
        cached(runs@, roots@, groups, order@), search(read),
    ensures r.is_ok() == ids.covers(doc),
        r matches Ok((view, position)) ==> ids.projected(doc, view) && position == p,
        r.is_err() ==> r == Err(PositionError::UnrepresentableDocument),
{
    let view = ids.project(doc)?;
    let position = unchanged(&view, p, runs, roots, groups, order, read, session, ids);
    Ok((view, position))
}
}
