use crate::{
    Document, TextBlockPosition, anchor_side::{self as side, Address, Side, replicated},
    anchor_visible, attachment::forest, cursor::{self, atomic, node_width, subtree_width},
    element::ElementId, kind, mark_bounds::search, resolve::point, resolve_choice::Point,
    resolve_kind, resolve_pair, resolve_scan::correct, run::Run, tail_index::cached,
    undo_update::Groups, visible, wrap::sound, wrapping::in_bounds,
};
use std::collections::BTreeMap;
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

verus! {
// The ID map must associate the chosen text node with an index of the same
// visible width. No offset, character identity or side is assumed here.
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
) -> (r: TextBlockPosition)
    requires sound(*doc), in_bounds(*doc, p), matches_width(*doc, p, visible::length(order@)),
        btree_map_wf(runs), forest(runs@, roots@), cached(runs@, roots@, groups, order@), search(read),
    ensures r == p,
{
    let (q, start) = resolve_pair::roundtrip(doc, p).unwrap();
    let id = q.node();
    let offset = q.node_offset();
    let node = doc.arena.get(id).unwrap();
    let len = visible::total(order);
    proof {
        assert(correct(*doc, p, point(q)));
        assert(replicated(node.kind) ==> node_width(node.kind) == len);
    }
    let side = match side::address(p, id, &node.kind, offset, len) {
        Address::Boundary(side) => side,
        Address::Character { index, side, at_edge: edge } => {
            let (_, range) = anchor_visible::by_id(runs, roots, groups, order, index, read);
            let local = if edge {
                side::pick(side, 0, len)
            } else {
                side::pick(side, range.start, range.end)
            };
            assert(local == offset);
            return side::compose(start, local, p.affinity);
        },
    };
    if id == p.block {
        proof { block_boundary(*doc, p, point(q)); }
        let end = cursor::length(&doc.arena, id);
        assert(end == 0);
        return TextBlockPosition { block: id, offset: side::pick(side, 0, end), affinity: p.affinity };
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
    side::compose(start, local, p.affinity)
}
}
