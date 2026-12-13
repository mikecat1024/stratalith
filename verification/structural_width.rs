use crate::{Document, Edit, NodeId, ancestor::nearest, cursor::{node_width, subtree_width},
    forest::forest, offset::measurable, removals::{live_block, readable},
    tree::same_nodes, wrap::sound, wrapping};
use vstd::prelude::*;

verus! {
// Reserve the full scalar width of each write. Removing or hiding content
// does not have to free space for the rest of the batch.
pub(crate) open spec fn fits(doc: Document, room: nat) -> bool {
    let m = doc.arena.nodes@;
    &&& room <= usize::MAX
    &&& forall|b: NodeId| #[trigger] live_block(m, b) ==> subtree_width(m, b) + room <= usize::MAX
}

pub(crate) proof fn narrow(doc: Document, amount: nat, rest: nat)
    requires fits(doc, amount), rest <= amount,
    ensures fits(doc, rest),
{
    let m = doc.arena.nodes@;
    assert forall|x: NodeId| #[trigger] live_block(m, x)
        implies subtree_width(m, x) + rest <= usize::MAX by {
        assert(subtree_width(m, x) + amount <= usize::MAX);
    }
}

pub(crate) open spec fn cost(edit: Edit) -> nat {
    match edit {
        Edit::InsertNode { kind, .. } => node_width(kind),
        Edit::ReplaceNodeText { text, .. } => text@.len(),
        _ => 0,
    }
}

pub(crate) open spec fn budget(xs: Seq<Edit>, i: int) -> nat
    decreases xs.len() - i,
{
    if 0 <= i < xs.len() { cost(xs[i]) + budget(xs, i+1) } else { 0 }
}

pub(crate) proof fn copied(a: Document, b: Document, room: nat)
    requires
        sound(a), sound(b), same_nodes(a, b), a.blocks@ == b.blocks@,
        a.arena.next_id == b.arena.next_id, fits(a, room),
    ensures fits(b, room),
{
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    let e = choose|e: Map<u64, nat>| #[trigger] forest(n, e);
    assert forall|k: u64| #[trigger] m.contains_key(k) && wrapping::content(m[k].kind) implies
        n.contains_key(k) && n[k].kind == m[k].kind && n[k].children@ == m[k].children@ by {
        assert(n.contains_key(k));
    }
    assert forall|id: NodeId| #[trigger] live_block(n, id) implies
        subtree_width(n, id) + room <= usize::MAX by {
        assert(live_block(m, id));
        wrapping::widths(m, n, d, e, id);
    }
}

pub(crate) proof fn usable(a: Document, edit: Edit, room: nat)
    requires sound(a), fits(a, room), cost(edit) <= room,
    ensures
        readable(a.arena),
        match edit {
            Edit::InsertNode { parent, kind, .. } => {
                &&& node_width(kind) <= usize::MAX
                &&& forall|d: Map<u64, nat>| #[trigger] forest(a.arena.nodes@, d) ==>
                    match parent {
                        Some(p) => a.arena.nodes@.contains_key(p.0) ==>
                            match nearest(a.arena.nodes@, d, p) {
                                Some(b) => subtree_width(a.arena.nodes@, b) + node_width(kind) <= usize::MAX,
                                None => true,
                            },
                        _ => true,
                    }
            },
            Edit::RemoveNode(id) =>
                exists|d: Map<u64, nat>| #[trigger] measurable(a.arena.nodes@, d, id),
            Edit::ReplaceNodeText { .. } => crate::trace::replacement_fits(a, edit),
            _ => true,
        },
{
    let m = a.arena.nodes@;
    let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    match edit {
        Edit::InsertNode { parent: Some(p), kind, .. } if m.contains_key(p.0) => {
            assert forall|e: Map<u64, nat>| #[trigger] forest(m, e) implies
                match nearest(m, e, p) {
                    Some(b) => subtree_width(m, b) + node_width(kind) <= usize::MAX,
                    None => true,
                } by {
                if let Some(b) = nearest(m, e, p) {
                    crate::cut_width::ancestor_rank(m, e, p, b);
                    assert(live_block(m, b));
                }
            }
        },
        Edit::RemoveNode(id) => {
            if m.contains_key(id.0) {
                if let Some(b) = nearest(m, d, id) {
                    crate::cut_width::ancestor_rank(m, d, id, b);
                    assert(live_block(m, b));
                }
            }
            assert(measurable(m, d, id));
        },
        Edit::ReplaceNodeText { node, text } => {
            if m.contains_key(node.0) && crate::text::field(m[node.0].kind).is_some()
                && nearest(m, d, node).is_some() {
                let b = nearest(m, d, node).unwrap();
                crate::cut_width::ancestor_rank(m, d, node, b);
                assert(live_block(m, b));
                crate::trace::block_fits(a, edit, b);
            } else {
                if m.contains_key(node.0) {
                    if let Some(b) = nearest(m, d, node) {
                        crate::cut_width::ancestor_rank(m, d, node, b);
                        assert(live_block(m, b));
                    }
                }
                assert(crate::text::fits(m, d, node, text@.len()));
            }
        },
        _ => {},
    }
}

// A valid inline has a parent that is either another inline or a text
// block. Following parent links must eventually reach the latter.
proof fn enclosing(a: Document, d: Map<u64, nat>, id: NodeId)
    requires sound(a), forest(a.arena.nodes@, d), a.arena.nodes@.contains_key(id.0),
        wrapping::content(a.arena.nodes@[id.0].kind),
    ensures nearest(a.arena.nodes@, d, id).is_some(),
    decreases d[id.0],
{
    let m = a.arena.nodes@;
    if !crate::ancestor::is_block(m[id.0].kind) {
        assert(crate::placement_invariant::allowed(m, d, m[id.0].parent, m[id.0].kind));
        let p = m[id.0].parent.unwrap();
        assert(crate::forest::edge(m, p.0, id, d));
        assert(crate::kind::accepts_child(m[p.0].kind, m[id.0].kind));
        assert(wrapping::content(m[p.0].kind));
        enclosing(a, d, p);
    }
}

pub(crate) proof fn available(a: Document, node: NodeId, text: String)
    requires sound(a), fits(a, text@.len()), a.arena.nodes@.contains_key(node.0),
        crate::text::field(a.arena.nodes@[node.0].kind).is_some(),
    ensures crate::mixed::available(a, Edit::ReplaceNodeText { node, text }),
{
    let m = a.arena.nodes@;
    let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    enclosing(a, d, node);
    let block = nearest(m, d, node).unwrap();
    crate::cut_width::ancestor_rank(m, d, node, block);
    assert(live_block(m, block));
    assert(crate::trace::replacement_block(a, Edit::ReplaceNodeText { node, text }, block));
}

pub(crate) proof fn written(
    a: Document, b: Document, edit: Edit, delta: Seq<crate::remap::Change>, rest: nat,
)
    requires sound(a), sound(b), fits(a, cost(edit) + rest),
        crate::trace::write_result(a, b, edit, Some(delta)),
    ensures fits(b, rest),
{
    crate::initial::written_widths(a, b, edit, delta);
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    assert(crate::initial::charge(edit) == cost(edit));
    assert forall|x: NodeId| #[trigger] live_block(n, x) implies
        subtree_width(n, x) + rest <= usize::MAX by {
        assert(live_block(m, x));
        assert(subtree_width(n, x) <= subtree_width(m, x) + cost(edit));
    }
}

pub(crate) proof fn inserted(a: Document, b: Document, id: NodeId, rest: nat)
    requires ({
        let m = a.arena.nodes@;
        let n = b.arena.nodes@;
        let width = node_width(n[id.0].kind);
        &&& fits(a, width + rest)
        &&& crate::cut_width::ordered(n, m, id)
        &&& n.dom() == m.dom().insert(id.0)
        &&& subtree_width(n, id) == width
        &&& forall|x: NodeId| #[trigger] m.contains_key(x.0) ==>
            subtree_width(n, x) <= subtree_width(m, x) + width
    }),
    ensures fits(b, rest),
{
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    assert forall|x: NodeId| #[trigger] live_block(n, x) implies
        subtree_width(n, x) + rest <= usize::MAX by {
        if x != id {
            assert(m.contains_key(x.0));
            assert(live_block(m, x));
        }
    }
}

pub(crate) proof fn removed(a: Document, b: Document, id: NodeId, rest: nat)
    requires ({
        let m = a.arena.nodes@;
        let n = b.arena.nodes@;
        &&& fits(a, rest)
        &&& crate::cut_width::ordered(m, n, id)
        &&& forall|x: NodeId| #[trigger] n.contains_key(x.0) ==>
            subtree_width(n, x) <= subtree_width(m, x)
    }),
    ensures fits(b, rest),
{
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    assert forall|x: NodeId| #[trigger] live_block(n, x) implies
        subtree_width(n, x) + rest <= usize::MAX by {
        assert(m.contains_key(x.0));
        assert(live_block(m, x));
    }
}
}
