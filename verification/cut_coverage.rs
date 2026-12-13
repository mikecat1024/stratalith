use crate::{
    Document, Edit, NodeId, cuts::{cut, removals}, forest::{edge, forest, under},
    visible_after::kept, wrap::sound,
};
use vstd::prelude::*;

verus! {
// A surviving child has a surviving parent. Following these edges reaches
// a root or a retained parent, where an omitted node would itself be a cut.
proof fn survivor(
    doc: Document, keep: Map<u64, ()>, xs: Seq<Edit>, id: NodeId, depth: Map<u64, nat>,
)
    requires forest(doc.arena.nodes@, depth), removals(doc, keep, xs), kept(doc, xs, id),
    ensures keep.contains_key(id.0),
    decreases depth[id.0],
{
    let m = doc.arena.nodes@;
    assert(under(m, id, id, 0));
    assert(!xs.contains(Edit::RemoveNode(id)));
    assert(!cut(doc, keep, id));
    if !keep.contains_key(id.0) {
        let parent = m[id.0].parent.unwrap();
        assert(edge(m, parent.0, id, depth));
        assert forall|root: NodeId, fuel: nat| #[trigger] under(m, root, parent, fuel)
            implies !xs.contains(Edit::RemoveNode(root)) by {
            assert(under(m, root, id, fuel+1));
        }
        survivor(doc, keep, xs, parent, depth);
    }
}

pub(crate) proof fn coverage(doc: Document, keep: Map<u64, ()>, xs: Seq<Edit>)
    requires sound(doc), removals(doc, keep, xs),
    ensures forall|id: NodeId| #[trigger] kept(doc, xs, id) ==> keep.contains_key(id.0),
{
    let depth = choose|d: Map<u64, nat>| #[trigger] forest(doc.arena.nodes@, d);
    assert forall|id: NodeId| #[trigger] kept(doc, xs, id) implies keep.contains_key(id.0) by {
        survivor(doc, keep, xs, id, depth);
    }
}

pub(crate) open spec fn closed(doc: Document, keep: Map<u64, ()>) -> bool {
    let m = doc.arena.nodes@;
    forall|k: u64| #[trigger] keep.contains_key(k) ==> m.contains_key(k)
        && (m[k].parent.is_none() || keep.contains_key(m[k].parent.unwrap().0))
}

proof fn ancestor(
    doc: Document, keep: Map<u64, ()>, id: NodeId, root: NodeId, fuel: nat,
)
    requires closed(doc, keep), keep.contains_key(id.0), under(doc.arena.nodes@, root, id, fuel),
    ensures keep.contains_key(root.0),
    decreases fuel,
{
    if id != root {
        ancestor(doc, keep, doc.arena.nodes@[id.0].parent.unwrap(), root, (fuel-1) as nat);
    }
}

pub(crate) proof fn exact(doc: Document, keep: Map<u64, ()>, xs: Seq<Edit>)
    requires sound(doc), removals(doc, keep, xs), closed(doc, keep),
    ensures forall|id: NodeId| #[trigger] kept(doc, xs, id) == keep.contains_key(id.0),
{
    coverage(doc, keep, xs);
    assert forall|id: NodeId| #[trigger] kept(doc, xs, id) == keep.contains_key(id.0) by {
        if keep.contains_key(id.0) {
            assert forall|root: NodeId, fuel: nat| #[trigger] under(doc.arena.nodes@, root, id, fuel)
                implies !xs.contains(Edit::RemoveNode(root)) by {
                ancestor(doc, keep, id, root, fuel);
                assert(!cut(doc, keep, root));
            }
        }
    }
}

// Insertions after the removal prefix can restore IDs. They do not change
// which nodes were continuously present from the original document.
pub(crate) proof fn extended(doc: Document, keep: Map<u64, ()>, xs: Seq<Edit>, ys: Seq<Edit>)
    requires sound(doc), closed(doc, keep), removals(doc, keep, xs),
        forall|i: int| 0 <= i < ys.len() ==> !(#[trigger] ys[i] is RemoveNode),
    ensures forall|id: NodeId| #[trigger] kept(doc, xs+ys, id) == keep.contains_key(id.0),
{
    exact(doc, keep, xs);
    let all = xs+ys;
    assert forall|root: NodeId| #[trigger] all.contains(Edit::RemoveNode(root))
        == #[trigger] xs.contains(Edit::RemoveNode(root)) by {
        let edit = Edit::RemoveNode(root);
        if all.contains(edit) {
            let i = all.index_of(edit);
            if i >= xs.len() { assert(ys[i-xs.len()] == edit); }
            assert(xs[i] == edit);
        }
        if xs.contains(edit) { assert(all[xs.index_of(edit)] == edit); }
    }
    assert forall|id: NodeId| #[trigger] kept(doc, all, id) == keep.contains_key(id.0) by {
        assert(kept(doc, xs, id) == keep.contains_key(id.0));
    }
}
}
