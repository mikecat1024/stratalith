use crate::{
    Document, Edit, FIRST_TEXT, NodeId, NodeKind, NodeMap, ROOT_PARAGRAPH,
    cuts::{cut, removals}, diff::Diff, first_applied::insertion, first_projection::contents,
    first_steps::{bindings, phase}, kind_comparison::{fields, same},
    numbering::{cursor, number, prefix}, propose::{Sites, decision, history, parent, prepared},
    replay_layout::{scan_witness, walk::keys}, replica_write::Projection,
};
use vstd::prelude::*;

verus! {
// The paragraph is always retained. The only possible removal is a live
// leaf that has just become hidden, and the planner emits it exactly once.
proof fn cuts(doc: Document, keep: Map<u64, ()>, removed: Seq<Edit>, old: bool, show: bool)
    requires
        removals(doc, keep, removed),
        doc.arena.nodes@.dom() == (if old { set![0u64, 1u64] } else { set![0u64] }),
        old ==> doc.arena.nodes@[1].parent == Some(NodeId(0)),
        keep.contains_key(0), keep.contains_key(1) == (old && show),
    ensures removed == (if old && !show { seq![Edit::RemoveNode(NodeId(1))] } else { seq![] }),
{
    let leaf = NodeId(1);
    let remove = Edit::RemoveNode(leaf);
    assert(cut(doc, keep, leaf) == (old && !show));
    assert(removed.contains(remove) == (old && !show));
    assert forall|i: int| 0 <= i < removed.len() implies #[trigger] removed[i] == remove by {
        assert(removed[i] is RemoveNode);
        if let Edit::RemoveNode(id) = removed[i] {
            assert(cut(doc, keep, id));
            assert(id == leaf);
        }
    }
    if removed.len() > 1 {
        assert(removed[0] != removed[1]);
    }
    if old && !show {
        assert(removed.len() == 1);
        assert(removed =~= seq![remove]);
    } else {
        if removed.len() > 0 {
            assert(removed[0] == remove);
            assert(removed.contains(remove));
        }
        assert(removed =~= seq![]);
    }
}

pub(crate) proof fn generated(
    view: Projection, text: Seq<char>, known: bool, old: bool, show: bool,
    xs: Sites, values: Seq<NodeKind>, edits: Seq<Edit>, ids: NodeMap,
)
    requires
        phase(view, text, known, old), xs == scan_witness::sites(show),
        contents(values, text, show), prepared(view, xs, values, edits),
        prefix(view, keys(xs), xs.len() as int, ids),
    ensures
        edits == (if old == show { seq![] }
            else if show { seq![insertion(values[1])] } else { seq![Edit::RemoveNode(NodeId(1))] }),
        bindings(ids, show),
{
    let doc = view.document;
    let m = doc.arena.nodes@;
    let ks = keys(xs);
    let root = NodeId(0);
    let leaf = NodeId(1);
    let h = choose|h: Seq<Diff>| #[trigger] history(view, xs, values, h, xs.len() as int)
        && h.last().completed(doc, edits);
    let d = h.last();
    assert(ks[0] == ROOT_PARAGRAPH);
    assert(number(view, ks, 0) == root);
    assert(ids.key(root) == Some(ROOT_PARAGRAPH) && ids.back(ROOT_PARAGRAPH) == Some(root));
    assert(parent(view, xs, 0) == None);
    assert(decision(view, xs, values, h, 0));
    assert(doc.blocks@.contains(root));
    assert(doc.blocks@.index_of(root) == 0);
    assert(h[0].at(None) == (0usize, 0usize));
    fields(values[0], values[0]);
    assert(h[0].reusable(doc, root, None, values[0]));
    assert(h[1].keep() == Map::empty().insert(root.0, ()));
    assert(h[1].added() == seq![]);

    if show {
        assert(ks[1] == FIRST_TEXT);
        assert(ks.contains(ROOT_PARAGRAPH));
        assert(ks[ks.index_of(ROOT_PARAGRAPH)] == ROOT_PARAGRAPH);
        assert(ks.index_of(ROOT_PARAGRAPH) == 0);
        assert(parent(view, xs, 1) == Some(root));
        // A hidden leaf can already have a permanent binding. Only its
        // first appearance needs to consume the next unissued ID.
        if known {
            assert(view.known@[FIRST_TEXT] == leaf);
        } else {
            assert(!view.known@.contains_key(FIRST_TEXT));
            assert(cursor(view, ks, 0) == 1 && cursor(view, ks, 1) == 1);
        }
        assert(number(view, ks, 1) == leaf);
        assert(ids.key(leaf) == Some(FIRST_TEXT) && ids.back(FIRST_TEXT) == Some(leaf));
        assert(decision(view, xs, values, h, 1));
        assert(h[1].at(Some(root)) == h[0].at(Some(root)));
        assert(h[1].at(Some(root)) == (0usize, 0usize));
        assert(d == h[2]);
        if old {
            assert(m[0].children@.contains(leaf));
            assert(m[0].children@.index_of(leaf) == 0);
            fields(m[1].kind, values[1]);
            assert(same(m[1].kind, values[1]));
            assert(h[1].reusable(doc, leaf, Some(root), values[1]));
            assert(d.added() == seq![]);
        } else {
            assert(!m.contains_key(leaf.0));
            assert(!h[1].reusable(doc, leaf, Some(root), values[1]));
            assert(d.added() =~= seq![insertion(values[1])]);
        }
    } else {
        assert(d == h[1]);
        if ids.back(FIRST_TEXT).is_some() {
            let i = choose|i: int| 0 <= i < xs.len() && #[trigger] ks[i] == FIRST_TEXT;
            assert(i == 0);
            assert(false);
        }
    }
    assert(bindings(ids, show));
    assert(d.keep().contains_key(0) && d.keep().contains_key(1) == (old && show));
    let removed = choose|r: Seq<Edit>| #[trigger] removals(doc, d.keep(), r)
        && edits == r + d.added();
    cuts(doc, d.keep(), removed, old, show);
    if old == show {
        assert(edits =~= seq![]);
    } else if show {
        assert(edits =~= seq![insertion(values[1])]);
    } else {
        assert(edits =~= seq![Edit::RemoveNode(leaf)]);
    }
}
}
