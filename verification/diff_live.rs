use crate::{
    Document, Edit, NodeId, NodeMap, cut_coverage::closed, cuts::removals,
    forest::{children, edge, forest, sibling_membership}, mutation::changed, order::order,
    projection_trace::{consistent, effect}, prune::unlinked, relocate::siblings,
    remap::Change, reservations::plan, structural_batch::{outcome, trace},
    trace::single_replace, tree::Staged, wrap::sound, write_trace::State,
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn present(doc: Document, e: Edit) -> bool {
    let m = doc.arena.nodes@;
    match e {
        Edit::InsertNode { id, parent, kind, .. } =>
            m.contains_key(id.0) && m[id.0].parent == parent && m[id.0].kind == kind,
        _ => false,
    }
}

pub(crate) open spec fn installed(b: State, e: Edit) -> bool {
    present(b.0, e)
}

spec fn preserved(a: Document, b: Document, keep: Map<u64, ()>) -> bool {
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    forall|k: u64| #[trigger] keep.contains_key(k) ==> n.contains_key(k)
        && n[k].kind == m[k].kind && n[k].parent == m[k].parent
}

pub(crate) open spec fn pair(list: Seq<NodeId>, x: NodeId, y: NodeId) -> bool {
    list.contains(x) && list.contains(y) && list.index_of(x) < list.index_of(y)
}

pub(crate) open spec fn sibling_order(a: Document, b: Document, keep: Map<u64, ()>) -> bool {
    forall|p: Option<NodeId>, x: NodeId, y: NodeId|
        keep.contains_key(x.0) && keep.contains_key(y.0)
        && #[trigger] pair(siblings(a.arena.nodes@, a.blocks@, p), x, y)
        ==> pair(siblings(b.arena.nodes@, b.blocks@, p), x, y)
}

// At the edited position, an insertion shifts the suffix right and a
// removal shifts it left. Neither case can reverse two surviving entries.
proof fn shifted(
    a: Seq<NodeId>, b: Seq<NodeId>, x: NodeId, y: NodeId, id: NodeId, i: int, insert: bool,
)
    requires pair(a, x, y), b.no_duplicates(),
        if insert {
            0 <= i <= a.len() && b == a.insert(i, id)
        } else {
            0 <= i < a.len() && a[i] == id && id != x && id != y && b == a.remove(i)
        },
    ensures pair(b, x, y),
{
    let u = a.index_of(x);
    let v = a.index_of(y);
    assert(a[u] == x && a[v] == y);
    let delta = if insert { 1int } else { -1int };
    let j = if u < i { u } else { u + delta };
    let k = if v < i { v } else { v + delta };
    assert(0 <= j < k < b.len());
    assert(b[j] == x && b[k] == y);
    assert(b.contains(x) && b.contains(y));
    assert(b[b.index_of(x)] == x && b[b.index_of(y)] == y);
    assert(b.index_of(x) == j && b.index_of(y) == k);
}

proof fn pair_step(a: Staged, b: Staged, e: Edit, p: Option<NodeId>, x: NodeId, y: NodeId)
    requires
        sound(a.document), changed(a, b, e),
        pair(siblings(a.document.arena.nodes@, a.document.blocks@, p), x, y),
        b.document.arena.nodes@.contains_key(x.0),
        b.document.arena.nodes@[x.0].parent == a.document.arena.nodes@[x.0].parent,
        match e {
            Edit::RemoveNode(root) => root != x && root != y,
            Edit::InsertNode { .. } => true,
            _ => false,
        },
    ensures pair(siblings(b.document.arena.nodes@, b.document.blocks@, p), x, y),
{
    let m = a.document.arena.nodes@;
    let n = b.document.arena.nodes@;
    let before = siblings(m, a.document.blocks@, p);
    let after = siblings(n, b.document.blocks@, p);
    let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    let f = choose|f: Map<u64, nat>| #[trigger] forest(n, f);
    sibling_membership(m, a.document.blocks@, d, p, x);
    sibling_membership(n, b.document.blocks@, f, p, x);
    match e {
        Edit::InsertNode { id, parent, index, .. } => {
            assert(order(a.document)[p] == before);
            assert(order(b.document)[p] == after);
            if parent == p {
                shifted(before, after, x, y, id, index as int, true);
            }
        },
        Edit::RemoveNode(root) => {
            if let Some(q) = p {
                assert(edge(n, q.0, x, f));
                assert(n.contains_key(q.0));
                if m[root.0].parent != p { assert(n[q.0] == m[q.0]); }
            }
            if m[root.0].parent == p {
                sibling_membership(m, a.document.blocks@, d, p, root);
                if p.is_none() {
                    assert(before[before.index_of(root)] == root);
                    crate::prune::erase(before, before.index_of(root));
                }
                assert(unlinked(before, after, root));
                let i = choose|i: int| 0 <= i < before.len() && before[i] == root
                    && after == #[trigger] before.remove(i);
                shifted(before, after, x, y, root, i, false);
            }
        },
        _ => {},
    }
}

// The retained set is closed under parents. None of its ancestor chains
// can reach a removed root, even after earlier cuts changed child lists.
proof fn outside(
    a: Staged, b: Staged, root: NodeId, keep: Map<u64, ()>, id: NodeId, d: Map<u64, nat>,
)
    requires
        changed(a, b, Edit::RemoveNode(root)), sound(a.document),
        forest(a.document.arena.nodes@, d), closed(a.document, keep),
        keep.contains_key(id.0), !keep.contains_key(root.0),
    ensures
        b.document.arena.nodes@.contains_key(id.0),
        b.document.arena.nodes@[id.0].kind == a.document.arena.nodes@[id.0].kind,
        b.document.arena.nodes@[id.0].parent == a.document.arena.nodes@[id.0].parent,
    decreases d[id.0],
{
    let m = a.document.arena.nodes@;
    let n = b.document.arena.nodes@;
    let next = choose|e: Map<u64, nat>| #[trigger] forest(n, e);
    if let Some(p) = m[id.0].parent {
        assert(edge(m, p.0, id, d));
        outside(a, b, root, keep, p, d);
        assert(n.contains_key(id.0));
        if m[root.0].parent == Some(id) {
            assert(p != id);
            assert(n[p.0] == m[p.0]);
            assert(children(n, p.0).contains(id));
            assert(edge(n, p.0, id, next));
        }
    } else if m[root.0].parent == Some(id) {
        assert(a.document.blocks@.contains(id));
        assert(b.document.blocks@.contains(id));
    }
    assert(n.contains_key(id.0));
    if m[root.0].parent != Some(id) { assert(n[id.0] == m[id.0]); }
}

proof fn prefix(
    a: Document, b: Document, cut: Seq<Edit>, add: Seq<Edit>, keep: Map<u64, ()>,
    cs: Seq<Change>, ss: Seq<Staged>, i: int,
)
    requires
        closed(a, keep), removals(a, keep, cut),
        forall|j: int| 0 <= j < add.len() ==> (#[trigger] add[j] is InsertNode),
        trace(a, cut+add, ss, Some((b, cs))), 0 <= i < ss.len(),
    ensures
        sound(ss[i].document), closed(ss[i].document, keep), preserved(a, ss[i].document, keep),
        sibling_order(a, ss[i].document, keep),
        forall|j: int| 0 <= j && cut.len()+j < i ==> present(ss[i].document, #[trigger] add[j]),
    decreases i,
{
    let n = ss[i].document.arena.nodes@;
    if i == 0 {
        assert forall|k: u64| #[trigger] keep.contains_key(k) implies n.contains_key(k) by {
            assert(a.arena.nodes@.contains_key(k));
        }
        assert forall|p: Option<NodeId>| #[trigger] siblings(n, ss[i].document.blocks@, p)
            == siblings(a.arena.nodes@, a.blocks@, p) by {
            if let Some(q) = p {
                if n.contains_key(q.0) { assert(n[q.0].children@ == a.arena.nodes@[q.0].children@); }
            }
        }
    } else {
        prefix(a, b, cut, add, keep, cs, ss, i-1);
        let prev = ss[i-1];
        let m = prev.document.arena.nodes@;
        let e = (cut+add)[i-1];
        assert(changed(prev, ss[i], e));
        if i <= cut.len() {
            assert(e == cut[i-1]);
            assert(cut[i-1] is RemoveNode);
            if let Edit::RemoveNode(root) = e {
                let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
                assert forall|k: u64| #[trigger] keep.contains_key(k) implies
                    n.contains_key(k) && n[k].kind == m[k].kind && n[k].parent == m[k].parent by {
                    outside(prev, ss[i], root, keep, NodeId(k), d);
                }
            }
        } else {
            assert(e == add[i-1-cut.len()]);
            assert(e is InsertNode);
            assert(present(ss[i].document, e));
            assert forall|j: int| 0 <= j && cut.len()+j < i implies
                present(ss[i].document, #[trigger] add[j]) by {
                if cut.len()+j < i-1 { assert(present(prev.document, add[j])); }
            }
        }
        assert(preserved(a, ss[i].document, keep));
        assert forall|p: Option<NodeId>, x: NodeId, y: NodeId|
            keep.contains_key(x.0) && keep.contains_key(y.0)
            && #[trigger] pair(siblings(a.arena.nodes@, a.blocks@, p), x, y)
            implies pair(siblings(n, ss[i].document.blocks@, p), x, y) by {
            pair_step(prev, ss[i], e, p, x, y);
        }
    }
}

pub(crate) proof fn live(
    a: State, b: State, ids: NodeMap, cut: Seq<Edit>, add: Seq<Edit>, keep: Map<u64, ()>,
    cs: Seq<Change>,
)
    requires
        consistent(a), consistent(b), closed(a.0, keep), removals(a.0, keep, cut),
        forall|i: int| 0 <= i < add.len() ==> (#[trigger] add[i] is InsertNode),
        effect(a, b, cut+add, ids.keys(), Ok(cs)),
    ensures
        sibling_order(a.0, b.0, keep),
        forall|id: NodeId| #[trigger] keep.contains_key(id.0) ==>
            b.0.arena.nodes@.contains_key(id.0)
            && b.0.arena.nodes@[id.0].kind == a.0.arena.nodes@[id.0].kind
            && b.0.arena.nodes@[id.0].parent == a.0.arena.nodes@[id.0].parent,
        forall|i: int| 0 <= i < add.len() ==> installed(b, #[trigger] add[i]),
{
    let xs = cut+add;
    if cut.len() > 0 {
        assert(xs[0] == cut[0]);
        assert(cut[0] is RemoveNode);
    } else if add.len() > 0 {
        assert(xs[0] == add[0]);
        assert(add[0] is InsertNode);
    }
    assert(!single_replace(xs));
    assert(plan(a.0.arena.next_id, a.1, ids.keys(), xs, xs.len() as int).is_ok());
    assert(outcome(a.0, xs, Some((b.0, cs))));
    let ss = choose|ss: Seq<Staged>| #[trigger] trace(a.0, xs, ss, Some((b.0, cs)));
    prefix(a.0, b.0, cut, add, keep, cs, ss, ss.len()-1);
}

pub(crate) proof fn relative(
    a: State, b: State, ids: NodeMap, cut: Seq<Edit>, add: Seq<Edit>, keep: Map<u64, ()>,
    cs: Seq<Change>, p: Option<NodeId>, x: NodeId, y: NodeId,
)
    requires
        consistent(a), consistent(b), closed(a.0, keep), removals(a.0, keep, cut),
        forall|i: int| 0 <= i < add.len() ==> (#[trigger] add[i] is InsertNode),
        effect(a, b, cut+add, ids.keys(), Ok(cs)),
        keep.contains_key(x.0), keep.contains_key(y.0),
        pair(siblings(a.0.arena.nodes@, a.0.blocks@, p), x, y),
    ensures pair(siblings(b.0.arena.nodes@, b.0.blocks@, p), x, y),
{
    live(a, b, ids, cut, add, keep, cs);
}
}
