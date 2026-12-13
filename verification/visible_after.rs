use crate::{
    Document, Edit, NodeId, NodeMap, forest::{children, edge, forest, under},
    mixed::origin, mutation::changed, projection_trace::{consistent, effect},
    remap::Change, reservations::plan, reserved_ids::covers,
    structural_batch::{outcome, trace}, trace::{same_tree, single_replace},
    tree::Staged, wrap::sound, write_trace::State,
};
use vstd::prelude::*;

verus! {
// Check the old tree only. Removing a whole subtree releases the caller
// from supplying its old entries. A later insertion needs its own key.
pub(crate) open spec fn kept(doc: Document, xs: Seq<Edit>, id: NodeId) -> bool {
    let m = doc.arena.nodes@;
    m.contains_key(id.0) && !(exists|root: NodeId, depth: nat|
        #[trigger] under(m, root, id, depth) && xs.contains(Edit::RemoveNode(root)))
}

pub(crate) open spec fn retained(doc: Document, xs: Seq<Edit>, ids: NodeMap) -> bool {
    forall|id: NodeId| #[trigger] kept(doc, xs, id) ==> ids.key(id).is_some()
}

spec fn path(doc: Document, xs: Seq<Edit>, ss: Seq<Staged>) -> bool {
    &&& ss.len() == xs.len()+1 && origin(doc, ss[0])
    &&& forall|i: int| 0 <= i < xs.len() ==> changed(ss[i], ss[i+1], #[trigger] xs[i])
}

spec fn survives(ss: Seq<Staged>, id: NodeId) -> bool {
    forall|i: int| 0 <= i < ss.len() ==> (#[trigger] ss[i]).document.arena.nodes@.contains_key(id.0)
}

// A live ID with no insertion must have been present at every revision.
proof fn previous(doc: Document, xs: Seq<Edit>, ss: Seq<Staged>, id: NodeId, i: int)
    requires path(doc, xs, ss), 0 <= i < ss.len(),
        ss.last().document.arena.nodes@.contains_key(id.0),
        forall|j: int| 0 <= j < xs.len() ==> match #[trigger] xs[j] {
            Edit::InsertNode { id: new, .. } => new != id,
            _ => true,
        },
    ensures ss[i].document.arena.nodes@.contains_key(id.0),
    decreases ss.len()-i,
{
    if i+1 < ss.len() {
        previous(doc, xs, ss, id, i+1);
        assert(changed(ss[i], ss[i+1], xs[i]));
        if xs[i] is ReplaceNodeText {
            assert(same_tree(ss[i].document.arena.nodes@, ss[i+1].document.arena.nodes@));
        }
    } else {
        assert(ss[i] == ss.last());
    }
}

// While a child survives, so does its original parent. Even if a cut
// changes the child's own child list, the parent still lists the child.
proof fn parent(
    doc: Document, xs: Seq<Edit>, ss: Seq<Staged>, id: NodeId, p: NodeId, i: int,
)
    requires path(doc, xs, ss), 0 <= i < ss.len(), survives(ss, id),
        doc.arena.nodes@[id.0].parent == Some(p),
    ensures
        ss[i].document.arena.nodes@.contains_key(p.0),
        ss[i].document.arena.nodes@[id.0].parent == Some(p),
        sound(ss[i].document),
    decreases i,
{
    let n = ss[i].document.arena.nodes@;
    assert(n.contains_key(id.0));
    if i > 0 {
        parent(doc, xs, ss, id, p, i-1);
        let m = ss[i-1].document.arena.nodes@;
        assert(changed(ss[i-1], ss[i], xs[i-1]));
        if let Edit::RemoveNode(root) = xs[i-1] {
            assert(m.contains_key(id.0));
            assert(n.contains_key(p.0));
            if m[root.0].parent == Some(id) {
                let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
                assert(edge(m, p.0, id, d));
                assert(p != id);
                assert(n[p.0] == m[p.0]);
                assert(children(n, p.0).contains(id));
            } else {
                assert(n[id.0] == m[id.0]);
            }
        } else if xs[i-1] is ReplaceNodeText {
            assert(same_tree(m, n));
        } else {
            assert(m.contains_key(id.0));
        }
    }
    let d = choose|d: Map<u64, nat>| #[trigger] forest(n, d);
    assert(edge(n, p.0, id, d));
}

proof fn not_cut(
    doc: Document, xs: Seq<Edit>, ss: Seq<Staged>, id: NodeId, root: NodeId, depth: nat,
)
    requires path(doc, xs, ss), survives(ss, id), under(doc.arena.nodes@, root, id, depth),
    ensures !xs.contains(Edit::RemoveNode(root)),
    decreases depth,
{
    if id == root {
        if xs.contains(Edit::RemoveNode(root)) {
            let i = xs.index_of(Edit::RemoveNode(root));
            assert(xs[i] == Edit::RemoveNode(root));
            assert(changed(ss[i], ss[i+1], xs[i]));
            assert(ss[i+1].document.arena.nodes@.contains_key(root.0));
        }
    } else {
        let p = doc.arena.nodes@[id.0].parent.unwrap();
        assert forall|i: int| 0 <= i < ss.len() implies
            (#[trigger] ss[i]).document.arena.nodes@.contains_key(p.0) by {
            parent(doc, xs, ss, id, p, i);
        }
        not_cut(doc, xs, ss, p, root, (depth-1) as nat);
    }
}

pub(crate) proof fn covered(a: State, b: State, xs: Seq<Edit>, ids: NodeMap, cs: Seq<Change>)
    requires consistent(a), consistent(b), ids.valid(), retained(a.0, xs, ids),
        effect(a, b, xs, ids.keys(), Ok(cs)),
    ensures ids.covers(b.0),
{
    let p = plan(a.0.arena.next_id, a.1, ids.keys(), xs, xs.len() as int);
    assert(p.is_ok());
    let fresh = match p { Ok(f) => f, Err(_) => return };
    assert(covers(a.1, fresh, ids.keys(), xs, xs.len() as int));
    assert forall|id: NodeId| #[trigger] b.0.arena.nodes@.contains_key(id.0)
        implies ids.key(id).is_some() by {
        if ids.key(id).is_none() {
            if single_replace(xs) {
                assert(same_tree(a.0.arena.nodes@, b.0.arena.nodes@));
                assert forall|root: NodeId| !#[trigger] xs.contains(Edit::RemoveNode(root)) by {
                    if xs.contains(Edit::RemoveNode(root)) {
                        assert(xs.index_of(Edit::RemoveNode(root)) == 0);
                    }
                }
            } else {
                assert(outcome(a.0, xs, Some((b.0, cs))));
                let ss = choose|ss: Seq<Staged>| #[trigger] trace(a.0, xs, ss, Some((b.0, cs)));
                assert(path(a.0, xs, ss));
                assert forall|j: int| 0 <= j < xs.len() implies match #[trigger] xs[j] {
                    Edit::InsertNode { id: new, .. } => new != id,
                    _ => true,
                } by {
                    if let Edit::InsertNode { id: new, .. } = xs[j] {
                        assert(ids.keys()(new).is_some());
                    }
                }
                assert forall|i: int| 0 <= i < ss.len() implies
                    (#[trigger] ss[i]).document.arena.nodes@.contains_key(id.0) by {
                    previous(a.0, xs, ss, id, i);
                }
                assert(ss[0].document.arena.nodes@.contains_key(id.0));
                assert forall|root: NodeId, depth: nat|
                    #[trigger] under(a.0.arena.nodes@, root, id, depth)
                    implies !xs.contains(Edit::RemoveNode(root)) by {
                    not_cut(a.0, xs, ss, id, root, depth);
                }
            }
            assert(kept(a.0, xs, id));
        }
    }
}
}
