use crate::{NodeId, node::Node, store::Store};
use vstd::prelude::*;

verus! {
spec fn children<K>(m: Map<u64, Node<K>>, p: u64) -> Seq<NodeId> {
    if m.contains_key(p) { m[p].children@ } else { Seq::empty() }
}

spec fn edge<K>(m: Map<u64, Node<K>>, p: u64, c: NodeId, depth: Map<u64, nat>) -> bool {
    &&& children(m, p).contains(c) ==
        (m.contains_key(c.0) && m[c.0].parent == Some(NodeId(p)))
    &&& children(m, p).contains(c) ==> m.contains_key(p) && m.contains_key(c.0)
        && depth[p] < depth[c.0]
}

// Depth is a ghost ranking of parent edges, independent of allocation order.
spec fn forest<K>(m: Map<u64, Node<K>>, depth: Map<u64, nat>) -> bool {
    &&& depth.dom() == m.dom()
    &&& forall|p: u64| #[trigger] children(m, p).no_duplicates()
    &&& forall|p: u64, c: NodeId| #[trigger] edge(m, p, c, depth)
}

proof fn insert_unique(s: Seq<NodeId>, i: int, id: NodeId)
    requires 0 <= i <= s.len(), !s.contains(id), s.no_duplicates(),
    ensures
        s.insert(i, id).no_duplicates(),
        forall|c: NodeId| #[trigger] s.insert(i, id).contains(c) == (s.contains(c) || c == id),
{
    let t = s.insert(i, id);
    assert forall|a: int, b: int| 0 <= a < b < t.len()
        implies #[trigger] t[a] != #[trigger] t[b] by {
        if a != i { assert(s.contains(t[a])) by {
            let j = if a < i { a } else { a - 1 };
            assert(s[j] == t[a]);
        } }
        if b != i { assert(s.contains(t[b])) by {
            let j = if b < i { b } else { b - 1 };
            assert(s[j] == t[b]);
        } }
    }
    assert forall|c: NodeId| #[trigger] t.contains(c) == (s.contains(c) || c == id) by {
        if t.contains(c) {
            let j = choose|j: int| 0 <= j < t.len() && t[j] == c;
            if j != i { assert(s[if j < i { j } else { j - 1 }] == c); }
        }
        if s.contains(c) {
            let j = choose|j: int| 0 <= j < s.len() && s[j] == c;
            assert(t[if j < i { j } else { j + 1 }] == c);
        }
        assert(t[i] == id);
    }
}

spec fn roots_match<K>(m: Map<u64, Node<K>>, roots: Seq<NodeId>) -> bool {
    &&& roots.no_duplicates()
    &&& forall|id: NodeId| #[trigger] roots.contains(id) ==
        (m.contains_key(id.0) && m[id.0].parent.is_none())
}

fn empty_forest<K>() -> (r: (Store<Node<K>>, Vec<NodeId>))
    ensures
        r.0.indexed(), forest(r.0.nodes@, Map::empty()),
        roots_match(r.0.nodes@, r.1@),
{
    (crate::store::empty(), Vec::new())
}

fn insert_child<K>(
    arena: &mut Store<Node<K>>, parent: NodeId, index: usize, kind: K,
    Ghost(depth): Ghost<Map<u64, nat>>, Ghost(roots): Ghost<Seq<NodeId>>,
) -> (r: NodeId)
    requires
        old(arena).indexed(), old(arena).next_id < u64::MAX,
        old(arena).nodes@.contains_key(parent.0),
        index <= old(arena).nodes@[parent.0].children@.len(),
        forest(old(arena).nodes@, depth), roots_match(old(arena).nodes@, roots),
    ensures
        final(arena).indexed(), roots_match(final(arena).nodes@, roots),
        forest(final(arena).nodes@, depth.insert(r.0, depth[parent.0] + 1)),
{
    let ghost m = arena.nodes@;
    let id = arena.allocate_child(parent, index, kind);
    proof {
        let n = arena.nodes@;
        let d = depth.insert(id.0, depth[parent.0] + 1);
        assert(edge(m, parent.0, id, depth));
        insert_unique(children(m, parent.0), index as int, id);
        assert(d.dom() =~= n.dom());
        assert forall|p: u64| #[trigger] children(n, p).no_duplicates() by {
            if p == id.0 {
                assert(children(n, p).len() == 0);
            } else if p == parent.0 {
                assert(children(n, p) == children(m, p).insert(index as int, id));
            } else {
                assert(children(n, p) == children(m, p));
                assert(children(m, p).no_duplicates());
            }
        }
        assert forall|p: u64, c: NodeId| #[trigger] edge(n, p, c, d) by {
            assert(edge(m, p, c, depth));
            if p == parent.0 {
                assert(children(n, p).contains(c) == (children(m, p).contains(c) || c == id));
            } else if p == id.0 {
                assert(!children(n, p).contains(c));
            } else {
                assert(children(n, p) == children(m, p));
            }
        }
    }
    id
}
}

verus! {
fn insert_root<K>(
    arena: &mut Store<Node<K>>, roots: &mut Vec<NodeId>, index: usize, kind: K,
    Ghost(depth): Ghost<Map<u64, nat>>,
) -> (r: NodeId)
    requires
        old(arena).indexed(), old(arena).next_id < u64::MAX,
        index <= old(roots)@.len(),
        forest(old(arena).nodes@, depth), roots_match(old(arena).nodes@, old(roots)@),
    ensures
        final(arena).indexed(), roots_match(final(arena).nodes@, final(roots)@),
        forest(final(arena).nodes@, depth.insert(r.0, 0)),
{
    let ghost m = arena.nodes@;
    let ghost prior = roots@;
    let id = arena.allocate_root(roots, index, kind);
    proof {
        let n = arena.nodes@;
        let d = depth.insert(id.0, 0);
        insert_unique(prior, index as int, id);
        assert(d.dom() =~= n.dom());
        assert forall|p: u64| #[trigger] children(n, p).no_duplicates() by {
            if p == id.0 {
                assert(children(n, p).len() == 0);
            } else {
                assert(children(n, p) == children(m, p));
                assert(children(m, p).no_duplicates());
            }
        }
        assert forall|p: u64, c: NodeId| #[trigger] edge(n, p, c, d) by {
            assert(edge(m, p, c, depth));
            if p == id.0 {
                assert(!children(n, p).contains(c));
            } else {
                assert(children(n, p) == children(m, p));
            }
        }
    }
    id
}
}
