use crate::{NodeId, node::Node, store::Store};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn children<K>(m: Map<u64, Node<K>>, p: u64) -> Seq<NodeId> {
    if m.contains_key(p) { m[p].children@ } else { Seq::empty() }
}

pub(crate) open spec fn edge<K>(m: Map<u64, Node<K>>, p: u64, c: NodeId, depth: Map<u64, nat>) -> bool {
    &&& children(m, p).contains(c) ==
        (m.contains_key(c.0) && m[c.0].parent == Some(NodeId(p)))
    &&& children(m, p).contains(c) ==> m.contains_key(p) && m.contains_key(c.0)
        && depth[p] < depth[c.0]
}

// Depth is a ghost ranking of parent edges, independent of allocation order.
pub(crate) open spec fn forest<K>(m: Map<u64, Node<K>>, depth: Map<u64, nat>) -> bool {
    &&& depth.dom() == m.dom()
    &&& forall|p: u64| #[trigger] children(m, p).no_duplicates()
    &&& forall|p: u64, c: NodeId| #[trigger] edge(m, p, c, depth)
}

pub(crate) proof fn insert_unique(s: Seq<NodeId>, i: int, id: NodeId)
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

pub(crate) open spec fn roots_match<K>(m: Map<u64, Node<K>>, roots: Seq<NodeId>) -> bool {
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

proof fn preserve_child<K>(
    m: Map<u64, Node<K>>, n: Map<u64, Node<K>>, depth: Map<u64, nat>,
    roots: Seq<NodeId>, parent: NodeId, index: int, id: NodeId,
)
    requires
        forest(m, depth), roots_match(m, roots),
        !m.contains_key(id.0), n[id.0].children@.len() == 0,
        m.contains_key(parent.0), 0 <= index <= m[parent.0].children@.len(),
        n == m.insert(id.0, n[id.0]).insert(parent.0, n[parent.0]),
        n[id.0].parent == Some(parent),
        n[parent.0].parent == m[parent.0].parent,
        n[parent.0].children@ == m[parent.0].children@.insert(index, id),
    ensures
        roots_match(n, roots),
        forest(n, depth.insert(id.0, depth[parent.0] + 1)),
{
    let d = depth.insert(id.0, depth[parent.0] + 1);
    assert(edge(m, parent.0, id, depth));
    insert_unique(children(m, parent.0), index, id);
    assert(d.dom() =~= n.dom());
    assert forall|p: u64| #[trigger] children(n, p).no_duplicates() by {
        if p == id.0 {
            assert(children(n, p).len() == 0);
        } else if p == parent.0 {
            assert(children(n, p) == children(m, p).insert(index, id));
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
        preserve_child(m, arena.nodes@, depth, roots, parent, index as int, id);
    }
    id
}
}

verus! {
proof fn preserve_root<K>(
    m: Map<u64, Node<K>>, n: Map<u64, Node<K>>, depth: Map<u64, nat>,
    prior: Seq<NodeId>, index: int, id: NodeId,
)
    requires
        forest(m, depth), roots_match(m, prior),
        !m.contains_key(id.0), n[id.0].children@.len() == 0,
        0 <= index <= prior.len(),
        n == m.insert(id.0, n[id.0]), n[id.0].parent == None,
    ensures
        roots_match(n, prior.insert(index, id)),
        forest(n, depth.insert(id.0, 0)),
{
    let d = depth.insert(id.0, 0);
    insert_unique(prior, index, id);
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
        preserve_root(m, arena.nodes@, depth, prior, index as int, id);
    }
    id
}
}

verus! {
fn insert_supplied<K>(
    arena: &mut Store<Node<K>>, roots: &mut Vec<NodeId>,
    id: NodeId, parent: Option<NodeId>, index: usize, kind: K,
    Ghost(depth): Ghost<Map<u64, nat>>,
) -> (accepted: bool)
    requires
        old(arena).indexed(), id.0 < u64::MAX,
        forest(old(arena).nodes@, depth), roots_match(old(arena).nodes@, old(roots)@),
        match parent {
            None => index <= old(roots)@.len(),
            Some(p) => old(arena).nodes@.contains_key(p.0)
                && index <= old(arena).nodes@[p.0].children@.len(),
        },
    ensures
        accepted == (id.0 <= old(arena).next_id && !old(arena).nodes@.contains_key(id.0)),
        final(arena).indexed(), roots_match(final(arena).nodes@, final(roots)@),
        forest(final(arena).nodes@, if accepted {
            depth.insert(id.0, match parent { None => 0, Some(p) => depth[p.0] + 1 })
        } else { depth }),
        !accepted ==> final(arena).nodes@ == old(arena).nodes@
            && final(arena).next_id == old(arena).next_id && final(roots)@ == old(roots)@,
{
    let ghost m = arena.nodes@;
    let ghost prior = roots@;
    let accepted = arena.insert_with_supplied_id(roots, id, parent, index, kind);
    proof {
        if accepted {
            match parent {
                None => preserve_root(m, arena.nodes@, depth, prior, index as int, id),
                Some(p) => preserve_child(m, arena.nodes@, depth, prior, p, index as int, id),
            }
        }
    }
    accepted
}
}

verus! {
fn append_copy<K>(
    arena: &mut Store<Node<K>>, roots: &mut Vec<NodeId>, parent: Option<NodeId>, kind: K,
    Ghost(depth): Ghost<Map<u64, nat>>,
) -> (id: NodeId)
    requires
        old(arena).indexed(), old(arena).next_id < u64::MAX,
        forest(old(arena).nodes@, depth), roots_match(old(arena).nodes@, old(roots)@),
        parent.is_some() ==> old(arena).nodes@.contains_key(parent.unwrap().0),
    ensures
        final(arena).indexed(), roots_match(final(arena).nodes@, final(roots)@),
        forest(final(arena).nodes@, depth.insert(id.0,
            match parent { None => 0, Some(p) => depth[p.0] + 1 })),
{
    let ghost m = arena.nodes@;
    let ghost prior = roots@;
    let id = arena.append_copy(roots, parent, kind);
    proof {
        match parent {
            None => {
                assert(prior.push(id) =~= prior.insert(prior.len() as int, id));
                preserve_root(m, arena.nodes@, depth, prior, prior.len() as int, id);
            },
            Some(p) => {
                let siblings = m[p.0].children@;
                assert(siblings.push(id) =~= siblings.insert(siblings.len() as int, id));
                preserve_child(m, arena.nodes@, depth, prior, p, siblings.len() as int, id);
            },
        }
    }
    id
}
}

verus! {
// Every live node is removed exactly when it is the target or its parent
// was removed. The strictly increasing rank makes this characterization unique.
pub(crate) open spec fn subtree_cut<K>(m: Map<u64, Node<K>>, n: Map<u64, Node<K>>, root: NodeId) -> bool {
    &&& n.dom().subset_of(m.dom())
    &&& forall|k: u64| m.contains_key(k) ==> (!#[trigger] n.contains_key(k) ==
        (k == root.0 || (m[k].parent.is_some() && !n.contains_key(m[k].parent.unwrap().0))))
    &&& forall|k: u64| n.contains_key(k) && m[root.0].parent != Some(NodeId(k))
        ==> #[trigger] n[k] == m[k]
}
}

verus! {
// An independent membership test follows the original parent chain.
spec fn under<K>(m: Map<u64, Node<K>>, root: NodeId, node: NodeId, fuel: nat) -> bool
    decreases fuel,
{
    node == root || (fuel > 0 && m.contains_key(node.0) && m[node.0].parent.is_some()
        && under(m, root, m[node.0].parent.unwrap(), (fuel - 1) as nat))
}

proof fn exact_cut<K>(
    m: Map<u64, Node<K>>, n: Map<u64, Node<K>>, depth: Map<u64, nat>,
    root: NodeId, node: NodeId, fuel: nat,
)
    requires
        forest(m, depth), subtree_cut(m, n, root),
        m.contains_key(node.0), fuel >= depth[node.0],
    ensures
        !n.contains_key(node.0) == under(m, root, node, fuel),
        !n.contains_key(node.0) ==> m.contains_key(root.0) && depth[root.0] <= depth[node.0],
    decreases fuel,
{
    if node != root && m[node.0].parent.is_some() {
        let parent = m[node.0].parent.unwrap();
        assert(edge(m, parent.0, node, depth));
        exact_cut(m, n, depth, root, parent, (fuel - 1) as nat);
    }
}

fn remove_exact<K>(
    arena: &mut Store<Node<K>>, roots: &mut Vec<NodeId>, root: NodeId,
    Ghost(depth): Ghost<Map<u64, nat>>,
) -> (removed: bool)
    requires
        old(arena).indexed(), forest(old(arena).nodes@, depth),
        roots_match(old(arena).nodes@, old(roots)@),
    ensures
        removed == old(arena).nodes@.contains_key(root.0),
        forall|k: u64| old(arena).nodes@.contains_key(k) ==>
            (!#[trigger] final(arena).nodes@.contains_key(k) ==
                under(old(arena).nodes@, root, NodeId(k), depth[k])),
        removed && old(arena).nodes@[root.0].parent.is_some() ==>
            final(arena).nodes@.contains_key(old(arena).nodes@[root.0].parent.unwrap().0),
{
    let ghost m = arena.nodes@;
    let removed = crate::prune::remove_subtree(arena, roots, root);
    proof {
        let n = arena.nodes@;
        if removed {
            assert forall|k: u64| m.contains_key(k) implies
                (!#[trigger] n.contains_key(k) == under(m, root, NodeId(k), depth[k])) by {
                exact_cut(m, n, depth, root, NodeId(k), depth[k]);
            }
            if let Some(parent) = m[root.0].parent {
                assert(edge(m, parent.0, root, depth));
                exact_cut(m, n, depth, root, parent, depth[parent.0]);
            }
        } else {
            assert forall|k: u64| #[trigger] m.contains_key(k) implies !under(m, root, NodeId(k), depth[k]) by {
                missing_root(m, depth, root, NodeId(k), depth[k]);
            }
        }
    }
    removed
}
}

verus! {
proof fn missing_root<K>(
    m: Map<u64, Node<K>>, depth: Map<u64, nat>, root: NodeId, node: NodeId, fuel: nat,
)
    requires forest(m, depth), !m.contains_key(root.0), m.contains_key(node.0),
    ensures !under(m, root, node, fuel),
    decreases fuel,
{
    if fuel > 0 && m[node.0].parent.is_some() {
        let p = m[node.0].parent.unwrap();
        assert(edge(m, p.0, node, depth));
        missing_root(m, depth, root, p, (fuel - 1) as nat);
    }
}
}

use crate::relocate::{moved, siblings, splice, spliced};

verus! {
proof fn stable_under<K>(
    m: Map<u64, Node<K>>, d: Map<u64, nat>, root: NodeId, x: NodeId, fuel: nat,
)
    requires forest(m, d), m.contains_key(x.0), fuel >= d[x.0],
    ensures under(m, root, x, fuel) == under(m, root, x, d[x.0]),
    decreases fuel,
{
    if x != root && m[x.0].parent.is_some() {
        let p = m[x.0].parent.unwrap();
        assert(edge(m, p.0, x, d));
        stable_under(m, d, root, p, (fuel - 1) as nat);
        stable_under(m, d, root, p, (d[x.0] - 1) as nat);
    }
}

// Shift the entire moved subtree by the same amount. This is a ranking,
// so moving a node closer to the root does not require decreasing its rank.
spec fn rerank<K>(
    m: Map<u64, Node<K>>, d: Map<u64, nat>, id: NodeId, to: Option<NodeId>,
) -> Map<u64, nat> {
    Map::new(m.dom(), |k: u64|
        if to.is_some() && under(m, id, NodeId(k), d[k]) {
            d[k] + d[to.unwrap().0] + 1
        } else { d[k] })
}

proof fn ranks<K>(
    m: Map<u64, Node<K>>, d: Map<u64, nat>, id: NodeId, to: Option<NodeId>,
    p: NodeId, c: NodeId,
)
    requires
        forest(m, d), m.contains_key(c.0), m.contains_key(p.0),
        to.is_some() ==> !under(m, id, to.unwrap(), d[to.unwrap().0]),
        Some(p) == if c == id { to } else { m[c.0].parent },
    ensures rerank(m, d, id, to)[p.0] < rerank(m, d, id, to)[c.0],
{
    if c != id {
        assert(edge(m, p.0, c, d));
        stable_under(m, d, id, p, (d[c.0] - 1) as nat);
    }
}

proof fn sibling_membership<K>(
    m: Map<u64, Node<K>>, roots: Seq<NodeId>, d: Map<u64, nat>, p: Option<NodeId>, c: NodeId,
)
    requires forest(m, d), roots_match(m, roots),
    ensures
        siblings(m, roots, p).no_duplicates(),
        siblings(m, roots, p).contains(c) == (m.contains_key(c.0) && m[c.0].parent == p),
{
    if let Some(x) = p {
        assert(edge(m, x.0, c, d));
        assert(children(m, x.0).no_duplicates());
    }
}

proof fn moved_list<K>(
    m: Map<u64, Node<K>>, roots: Seq<NodeId>, d: Map<u64, nat>,
    n: Map<u64, Node<K>>, result: Seq<NodeId>,
    id: NodeId, to: Option<NodeId>, index: usize, p: Option<NodeId>,
)
    requires
        forest(m, d), roots_match(m, roots),
        crate::relocate::ready(m, roots, id, to, index),
        moved(m, roots, n, result, id, to, index),
    ensures
        siblings(n, result, p).no_duplicates(),
        forall|c: NodeId| #[trigger] siblings(n, result, p).contains(c)
            == (n.contains_key(c.0) && n[c.0].parent == p),
{
    let from = m[id.0].parent;
    let before = siblings(m, roots, p);
    let after = siblings(n, result, p);
    assert(spliced(before, after, p, from, to, id, index));
    let mid = choose|mid: Seq<NodeId>| #[trigger] splice(before, mid, after, p, from, to, id, index);
    sibling_membership(m, roots, d, p, id);
    if p == to {
        if p == from {
            let i = choose|i: int| 0 <= i < before.len() && before[i] == id && mid == #[trigger] before.remove(i);
            before.remove_ensures(i);
        }
        insert_unique(mid, index as int, id);
    }
    assert forall|c: NodeId| #[trigger] after.contains(c)
        == (n.contains_key(c.0) && n[c.0].parent == p) by {
        sibling_membership(m, roots, d, p, c);
        if m.contains_key(c.0) {
            assert(n[c.0].parent == if c == id { to } else { m[c.0].parent });
        }
    }
}
}

verus! {
fn relocate<K>(
    arena: &mut Store<Node<K>>, roots: &mut Vec<NodeId>, id: NodeId,
    to: Option<NodeId>, index: usize, Ghost(d): Ghost<Map<u64, nat>>,
)
    requires
        old(arena).indexed(), forest(old(arena).nodes@, d),
        roots_match(old(arena).nodes@, old(roots)@),
        old(arena).nodes@.contains_key(id.0),
        to.is_some() ==> old(arena).nodes@.contains_key(to.unwrap().0)
            && !under(old(arena).nodes@, id, to.unwrap(), d[to.unwrap().0]),
        index + (if old(arena).nodes@[id.0].parent == to { 1int } else { 0int })
            <= siblings(old(arena).nodes@, old(roots)@, to).len(),
    ensures
        final(arena).indexed(), final(arena).next_id == old(arena).next_id,
        moved(old(arena).nodes@, old(roots)@, final(arena).nodes@, final(roots)@, id, to, index),
        roots_match(final(arena).nodes@, final(roots)@),
        forest(final(arena).nodes@, rerank(old(arena).nodes@, d, id, to)),
{
    let ghost m = arena.nodes@;
    let ghost prior = roots@;
    proof {
        let from = m[id.0].parent;
        sibling_membership(m, prior, d, from, id);
        if let Some(p) = from { assert(edge(m, p.0, id, d)); }
    }
    arena.relocate(roots, id, to, index);
    proof {
        let n = arena.nodes@;
        let result = roots@;
        let rank = rerank(m, d, id, to);
        assert(rank.dom() =~= n.dom());
        moved_list(m, prior, d, n, result, id, to, index, None);
        assert forall|p: u64| #[trigger] children(n, p).no_duplicates() by {
            moved_list(m, prior, d, n, result, id, to, index, Some(NodeId(p)));
        }
        assert forall|p: u64, c: NodeId| #[trigger] edge(n, p, c, rank) by {
            let parent = Some(NodeId(p));
            moved_list(m, prior, d, n, result, id, to, index, parent);
            assert(siblings(n, result, parent).contains(c) ==
                (n.contains_key(c.0) && n[c.0].parent == parent));
            if children(n, p).contains(c) {
                assert(n[c.0].parent == if c == id { to } else { m[c.0].parent });
                ranks(m, d, id, to, NodeId(p), c);
            }
        }
    }
}
}

verus! {
proof fn ancestor_rank<K>(
    m: Map<u64, Node<K>>, d: Map<u64, nat>, id: NodeId, x: NodeId, fuel: nat,
)
    requires forest(m, d), m.contains_key(x.0), under(m, id, x, fuel),
    ensures d[id.0] <= d[x.0],
    decreases fuel,
{
    if x != id {
        let p = m[x.0].parent.unwrap();
        assert(edge(m, p.0, x, d));
        ancestor_rank(m, d, id, p, (fuel - 1) as nat);
    }
}

// The final relocation in lift inserts after the old parent. Unwrapping
// a list item instead inserts immediately before that parent.
fn lift_child<K>(
    arena: &mut Store<Node<K>>, roots: &mut Vec<NodeId>, child: NodeId,
    after: bool, Ghost(d): Ghost<Map<u64, nat>>,
)
    requires
        old(arena).indexed(), forest(old(arena).nodes@, d),
        roots_match(old(arena).nodes@, old(roots)@),
        old(arena).nodes@.contains_key(child.0),
        old(arena).nodes@[child.0].parent.is_some(),
    ensures
        final(arena).indexed(), roots_match(final(arena).nodes@, final(roots)@),
        exists|rank: Map<u64, nat>| #[trigger] forest(final(arena).nodes@, rank),
        ({
            let m = old(arena).nodes@;
            let p = m[child.0].parent.unwrap();
            &&& final(arena).nodes@[child.0].parent == m[p.0].parent
            &&& siblings(final(arena).nodes@, final(roots)@, m[p.0].parent)
                == siblings(m, old(roots)@, m[p.0].parent).insert(
                    siblings(m, old(roots)@, m[p.0].parent).index_of_first(p).unwrap()
                        + (if after { 1int } else { 0int }), child)
        }),
{
    let ghost m = arena.nodes@;
    let ghost prior = roots@;
    let parent = arena.get(child).unwrap().parent.unwrap();
    proof { assert(edge(m, parent.0, child, d)); }
    let to = arena.get(parent).unwrap().parent;
    proof {
        if let Some(g) = to {
            assert(edge(m, g.0, parent, d));
            if under(m, child, g, d[g.0]) {
                ancestor_rank(m, d, child, g, d[g.0]);
            }
        }
        assert(to != Some(parent));
    }
    proof { sibling_membership(m, prior, d, to, parent); }
    let parent_index = arena.index_of(roots.as_slice(), parent);
    let index = if after { parent_index + 1 } else { parent_index };
    relocate(arena, roots, child, to, index, Ghost(d));
    proof {
        let n = arena.nodes@;
        assert(forest(n, rerank(m, d, child, to)));
        let before = siblings(m, prior, to);
        let result = siblings(n, roots@, to);
        assert(spliced(before, result, to, Some(parent), to, child, index));
    }
}
}

verus! {
// Structural step after nested_list has selected or created a destination
// under a sibling. The two subtrees may have different ranks.
fn indent_into_sibling<K>(
    arena: &mut Store<Node<K>>, roots: &mut Vec<NodeId>, item: NodeId, nested: NodeId,
    Ghost(d): Ghost<Map<u64, nat>>,
)
    requires
        old(arena).indexed(), forest(old(arena).nodes@, d),
        roots_match(old(arena).nodes@, old(roots)@),
        old(arena).nodes@.contains_key(item.0), old(arena).nodes@.contains_key(nested.0),
        ({
            let m = old(arena).nodes@;
            let sibling = m[nested.0].parent;
            &&& sibling.is_some()
            &&& sibling.unwrap() != item
            &&& m[item.0].parent.is_some()
            &&& m[sibling.unwrap().0].parent == m[item.0].parent
        }),
    ensures
        final(arena).indexed(), roots_match(final(arena).nodes@, final(roots)@),
        forest(final(arena).nodes@, rerank(old(arena).nodes@, d, item, Some(nested))),
        final(arena).nodes@[item.0].parent == Some(nested),
        final(arena).nodes@[nested.0].children@ ==
            old(arena).nodes@[nested.0].children@.push(item),
{
    let ghost m = arena.nodes@;
    let ghost prior = roots@;
    proof {
        let sibling = m[nested.0].parent.unwrap();
        let list = m[item.0].parent.unwrap();
        assert(edge(m, sibling.0, nested, d));
        assert(edge(m, list.0, sibling, d));
        assert(edge(m, list.0, item, d));
        assert(nested != item) by {
            if nested == item { assert(sibling == list); }
        }
        if under(m, item, nested, d[nested.0]) {
            let f = (d[nested.0] - 1) as nat;
            assert(under(m, item, sibling, f));
            assert(under(m, item, list, (f - 1) as nat));
            ancestor_rank(m, d, item, list, (f - 1) as nat);
        }
    }
    let index = arena.get(nested).unwrap().children.len();
    relocate(arena, roots, item, Some(nested), index, Ghost(d));
    proof {
        let n = arena.nodes@;
        let before = siblings(m, prior, Some(nested));
        let result = siblings(n, roots@, Some(nested));
        assert(spliced(before, result, Some(nested), m[item.0].parent, Some(nested), item, index));
        assert(before.insert(index as int, item) =~= before.push(item));
    }
}

// Structural step after the suffix transfers in outdent_item. The item
// leaves its list and follows the containing item in the outer list.
fn outdent_after_container<K>(
    arena: &mut Store<Node<K>>, roots: &mut Vec<NodeId>, item: NodeId,
    container: NodeId, outer: NodeId, Ghost(d): Ghost<Map<u64, nat>>,
)
    requires
        old(arena).indexed(), forest(old(arena).nodes@, d),
        roots_match(old(arena).nodes@, old(roots)@),
        old(arena).nodes@.contains_key(item.0),
        ({
            let m = old(arena).nodes@;
            &&& m[item.0].parent.is_some()
            &&& m[m[item.0].parent.unwrap().0].parent == Some(container)
            &&& m[container.0].parent == Some(outer)
        }),
    ensures
        final(arena).indexed(), roots_match(final(arena).nodes@, final(roots)@),
        forest(final(arena).nodes@, rerank(old(arena).nodes@, d, item, Some(outer))),
        final(arena).nodes@[item.0].parent == Some(outer),
        ({
            let before = old(arena).nodes@[outer.0].children@;
            final(arena).nodes@[outer.0].children@ ==
                before.insert(before.index_of_first(container).unwrap() + 1, item)
        }),
{
    let ghost m = arena.nodes@;
    let ghost prior = roots@;
    proof {
        let list = m[item.0].parent.unwrap();
        assert(edge(m, list.0, item, d));
        assert(edge(m, container.0, list, d));
        assert(edge(m, outer.0, container, d));
        if under(m, item, outer, d[outer.0]) {
            ancestor_rank(m, d, item, outer, d[outer.0]);
        }
        sibling_membership(m, prior, d, Some(outer), container);
    }
    let index = arena.index_of(roots.as_slice(), container) + 1;
    relocate(arena, roots, item, Some(outer), index, Ghost(d));
    proof {
        let n = arena.nodes@;
        assert(spliced(siblings(m, prior, Some(outer)), siblings(n, roots@, Some(outer)),
            Some(outer), m[item.0].parent, Some(outer), item, index));
    }
}
}
