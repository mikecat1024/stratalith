use crate::{NodeId, NodeKind, node::Node, Document, forest::{forest, edge},
    placement::{inside_link, placement}, kind::{block_kind, accepts_child}};
use vstd::prelude::*;

verus! {
type Tree = Map<u64, Node<NodeKind>>;
type Rank = Map<u64, nat>;

pub(crate) open spec fn allowed(m: Tree, d: Rank, parent: Option<NodeId>, kind: NodeKind) -> bool {
    match parent {
        None => block_kind(kind) && !(kind is ListItem),
        Some(p) => m.contains_key(p.0) && accepts_child(m[p.0].kind, kind)
            && (!(kind is Link) || !inside_link(m, d, p)),
    }
}

// Quantify over rankings so the property does not depend on which
// decreasing measure the insertion or removal proof chose.
pub(crate) open spec fn valid(m: Tree) -> bool {
    forall|d: Rank, k: u64| #[trigger] forest(m, d) && #[trigger] m.contains_key(k) ==>
        allowed(m, d, m[k].parent, m[k].kind)
}

pub(crate) open spec fn retained(small: Tree, large: Tree) -> bool {
    forall|k: u64| #[trigger] small.contains_key(k) ==> large.contains_key(k)
        && small[k].parent == large[k].parent && small[k].kind == large[k].kind
}

proof fn context(small: Tree, large: Tree, d: Rank, e: Rank, id: NodeId)
    requires forest(small, d), forest(large, e), retained(small, large), small.contains_key(id.0),
    ensures inside_link(small, d, id) == inside_link(large, e, id),
    decreases d[id.0],
{
    if let Some(p) = small[id.0].parent {
        assert(edge(small, p.0, id, d));
        assert(edge(large, p.0, id, e));
        context(small, large, d, e, p);
    }
}

proof fn unchanged(small: Tree, large: Tree, d: Rank, e: Rank, parent: Option<NodeId>, kind: NodeKind)
    requires forest(small, d), forest(large, e), retained(small, large),
        parent.is_some() ==> small.contains_key(parent.unwrap().0),
    ensures allowed(small, d, parent, kind) == allowed(large, e, parent, kind),
{
    if let Some(p) = parent { context(small, large, d, e, p); }
}

pub(crate) proof fn after_insertion(doc: Document, n: Tree, d: Rank, id: NodeId, index: usize)
    requires
        forest(doc.arena.nodes@, d), valid(doc.arena.nodes@), retained(doc.arena.nodes@, n),
        n.contains_key(id.0),
        forall|k: u64| #[trigger] n.contains_key(k) && k != id.0 ==> doc.arena.nodes@.contains_key(k),
        placement(doc, d, n[id.0].parent, index, n[id.0].kind).is_ok(),
    ensures valid(n),
{
    let m = doc.arena.nodes@;
    assert(allowed(m, d, n[id.0].parent, n[id.0].kind));
    assert forall|e: Rank, k: u64| #[trigger] forest(n, e) && #[trigger] n.contains_key(k) implies
        allowed(n, e, n[k].parent, n[k].kind) by {
        if k != id.0 {
            assert(m.contains_key(k));
            assert(allowed(m, d, m[k].parent, m[k].kind));
        }
        assert(allowed(m, d, n[k].parent, n[k].kind));
        unchanged(m, n, d, e, n[k].parent, n[k].kind);
    }
}

pub(crate) proof fn after_removal(m: Tree, n: Tree, d: Rank)
    requires forest(m, d), valid(m), retained(n, m),
    ensures valid(n),
{
    assert forall|e: Rank, k: u64| #[trigger] forest(n, e) && #[trigger] n.contains_key(k) implies
        allowed(n, e, n[k].parent, n[k].kind) by {
        if let Some(p) = n[k].parent { assert(edge(n, p.0, NodeId(k), e)); }
        assert(allowed(m, d, m[k].parent, m[k].kind));
        unchanged(n, m, e, d, n[k].parent, n[k].kind);
    }
}
}

verus! {
pub(crate) open spec fn linked(m: Tree, d: Rank, parent: Option<NodeId>) -> bool {
    parent.is_some() && inside_link(m, d, parent.unwrap())
}

// Formatting can carry a link below it. Moving into a link is safe if
// the same restriction already applied, or the moved node resets it.
pub(crate) open spec fn compatible(m: Tree, d: Rank, id: NodeId, to: Option<NodeId>) -> bool {
    let node = m[id.0];
    &&& allowed(m, d, to, node.kind)
    &&& (node.kind is Strong || node.kind is Emphasis) && linked(m, d, to)
        ==> linked(m, d, node.parent)
}

spec fn reparented(m: Tree, n: Tree, d: Rank) -> bool {
    &&& n.dom() == m.dom()
    &&& forall|k: u64| m.contains_key(k) ==> {
        &&& #[trigger] n[k].kind == m[k].kind
        &&& n[k].parent != m[k].parent ==> compatible(m, d, NodeId(k), n[k].parent)
    }
}

// Walk the new parent chain. A link context may disappear but cannot
// newly constrain children of a surviving container.
proof fn link_context(m: Tree, n: Tree, d: Rank, e: Rank, id: NodeId)
    requires forest(m, d), forest(n, e), valid(m), reparented(m, n, d), n.contains_key(id.0),
        crate::kind::children_of(n[id.0].kind).is_some(),
    ensures inside_link(n, e, id) ==> inside_link(m, d, id),
    decreases e[id.0],
{
    let k = n[id.0].kind;
    assert(k == m[id.0].kind);
    if (k is Strong || k is Emphasis) && inside_link(n, e, id) {
        let p = n[id.0].parent.unwrap();
        assert(edge(n, p.0, id, e));
        assert(n[p.0].kind == m[p.0].kind);
        if n[id.0].parent != m[id.0].parent {
            assert(compatible(m, d, id, Some(p)));
        } else {
            assert(allowed(m, d, m[id.0].parent, k));
        }
        assert(accepts_child(m[p.0].kind, k));
        link_context(m, n, d, e, p);
        assert(inside_link(m, d, p));
        assert(linked(m, d, m[id.0].parent));
        let old = m[id.0].parent.unwrap();
        assert(edge(m, old.0, id, d));
    }
}
}

verus! {
proof fn after_move(m: Tree, n: Tree, d: Rank)
    requires forest(m, d), valid(m), reparented(m, n, d),
    ensures valid(n),
{
    assert forall|e: Rank, k: u64| #[trigger] forest(n, e) && #[trigger] n.contains_key(k) implies
        allowed(n, e, n[k].parent, n[k].kind) by {
        assert(m.contains_key(k));
        assert(n[k].kind == m[k].kind);
        if n[k].parent == m[k].parent {
            assert(allowed(m, d, m[k].parent, m[k].kind));
        } else {
            assert(compatible(m, d, NodeId(k), n[k].parent));
        }
        assert(allowed(m, d, n[k].parent, n[k].kind));
        if let Some(p) = n[k].parent {
            assert(n[p.0].kind == m[p.0].kind);
            link_context(m, n, d, e, p);
        }
    }
}

fn relocate(
    doc: &mut Document, id: NodeId, to: Option<NodeId>, index: usize, Ghost(d): Ghost<Rank>,
)
    requires
        old(doc).arena.indexed(), forest(old(doc).arena.nodes@, d),
        crate::forest::roots_match(old(doc).arena.nodes@, old(doc).blocks@),
        old(doc).arena.nodes@.contains_key(id.0), valid(old(doc).arena.nodes@),
        compatible(old(doc).arena.nodes@, d, id, to),
        to.is_some() ==> !crate::forest::under(old(doc).arena.nodes@, id, to.unwrap(), d[to.unwrap().0]),
        index + (if old(doc).arena.nodes@[id.0].parent == to { 1int } else { 0int })
            <= crate::relocate::siblings(old(doc).arena.nodes@, old(doc).blocks@, to).len(),
    ensures
        final(doc).arena.indexed(), valid(final(doc).arena.nodes@),
        crate::forest::roots_match(final(doc).arena.nodes@, final(doc).blocks@),
        exists|e: Rank| #[trigger] forest(final(doc).arena.nodes@, e),
        crate::relocate::moved(old(doc).arena.nodes@, old(doc).blocks@,
            final(doc).arena.nodes@, final(doc).blocks@, id, to, index),
{
    let ghost m = doc.arena.nodes@;
    crate::forest::relocate(&mut doc.arena, &mut doc.blocks, id, to, index, Ghost(d));
    proof {
        let n = doc.arena.nodes@;
        relocated(m, old(doc).blocks@, n, doc.blocks@, d, id, to, index);
    }
}

pub(crate) proof fn relocated(
    m: Tree, prior: Seq<NodeId>, n: Tree, result: Seq<NodeId>, d: Rank,
    id: NodeId, to: Option<NodeId>, index: usize,
)
    requires forest(m, d), valid(m), compatible(m, d, id, to),
        crate::relocate::moved(m, prior, n, result, id, to, index),
    ensures valid(n),
{
    assert forall|k: u64| m.contains_key(k) implies {
        &&& #[trigger] n[k].kind == m[k].kind
        &&& n[k].parent != m[k].parent ==> compatible(m, d, NodeId(k), n[k].parent)
    } by {
        assert(n[k].parent == if k == id.0 { to } else { m[k].parent });
    }
    after_move(m, n, d);
}
}

verus! {
fn move_suffix(
    doc: &mut Document, from: NodeId, index: usize, to: NodeId, Ghost(d): Ghost<Rank>,
)
    requires
        old(doc).arena.indexed(), forest(old(doc).arena.nodes@, d),
        crate::forest::roots_match(old(doc).arena.nodes@, old(doc).blocks@),
        valid(old(doc).arena.nodes@), from != to,
        old(doc).arena.nodes@.contains_key(from.0), old(doc).arena.nodes@.contains_key(to.0),
        index <= old(doc).arena.nodes@[from.0].children@.len(),
        ({
            let m = old(doc).arena.nodes@;
            let tail = m[from.0].children@.skip(index as int);
            &&& !crate::forest::in_tail(m, d, tail, to)
            &&& forall|c: NodeId| #[trigger] tail.contains(c) ==> compatible(m, d, c, Some(to))
        }),
    ensures
        final(doc).arena.indexed(), valid(final(doc).arena.nodes@),
        crate::forest::roots_match(final(doc).arena.nodes@, final(doc).blocks@),
        exists|e: Rank| #[trigger] forest(final(doc).arena.nodes@, e),
        crate::suffix::transferred(old(doc).arena.nodes@, final(doc).arena.nodes@, from, index, to),
{
    let ghost m = doc.arena.nodes@;
    proof {
        assert forall|c: NodeId| #[trigger] m[from.0].children@.contains(c)
            implies m.contains_key(c.0) by { assert(edge(m, from.0, c, d)); }
    }
    doc.arena.move_suffix(from, index, to);
    proof {
        let n = doc.arena.nodes@;
        let tail = m[from.0].children@.skip(index as int);
        crate::forest::transfer_preserves(m, n, from, index, to, d, doc.blocks@);
        assert forall|k: u64| m.contains_key(k) implies {
            &&& #[trigger] n[k].kind == m[k].kind
            &&& n[k].parent != m[k].parent ==> compatible(m, d, NodeId(k), n[k].parent)
        } by {
            assert(n[k].parent == if tail.contains(NodeId(k)) { Some(to) } else { m[k].parent });
        }
        after_move(m, n, d);
    }
}
}

verus! {
proof fn written_context(m: Tree, n: Tree, d: Rank, e: Rank, id: NodeId, target: NodeId, value: String)
    requires
        forest(m, d), forest(n, e), m.contains_key(id.0), m.contains_key(target.0),
        n == m.insert(target.0, crate::text::written(m[target.0], value)),
    ensures inside_link(m, d, id) == inside_link(n, e, id),
    decreases d[id.0],
{
    assert(n.contains_key(id.0));
    if let Some(p) = m[id.0].parent {
        assert(edge(m, p.0, id, d));
        assert(edge(n, p.0, id, e));
        written_context(m, n, d, e, p, target, value);
    }
}

pub(crate) proof fn after_write(m: Tree, n: Tree, d: Rank, target: NodeId, value: String)
    requires
        forest(m, d), valid(m), m.contains_key(target.0),
        n == m.insert(target.0, crate::text::written(m[target.0], value)),
    ensures valid(n),
{
    assert forall|e: Rank, k: u64| #[trigger] forest(n, e) && #[trigger] n.contains_key(k) implies
        allowed(n, e, n[k].parent, n[k].kind) by {
        assert(m.contains_key(k));
        assert(allowed(m, d, m[k].parent, m[k].kind));
        if let Some(p) = m[k].parent {
            written_context(m, n, d, e, p, target, value);
            assert(accepts_child(n[p.0].kind, n[k].kind));
        }
    }
}
}
