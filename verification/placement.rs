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
