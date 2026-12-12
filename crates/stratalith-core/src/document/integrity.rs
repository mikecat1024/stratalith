// A rank witness makes cycles impossible without bounding tree depth.
// Each node must belong to precisely the sibling list named by its parent.
use super::*;

verus! {
type Ranks = Map<NodeId, nat>;

spec fn siblings(d: Document, parent: Option<NodeId>) -> Seq<NodeId> {
    match parent {
        None => d.blocks@,
        Some(p) => if d.arena.lookup(p).is_some() {
            d.arena.lookup(p).unwrap().children@
        } else { Seq::empty() },
    }
}

spec fn attached(d: Document, ranks: Ranks, id: NodeId) -> bool {
    let n = d.arena.lookup(id).unwrap();
    &&& n.id == id
    &&& ranks.contains_key(id)
    &&& ranks[id] < d.arena.count()
    &&& siblings(d, n.parent).contains(id)
    &&& match n.parent {
        None => matches!(n.kind, NodeKind::Block(_)) && !matches!(n.kind, NodeKind::Block(BlockKind::ListItem)),
        Some(p) => {
            &&& d.arena.lookup(p).is_some()
            &&& ranks.contains_key(p)
            &&& ranks[p] < ranks[id]
            &&& crate::kind::permits(d.arena.lookup(p).unwrap().kind, n.kind)
        }
    }
}

spec fn linked(d: Document, parent: Option<NodeId>) -> bool {
    let ids = siblings(d, parent);
    &&& ids.no_duplicates()
    &&& forall|k: NodeId| #[trigger] ids.contains(k) ==>
        d.arena.lookup(k).is_some() && d.arena.lookup(k).unwrap().parent == parent
}

spec fn tree(d: Document, ranks: Ranks) -> bool {
    &&& forall|id: NodeId| #[trigger] d.arena.lookup(id) != None ==> attached(d, ranks, id)
    &&& forall|p: Option<NodeId>| #[trigger] linked(d, p)
}

proof fn insert_members(xs: Seq<NodeId>, i: int, id: NodeId)
    requires 0 <= i <= xs.len(), xs.no_duplicates(), !xs.contains(id),
    ensures
        xs.insert(i, id).no_duplicates(),
        forall|k: NodeId| #[trigger] xs.insert(i, id).contains(k) == (xs.contains(k) || k == id),
{
    let ys = xs.insert(i, id);
    assert forall|j: int, k: int| 0 <= j < k < ys.len() implies ys[j] != ys[k] by {
        if j != i && k != i {
            let x = if j < i { j } else { j-1 };
            let y = if k < i { k } else { k-1 };
            assert(xs[x] != xs[y]);
        } else {
            let x = if j == i { k-1 } else { j };
            assert(xs[x] != id);
        }
    }
    assert forall|k: NodeId| #[trigger] ys.contains(k) == (xs.contains(k) || k == id) by {
        if ys.contains(k) {
            let j = choose|j: int| 0 <= j < ys.len() && ys[j] == k;
            if j != i { assert(xs[if j < i { j } else { j-1 }] == k); }
        }
        if xs.contains(k) {
            let j = choose|j: int| 0 <= j < xs.len() && xs[j] == k;
            assert(ys[if j < i { j } else { j+1 }] == k);
        }
        assert(ys[i] == id);
    }
}

proof fn preserve(d: Document, t: Document, ranks: Ranks, parent: Option<NodeId>,
                  index: usize, id: NodeId, kind: NodeKind)
    requires
        tree(d, ranks),
        fresh(d, t, id, parent, kind),
        index <= siblings(d, parent).len(),
        siblings(t, parent) == siblings(d, parent).insert(index as int, id),
        match parent {
            None => matches!(kind, NodeKind::Block(_)) && !matches!(kind, NodeKind::Block(BlockKind::ListItem)),
            Some(p) => {
                &&& d.arena.lookup(p).is_some()
                &&& t.arena.lookup(p).is_some()
                &&& t.arena.lookup(p).unwrap().id == d.arena.lookup(p).unwrap().id
                &&& t.arena.lookup(p).unwrap().kind == d.arena.lookup(p).unwrap().kind
                &&& t.arena.lookup(p).unwrap().parent == d.arena.lookup(p).unwrap().parent
                &&& crate::kind::permits(d.arena.lookup(p).unwrap().kind, kind)
                &&& t.blocks@ == d.blocks@
            },
        },
    ensures tree(t, ranks.insert(id, d.arena.count() as nat)),
{
    let updated = ranks.insert(id, d.arena.count() as nat);
    assert(linked(d, parent));
    let old = siblings(d, parent);
    assert(!old.contains(id));
    insert_members(old, index as int, id);
    assert forall|p: Option<NodeId>| #[trigger] linked(t, p) by {
        assert(linked(d, p));
        if p != parent { assert(siblings(t, p) =~= siblings(d, p)); }
        assert forall|k: NodeId| #[trigger] siblings(t, p).contains(k) implies
            t.arena.lookup(k).is_some() && t.arena.lookup(k).unwrap().parent == p by {
            if k != id { assert(siblings(d, p).contains(k)); }
        }
    }
    assert forall|k: NodeId| #[trigger] t.arena.lookup(k).is_some() implies attached(t, updated, k) by {
        let n = t.arena.lookup(k).unwrap();
        if k != id {
            assert(attached(d, ranks, k));
            if n.parent != parent { assert(siblings(t, n.parent) =~= siblings(d, n.parent)); }
        }
        assert(siblings(t, n.parent).contains(k));
        if let Some(p) = n.parent { assert(d.arena.lookup(p).is_some()); }
    }
}

fn initial() -> (d: Document)
    ensures tree(d, Map::empty()), space(d),
{
    let d = Document::new();
    proof { d.empty_facts();
        assert forall|p: Option<NodeId>| #[trigger] linked(d, p) by {
            assert(siblings(d, p) =~= Seq::<NodeId>::empty());
        }
    }
    d
}

proof fn ancestors(d: Document, ranks: Ranks, parent: NodeId, fuel: int)
    requires tree(d, ranks), d.arena.lookup(parent).is_some(), ranks[parent] < fuel,
    ensures allows_link(d, Some(parent), fuel).is_some(),
    decreases fuel,
{
    let n = d.arena.lookup(parent).unwrap();
    if let Some(p) = n.parent {
        ancestors(d, ranks, p, fuel - 1);
    }
}

fn insert_root(d: &mut Document, index: usize, kind: BlockKind, Ghost(ranks): Ghost<Ranks>)
    -> (r: Result<NodeId, DocumentError>)
    requires tree(*old(d), ranks), space(*old(d)),
    ensures
        r.is_err() ==> *final(d) == *old(d),
        r.is_ok() ==> tree(*final(d), ranks.insert(r.unwrap(), old(d).arena.count() as nat)),
{
    let r = d.insert_block(index, kind);
    proof {
        if r.is_ok() {
            preserve(*old(d), *d, ranks, None, index, r.unwrap(), NodeKind::Block(kind));
        }
    }
    r
}

fn insert_nested(d: &mut Document, parent: NodeId, index: usize, kind: NodeKind, Ghost(ranks): Ghost<Ranks>)
    -> (r: Result<NodeId, DocumentError>)
    requires tree(*old(d), ranks), space(*old(d)),
    ensures
        r.is_err() ==> *final(d) == *old(d),
        r.is_ok() ==> tree(*final(d), ranks.insert(r.unwrap(), old(d).arena.count() as nat)),
{
    proof {
        if d.arena.lookup(parent).is_some() {
            ancestors(*d, ranks, parent, d.arena.count() as int);
        }
    }
    let r = d.insert_child(parent, index, kind);
    proof {
        if r.is_ok() {
            preserve(*old(d), *d, ranks, Some(parent), index, r.unwrap(), kind);
        }
    }
    r
}
}
