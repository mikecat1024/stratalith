use crate::{
    Document, NodeId, forest::{children, edge, forest}, trace::keys, wrap::sound,
};
use vstd::prelude::*;

verus! {
type Ids = Seq<NodeId>;

pub(crate) open spec fn preorder(doc: Document, ids: Ids, stacks: Seq<Ids>) -> bool {
    let m = doc.arena.nodes@;
    &&& ids.no_duplicates()
    &&& ids.len() == m.dom().len()
    &&& forall|k: u64| #[trigger] m.contains_key(k) == ids.contains(NodeId(k))
    &&& stacks.len() == ids.len() + 1
    &&& stacks[0] == doc.blocks@.reverse()
    &&& stacks.last().len() == 0
    &&& forall|i: int| 0 <= i < ids.len() ==> {
        &&& (#[trigger] stacks[i]).len() > 0
        &&& stacks[i].last() == ids[i]
        &&& stacks[i+1] == stacks[i].drop_last() + m[ids[i].0].children@.reverse()
    }
}

proof fn same_stack(doc: Document, a: Ids, xs: Seq<Ids>, b: Ids, ys: Seq<Ids>, i: int)
    requires preorder(doc, a, xs), preorder(doc, b, ys), 0 <= i <= a.len(),
    ensures xs[i] == ys[i],
    decreases i,
{
    if i > 0 {
        same_stack(doc, a, xs, b, ys, i-1);
        assert(xs[i-1].last() == a[i-1]);
        assert(ys[i-1].last() == b[i-1]);
    }
}

pub(crate) proof fn unique(doc: Document, a: Ids, xs: Seq<Ids>, b: Ids, ys: Seq<Ids>)
    requires preorder(doc, a, xs), preorder(doc, b, ys),
    ensures a == b, xs == ys,
{
    assert(xs =~= ys) by {
        assert forall|i: int| 0 <= i < xs.len() implies xs[i] == ys[i] by {
            same_stack(doc, a, xs, b, ys, i);
        }
    }
    assert(a =~= b) by {
        assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
            assert(a[i] == xs[i].last());
        }
    }
}
}

verus! {
// Exactly the roots and children of visited nodes have been discovered.
// Each such node occurs once, either in the prefix or on the pending stack.
spec fn discovered(doc: Document, seen: Ids, x: NodeId) -> bool {
    let m = doc.arena.nodes@;
    m.contains_key(x.0) && match m[x.0].parent {
        None => true,
        Some(parent) => seen.contains(parent),
    }
}

spec fn frontier(doc: Document, seen: Ids, stack: Ids) -> bool {
    &&& seen.no_duplicates()
    &&& stack.no_duplicates()
    &&& forall|x: NodeId| #[trigger] stack.contains(x) ==> !seen.contains(x)
    &&& forall|x: NodeId| #[trigger] discovered(doc, seen, x) ==
        (seen.contains(x) || stack.contains(x))
}

proof fn append(rest: Ids, more: Ids)
    requires rest.no_duplicates(), more.no_duplicates(),
        forall|x: NodeId| #[trigger] more.contains(x) ==> !rest.contains(x),
    ensures (rest + more.reverse()).no_duplicates(),
        forall|x: NodeId| #[trigger] (rest + more.reverse()).contains(x) ==
            (rest.contains(x) || more.contains(x)),
{
    let next = rest + more.reverse();
    assert forall|i: int, j: int| 0 <= i < j < next.len() implies
        #[trigger] next[i] != #[trigger] next[j] by {
        if j < rest.len() {
            assert(rest[i] != rest[j]);
        } else {
            assert(next[j] == more[next.len()-1-j]);
            if i < rest.len() {
                assert(rest.contains(next[i]));
                assert(more.contains(next[j]));
            } else {
                assert(next[i] == more[next.len()-1-i]);
            }
        }
    }
    assert forall|x: NodeId| #[trigger] next.contains(x) ==
        (rest.contains(x) || more.contains(x)) by {
        if next.contains(x) {
            let i = next.index_of(x);
            if i < rest.len() { assert(rest[i] == x); }
            else { assert(more[next.len()-1-i] == x); }
        } else if rest.contains(x) {
            assert(next[rest.index_of(x)] == x);
        } else if more.contains(x) {
            assert(next[next.len()-1-more.index_of(x)] == x);
        }
    }
}

proof fn advance(doc: Document, seen: Ids, stack: Ids, id: NodeId)
    requires sound(doc), frontier(doc, seen, stack), stack.len() > 0, id == stack.last(),
    ensures doc.arena.nodes@.contains_key(id.0),
        frontier(doc, seen.push(id), stack.drop_last() + doc.arena.nodes@[id.0].children@.reverse()),
{
    let m = doc.arena.nodes@;
    let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    let rest = stack.drop_last();
    let more = children(m, id.0);
    let done = seen.push(id);
    let next = rest + more.reverse();
    assert(stack.contains(id));
    assert(discovered(doc, seen, id));
    assert(done.no_duplicates());
    assert forall|x: NodeId| #[trigger] rest.contains(x) == (stack.contains(x) && x != id) by {
        if rest.contains(x) {
            assert(stack[rest.index_of(x)] == x);
        } else if stack.contains(x) && x != id {
            assert(rest[stack.index_of(x)] == x);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < rest.len() implies
        #[trigger] rest[i] != #[trigger] rest[j] by { assert(stack[i] != stack[j]); }
    assert forall|x: NodeId| #[trigger] more.contains(x) implies
        !seen.contains(x) && !stack.contains(x) && !rest.contains(x) by {
        assert(edge(m, id.0, x, d));
        assert(!discovered(doc, seen, x));
    }
    append(rest, more);
    seen.lemma_push_to_set_commute(id);
    assert forall|x: NodeId| #[trigger] done.contains(x) == (seen.contains(x) || x == id) by {
        assert(done.to_set().contains(x) == done.contains(x));
    }
    assert forall|x: NodeId| #[trigger] next.contains(x) implies !done.contains(x) by {
        assert(rest.contains(x) || more.contains(x));
    }
    assert forall|x: NodeId| #[trigger] discovered(doc, done, x) ==
        (done.contains(x) || next.contains(x)) by {
        assert(edge(m, id.0, x, d));
        assert(discovered(doc, seen, x) == (seen.contains(x) || stack.contains(x)));
        assert(next.contains(x) == (rest.contains(x) || more.contains(x)));
    }
}

proof fn reached(doc: Document, d: Map<u64, nat>, seen: Ids, k: u64)
    requires forest(doc.arena.nodes@, d), frontier(doc, seen, seq![]),
        doc.arena.nodes@.contains_key(k),
    ensures seen.contains(NodeId(k)),
    decreases d[k],
{
    let m = doc.arena.nodes@;
    if let Some(parent) = m[k].parent {
        assert(edge(m, parent.0, NodeId(k), d));
        reached(doc, d, seen, parent.0);
    }
    assert(discovered(doc, seen, NodeId(k)));
}

proof fn bound(doc: Document, seen: Ids, stack: Ids)
    requires sound(doc), frontier(doc, seen, stack),
    ensures seen.len() <= doc.arena.nodes@.dom().len(),
        stack.len() == 0 ==> seen.len() == doc.arena.nodes@.dom().len(),
        stack.len() == 0 ==> forall|k: u64| #[trigger] doc.arena.nodes@.contains_key(k)
            == seen.contains(NodeId(k)),
{
    let m = doc.arena.nodes@;
    let ks = keys(seen);
    assert forall|k: u64| #[trigger] ks.to_set().contains(k) implies m.dom().contains(k) by {
        assert(ks.contains(k));
        let i = ks.index_of(k);
        assert(seen[i] == NodeId(k));
        assert(seen.contains(NodeId(k)));
        assert(discovered(doc, seen, NodeId(k)));
    }
    crate::trace::live_bound(seen, m.dom());
    if stack.len() == 0 {
        assert(stack =~= seq![]);
        let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
        assert forall|k: u64| #[trigger] m.contains_key(k) == seen.contains(NodeId(k)) by {
            if m.contains_key(k) { reached(doc, d, seen, k); }
            assert(discovered(doc, seen, NodeId(k)) == seen.contains(NodeId(k)));
        }
        assert forall|k: u64| #[trigger] m.dom().contains(k) implies ks.to_set().contains(k) by {
            assert(m.contains_key(k));
            let i = seen.index_of(NodeId(k));
            assert(ks[i] == k);
        }
        assert(ks.to_set() =~= m.dom());
        seen.lemma_no_duplicates_injective(|id: NodeId| id.0);
        ks.unique_seq_to_set();
    }
}

spec fn step(doc: Document, ids: Ids, stacks: Seq<Ids>, i: int) -> bool {
    &&& stacks[i].len() > 0
    &&& stacks[i].last() == ids[i]
    &&& stacks[i+1] == stacks[i].drop_last() + doc.arena.nodes@[ids[i].0].children@.reverse()
}

proof fn enumerate(doc: Document, ids: Ids, stacks: Seq<Ids>)
    requires
        sound(doc), frontier(doc, ids, stacks.last()),
        stacks.len() == ids.len() + 1, stacks[0] == doc.blocks@.reverse(),
        forall|i: int| 0 <= i < ids.len() ==> #[trigger] step(doc, ids, stacks, i),
    ensures exists|all: Ids, path: Seq<Ids>| #[trigger] preorder(doc, all, path),
    decreases doc.arena.nodes@.dom().len() - ids.len(),
{
    let stack = stacks.last();
    bound(doc, ids, stack);
    if stack.len() == 0 {
        assert forall|i: int| 0 <= i < ids.len() implies {
            &&& (#[trigger] stacks[i]).len() > 0
            &&& stacks[i].last() == ids[i]
            &&& stacks[i+1] == stacks[i].drop_last() + doc.arena.nodes@[ids[i].0].children@.reverse()
        } by { assert(step(doc, ids, stacks, i)); }
        assert(preorder(doc, ids, stacks));
    } else {
        let x = stack.last();
        advance(doc, ids, stack, x);
        let next = stack.drop_last() + doc.arena.nodes@[x.0].children@.reverse();
        let all = ids.push(x);
        let path = stacks.push(next);
        assert(path[0] == stacks[0]);
        assert forall|i: int| 0 <= i < all.len() implies #[trigger] step(doc, all, path, i) by {
            if i < ids.len() { assert(step(doc, ids, stacks, i)); }
        }
        bound(doc, all, next);
        enumerate(doc, all, path);
    }
}

pub(crate) proof fn complete(doc: Document)
    requires sound(doc),
    ensures exists|ids: Ids, stacks: Seq<Ids>| #[trigger] preorder(doc, ids, stacks),
{
    let roots = doc.blocks@;
    append(seq![], roots);
    assert(seq![] + roots.reverse() =~= roots.reverse());
    assert forall|x: NodeId| #[trigger] discovered(doc, seq![], x) ==
        (Seq::<NodeId>::empty().contains(x) || roots.reverse().contains(x)) by {
        assert(roots.reverse().contains(x) == roots.contains(x));
    }
    enumerate(doc, seq![], seq![roots.reverse()]);
}
}
