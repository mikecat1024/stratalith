use crate::{NodeId, forest::{children, edge, forest}, node::Node, store::Store, walk};
use vstd::prelude::*;

verus! {
pub(crate) type Ids = Seq<NodeId>;

spec fn frontier<K>(
    m: Map<u64, Node<K>>, d: Map<u64, nat>, root: NodeId, seen: Ids, stack: Ids,
) -> bool {
    &&& seen.no_duplicates()
    &&& stack.no_duplicates()
    &&& forall|x: NodeId| #[trigger] stack.contains(x) ==> !seen.contains(x)
    &&& forall|x: NodeId| #![trigger seen.contains(x)] #![trigger stack.contains(x)] (seen.contains(x) || stack.contains(x)) ==>
        m.contains_key(x.0) && d[x.0] >= d[root.0]
        && (x == root || (m[x.0].parent.is_some() && seen.contains(m[x.0].parent.unwrap())))
}

pub(crate) open spec fn advance<K>(m: Map<u64, Node<K>>, stack: Ids, descend: bool) -> Ids {
    if descend { stack.drop_last() + children(m, stack.last().0).reverse() }
    else { stack.drop_last() }
}

proof fn preserve<K>(
    m: Map<u64, Node<K>>, d: Map<u64, nat>, root: NodeId, seen: Ids, stack: Ids, descend: bool,
)
    requires forest(m, d), frontier(m, d, root, seen, stack), stack.len() > 0,
    ensures frontier(m, d, root, seen.push(stack.last()), advance(m, stack, descend)),
{
    let p = stack.last();
    let rest = stack.drop_last();
    let more = if descend { children(m, p.0) } else { Seq::empty() };
    let next = rest + more.reverse();
    assert(next =~= advance(m, stack, descend));
    assert(stack.contains(p));
    assert(!seen.contains(p));
    assert(seen.push(p).no_duplicates());
    assert forall|x: NodeId| #[trigger] rest.contains(x) implies stack.contains(x) && x != p by {
        let i = rest.index_of(x);
        assert(stack[i] == x);
    }
    assert forall|x: NodeId| #[trigger] more.contains(x) implies
        !seen.contains(x) && !stack.contains(x) && d[x.0] > d[root.0]
        && m.contains_key(x.0) && m[x.0].parent == Some(p) by {
        assert(descend);
        assert(edge(m, p.0, x, d));
        assert(d[p.0] >= d[root.0]);
        assert(x != root);
        if seen.contains(x) || stack.contains(x) { assert(seen.contains(p)); }
    }
    assert(more.no_duplicates());
    assert forall|i: int, j: int| 0 <= i < j < next.len() implies
        #[trigger] next[i] != #[trigger] next[j] by {
        if j < rest.len() {
            assert(stack[i] != stack[j]);
        } else {
            assert(next[j] == more[next.len() - 1 - j]);
            if i < rest.len() {
                assert(rest.contains(next[i]));
                assert(more.contains(next[j]));
            } else {
                assert(next[i] == more[next.len() - 1 - i]);
            }
        }
    }
    assert forall|x: NodeId| #[trigger] next.contains(x) implies rest.contains(x) || more.contains(x) by {
        let i = next.index_of(x);
        if i < rest.len() { assert(rest[i] == x); }
        else { assert(more[next.len() - 1 - i] == x); }
    }
    assert forall|x: NodeId| #[trigger] seen.push(p).contains(x) == (seen.contains(x) || x == p) by {
        if seen.push(p).contains(x) {
            let i = seen.push(p).index_of(x);
            if i < seen.len() { assert(seen[i] == x); }
        } else if seen.contains(x) {
            assert(seen.push(p)[seen.index_of(x)] == x);
        } else if x == p { assert(seen.push(p)[seen.len() as int] == x); }
    }
    assert forall|x: NodeId| #[trigger] next.contains(x) implies !seen.push(p).contains(x) by {}
    assert forall|x: NodeId| #![trigger seen.push(p).contains(x)] #![trigger next.contains(x)]
        (seen.push(p).contains(x) || next.contains(x)) implies
        m.contains_key(x.0) && d[x.0] >= d[root.0]
        && (x == root || (m[x.0].parent.is_some() && seen.push(p).contains(m[x.0].parent.unwrap()))) by {
        if more.contains(x) { assert(seen.push(p).contains(p)); }
    }
}
}

verus! {
fn visit<K>(
    arena: &Store<Node<K>>, stack: &mut Vec<NodeId>, descend: bool,
    Ghost(d): Ghost<Map<u64, nat>>, Ghost(root): Ghost<NodeId>, Ghost(seen): Ghost<Ids>,
) -> (id: NodeId)
    requires
        arena.indexed(), forest(arena.nodes@, d),
        frontier(arena.nodes@, d, root, seen, old(stack)@), old(stack)@.len() > 0,
    ensures
        id == old(stack)@.last(),
        final(stack)@ == advance(arena.nodes@, old(stack)@, descend),
        frontier(arena.nodes@, d, root, seen.push(id), final(stack)@),
{
    proof {
        assert(stack@.contains(stack@.last()));
        preserve(arena.nodes@, d, root, seen, stack@, descend);
    }
    let node = walk::pop_live(arena, stack).unwrap();
    if descend { walk::descend(stack, node.children.as_slice()); }
    node.id
}

pub(crate) open spec fn follows<K>(
    m: Map<u64, Node<K>>, root: NodeId, visits: Ids, stacks: Seq<Ids>, choices: Seq<bool>,
) -> bool {
    &&& stacks.len() == visits.len() + 1
    &&& choices.len() == visits.len()
    &&& stacks[0] == seq![root]
    &&& forall|i: int| 0 <= i < visits.len() ==> {
        &&& stacks[i].len() > 0
        &&& #[trigger] visits[i] == stacks[i].last()
        &&& stacks[i+1] == advance(m, stacks[i], choices[i])
    }
}

proof fn prefix_frontier<K>(
    m: Map<u64, Node<K>>, d: Map<u64, nat>, root: NodeId, visits: Ids,
    stacks: Seq<Ids>, choices: Seq<bool>, n: int,
)
    requires
        forest(m, d), m.contains_key(root.0), follows(m, root, visits, stacks, choices),
        0 <= n <= visits.len(),
    ensures frontier(m, d, root, visits.take(n), stacks[n]),
    decreases n,
{
    if n > 0 {
        prefix_frontier(m, d, root, visits, stacks, choices, n - 1);
        assert(visits[n-1] == stacks[n-1].last());
        preserve(m, d, root, visits.take(n - 1), stacks[n-1], choices[n-1]);
        assert(visits.take(n) =~= visits.take(n - 1).push(visits[n-1]));
    } else {
        assert(visits.take(0) =~= Seq::empty());
    }
}

pub(crate) proof fn unique<K>(
    m: Map<u64, Node<K>>, d: Map<u64, nat>, root: NodeId, visits: Ids,
    stacks: Seq<Ids>, choices: Seq<bool>,
)
    requires forest(m, d), m.contains_key(root.0), follows(m, root, visits, stacks, choices),
    ensures visits.no_duplicates(), forall|x: NodeId| #[trigger] visits.contains(x) ==> m.contains_key(x.0),
{
    prefix_frontier(m, d, root, visits, stacks, choices, visits.len() as int);
    assert(visits.take(visits.len() as int) =~= visits);
}
}

verus! {
// A pending node stays on the stack until the step that returns it.
proof fn eventually<K>(
    m: Map<u64, Node<K>>, root: NodeId, visits: Ids, stacks: Seq<Ids>, choices: Seq<bool>,
    n: int, x: NodeId,
)
    requires
        follows(m, root, visits, stacks, choices), stacks.last().len() == 0,
        0 <= n <= visits.len(), stacks[n].contains(x),
    ensures exists|j: int| n <= j < visits.len() && visits[j] == x,
    decreases visits.len() - n,
{
    assert(n < visits.len());
    assert(visits[n] == stacks[n].last());
    if visits[n] != x {
        let i = stacks[n].index_of(x);
        assert(i < stacks[n].len() - 1);
        assert(stacks[n+1][i] == x);
        assert(stacks[n+1].contains(x));
        eventually(m, root, visits, stacks, choices, n + 1, x);
    }
}

proof fn complete<K>(
    m: Map<u64, Node<K>>, d: Map<u64, nat>, root: NodeId,
    visits: Ids, stacks: Seq<Ids>, choices: Seq<bool>,
)
    requires
        forest(m, d), m.contains_key(root.0),
        follows(m, root, visits, stacks, choices), stacks.last().len() == 0,
    ensures
        visits.no_duplicates(), visits.len() > 0, visits[0] == root,
        forall|i: int, x: NodeId| 0 <= i < visits.len() && choices[i]
            && #[trigger] children(m, visits[i].0).contains(x) ==>
                exists|j: int| i < j < visits.len() && visits[j] == x,
{
    unique(m, d, root, visits, stacks, choices);
    assert(visits.len() > 0);
    assert(visits[0] == stacks[0].last());
    assert forall|i: int, x: NodeId| 0 <= i < visits.len() && choices[i]
        && #[trigger] children(m, visits[i].0).contains(x) implies
            exists|j: int| i < j < visits.len() && visits[j] == x by {
        let kids = children(m, visits[i].0);
        let k = kids.index_of(x);
        assert(stacks[i+1][stacks[i+1].len() - 1 - k] == x);
        assert(stacks[i+1].contains(x));
        eventually(m, root, visits, stacks, choices, i + 1, x);
    }
}
}
