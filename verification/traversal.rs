use crate::{NodeId, forest::{children, edge, forest}, node::Node, store::Store, walk};
use vstd::prelude::*;

verus! {
pub(crate) type Ids = Seq<NodeId>;

pub(crate) open spec fn frontier<K>(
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

pub(crate) proof fn preserve<K>(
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
pub(crate) proof fn extend<K>(
    m: Map<u64, Node<K>>, root: NodeId, seen: Ids, stacks: Seq<Ids>, choices: Seq<bool>,
    next: Ids, descend: bool,
)
    requires
        follows(m, root, seen, stacks, choices), stacks.last().len() > 0,
        next == advance(m, stacks.last(), descend),
    ensures
        follows(m, root, seen.push(stacks.last().last()), stacks.push(next), choices.push(descend)),
{
    let v = seen.push(stacks.last().last());
    let s = stacks.push(next);
    let c = choices.push(descend);
    assert(s[0] == stacks[0]);
    assert forall|i: int| 0 <= i < v.len() implies #[trigger] step(m, v, s, c, i) by {
        if i < seen.len() { assert(step(m, seen, stacks, choices, i)); }
    }
    assert(follows(m, root, v, s, c));
}

pub(crate) open spec fn step<K>(
    m: Map<u64, Node<K>>, visits: Ids, stacks: Seq<Ids>, choices: Seq<bool>, i: int,
) -> bool {
    &&& stacks[i].len() > 0
    &&& visits[i] == stacks[i].last()
    &&& stacks[i+1] == advance(m, stacks[i], choices[i])
}

// The callback chooses whether to expand the node. Its payload must identify
// the node it was given, independently of the choice and the payload type.
fn visit<'a, K, T, F: Fn(&'a Node<K>) -> walk::WalkStep<T>>(
    arena: &'a Store<Node<K>>, stack: &mut Vec<NodeId>, callback: &F,
    Ghost(d): Ghost<Map<u64, nat>>, Ghost(root): Ghost<NodeId>, Ghost(seen): Ghost<Ids>,
    Ghost(stacks): Ghost<Seq<Ids>>, Ghost(choices): Ghost<Seq<bool>>,
    Ghost(id): Ghost<spec_fn(T) -> NodeId>,
) -> (r: Option<T>)
    requires
        arena.indexed(), forest(arena.nodes@, d), arena.nodes@.contains_key(root.0),
        follows(arena.nodes@, root, seen, stacks, choices), old(stack)@ == stacks.last(),
        forall|n: &Node<K>| callback.requires((n,)),
        forall|n: &Node<K>, t: T| callback.ensures((n,), walk::WalkStep::Descend(t)) ==> id(t) == n.id,
        forall|n: &Node<K>, t: T| callback.ensures((n,), walk::WalkStep::SkipChildren(t)) ==> id(t) == n.id,
    ensures
        seen.len() <= arena.nodes@.dom().len(),
        r.is_some() ==> seen.len() < arena.nodes@.dom().len(),
        r.is_none() == (old(stack)@.len() == 0),
        r.is_none() ==> final(stack)@ == old(stack)@,
        r.is_some() ==> id(r.unwrap()) == old(stack)@.last(),
        r.is_some() ==> exists|b: bool| {
            let node = &arena.nodes@[old(stack)@.last().0];
            &&& follows(arena.nodes@, root, seen.push(id(r.unwrap())), stacks.push(final(stack)@), #[trigger] choices.push(b))
            &&& callback.ensures((node,), if b { walk::WalkStep::Descend(r.unwrap()) }
                else { walk::WalkStep::SkipChildren(r.unwrap()) })
        },
{
    let ghost m = arena.nodes@;
    proof {
        remaining_bound(m, d, root, seen, stacks, choices);
        prefix_frontier(m, d, root, seen, stacks, choices, seen.len() as int);
        assert(seen.take(seen.len() as int) =~= seen);
        if stack.len() > 0 { assert(stack@.contains(stack@.last())); }
    }
    let result = walk::next(arena, stack, callback);
    proof {
        if result.is_some() {
            let p = stacks.last().last();
            assert(id(result.unwrap()) == p);
            let b = stack@ == advance(m, stacks.last(), true)
                && callback.ensures((&m[p.0],), walk::WalkStep::Descend(result.unwrap()));
            extend(m, root, seen, stacks, choices, stack@, b);
        }
    }
    result
}

pub(crate) open spec fn follows<K>(
    m: Map<u64, Node<K>>, root: NodeId, visits: Ids, stacks: Seq<Ids>, choices: Seq<bool>,
) -> bool {
    &&& stacks.len() == visits.len() + 1
    &&& choices.len() == visits.len()
    &&& stacks[0] == seq![root]
    &&& forall|i: int| #![trigger visits[i]] #![trigger step(m, visits, stacks, choices, i)]
        0 <= i < visits.len() ==> step(m, visits, stacks, choices, i)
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

// Trace a pending entry back to the step that pushed it.
pub(crate) proof fn origin<K>(
    m: Map<u64, Node<K>>, root: NodeId, visits: Ids, stacks: Seq<Ids>, choices: Seq<bool>,
    n: int, x: NodeId,
)
    requires
        follows(m, root, visits, stacks, choices), 0 <= n <= visits.len(),
        stacks[n].contains(x), x != root,
    ensures exists|i: int| 0 <= i < n && #[trigger] choices[i] && children(m, visits[i].0).contains(x),
    decreases n,
{
    assert(n > 0);
    let i = n - 1;
    assert(step(m, visits, stacks, choices, i));
    let k = stacks[n].index_of(x);
    if k < stacks[i].len() - 1 {
        assert(stacks[i][k] == x);
        assert(stacks[i].contains(x));
        origin(m, root, visits, stacks, choices, i, x);
    } else {
        assert(choices[i]);
        assert(children(m, visits[i].0)[stacks[n].len() - k - 1] == x);
        assert(children(m, visits[i].0).contains(x));
    }
}

pub(crate) proof fn coverage<K>(
    m: Map<u64, Node<K>>, d: Map<u64, nat>, root: NodeId,
    visits: Ids, stacks: Seq<Ids>, choices: Seq<bool>,
)
    requires
        forest(m, d), m.contains_key(root.0),
        follows(m, root, visits, stacks, choices), stacks.last().len() == 0,
    ensures
        visits.no_duplicates(), visits.len() > 0, visits[0] == root,
        forall|x: NodeId| #[trigger] visits.contains(x) == (x == root ||
            exists|i: int| 0 <= i < visits.len() && #[trigger] choices[i] && children(m, visits[i].0).contains(x)),
{
    complete(m, d, root, visits, stacks, choices);
    assert forall|x: NodeId| #[trigger] visits.contains(x) == (x == root ||
        exists|i: int| 0 <= i < visits.len() && #[trigger] choices[i] && children(m, visits[i].0).contains(x)) by {
        if x == root {
            assert(visits[0] == x);
        } else if visits.contains(x) {
            let n = visits.index_of(x);
            assert(step(m, visits, stacks, choices, n));
            assert(stacks[n].contains(x));
            origin(m, root, visits, stacks, choices, n, x);
        } else if exists|i: int| 0 <= i < visits.len() && #[trigger] choices[i] && children(m, visits[i].0).contains(x) {
            let i = choose|i: int| 0 <= i < visits.len() && #[trigger] choices[i] && children(m, visits[i].0).contains(x);
            assert(exists|j: int| i < j < visits.len() && visits[j] == x);
        }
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

verus! {
pub(crate) proof fn remaining_bound<K>(
    m: Map<u64, Node<K>>, d: Map<u64, nat>, root: NodeId,
    visits: Ids, stacks: Seq<Ids>, choices: Seq<bool>,
)
    requires
        forest(m, d), m.contains_key(root.0), follows(m, root, visits, stacks, choices),
    ensures
        visits.len() <= m.dom().len(),
        stacks.last().len() > 0 ==> visits.len() < m.dom().len(),
{
    prefix_frontier(m, d, root, visits, stacks, choices, visits.len() as int);
    assert(visits.take(visits.len() as int) =~= visits);
    let pending = stacks.last();
    frontier_bound(m, d, root, visits, pending);
}

pub(crate) proof fn frontier_bound<K>(
    m: Map<u64, Node<K>>, d: Map<u64, nat>, root: NodeId, visits: Ids, pending: Ids,
)
    requires frontier(m, d, root, visits, pending),
    ensures visits.len() <= m.dom().len(),
        pending.len() > 0 ==> visits.len() < m.dom().len(),
{
    let nodes = if pending.len() > 0 { visits.push(pending.last()) } else { visits };
    if pending.len() > 0 {
        assert(pending.contains(pending.last()));
        assert(!visits.contains(pending.last()));
    }
    assert(nodes.no_duplicates());
    let keys = crate::trace::keys(nodes);
    assert forall|k: u64| #[trigger] keys.to_set().contains(k) implies m.contains_key(k) by {
        keys.to_set_ensures();
        let i = keys.index_of(k);
        assert(nodes[i].0 == k);
        if i < visits.len() { assert(visits.contains(nodes[i])); }
        else { assert(nodes[i] == pending.last()); }
    }
    crate::trace::live_bound(nodes, m.dom());
}
}

use crate::{NodeKind, cursor::{self, Walk, identity, atomic}};

verus! {
fn cursor_visit<'a>(
    arena: &'a Store<Node<NodeKind>>, stack: &mut Vec<NodeId>,
    Ghost(d): Ghost<Map<u64, nat>>, Ghost(root): Ghost<NodeId>, Ghost(seen): Ghost<Ids>,
    Ghost(stacks): Ghost<Seq<Ids>>, Ghost(choices): Ghost<Seq<bool>>,
) -> (r: Option<Walk<'a>>)
    requires
        arena.indexed(), forest(arena.nodes@, d), arena.nodes@.contains_key(root.0),
        follows(arena.nodes@, root, seen, stacks, choices), old(stack)@ == stacks.last(),
    ensures
        r.is_none() == (old(stack)@.len() == 0),
        r.is_none() ==> final(stack)@ == old(stack)@,
        r.is_some() ==> {
            let id = old(stack)@.last();
            let expand = !atomic(arena.nodes@[id.0].kind);
            &&& identity(r.unwrap()) == id
            &&& (r.unwrap() is EnterContainer) == expand
            &&& cursor::width(r.unwrap()) == cursor::node_width(arena.nodes@[id.0].kind)
            &&& follows(arena.nodes@, root, seen.push(id), stacks.push(final(stack)@), choices.push(expand))
            &&& seen.len() < arena.nodes@.dom().len()
        },
{
    visit(arena, stack, &cursor::step, Ghost(d), Ghost(root), Ghost(seen),
        Ghost(stacks), Ghost(choices), Ghost(|item: Walk| identity(item)))
}
}

verus! {
spec fn measured(
    m: Map<u64, Node<NodeKind>>, root: NodeId, entries: Seq<(NodeId, usize)>,
    stacks: Seq<Ids>, choices: Seq<bool>,
) -> bool {
    &&& follows(m, root, crate::trace::ids(entries), stacks, choices)
    &&& forall|i: int| 0 <= i < entries.len() ==> {
        let kind = m[(#[trigger] entries[i]).0.0].kind;
        &&& entries[i].1 == cursor::node_width(kind)
        &&& choices[i] == !atomic(kind)
    }
}

fn measured_visit(
    arena: &Store<Node<NodeKind>>, stack: &mut Vec<NodeId>,
    Ghost(d): Ghost<Map<u64, nat>>, Ghost(root): Ghost<NodeId>,
    Ghost(entries): Ghost<Seq<(NodeId, usize)>>,
    Ghost(stacks): Ghost<Seq<Ids>>, Ghost(choices): Ghost<Seq<bool>>,
) -> (r: Option<(NodeId, usize)>)
    requires
        arena.indexed(), forest(arena.nodes@, d), arena.nodes@.contains_key(root.0),
        measured(arena.nodes@, root, entries, stacks, choices), old(stack)@ == stacks.last(),
    ensures
        r.is_none() == (old(stack)@.len() == 0),
        r.is_none() ==> final(stack)@ == old(stack)@,
        r.is_some() ==> {
            let id = old(stack)@.last();
            let expand = !atomic(arena.nodes@[id.0].kind);
            &&& r.unwrap().0 == id
            &&& measured(arena.nodes@, root, entries.push(r.unwrap()), stacks.push(final(stack)@), choices.push(expand))
            &&& entries.len() < arena.nodes@.dom().len()
        },
{
    let ghost seen = crate::trace::ids(entries);
    let item = cursor_visit(arena, stack, Ghost(d), Ghost(root), Ghost(seen), Ghost(stacks), Ghost(choices))?;
    let entry = cursor::measure(item);
    proof {
        let updated = entries.push(entry);
        let decisions = choices.push(!atomic(arena.nodes@[entry.0.0].kind));
        assert(crate::trace::ids(updated) =~= seen.push(entry.0));
        assert forall|i: int| 0 <= i < updated.len() implies {
            let kind = arena.nodes@[(#[trigger] updated[i]).0.0].kind;
            &&& updated[i].1 == cursor::node_width(kind)
            &&& decisions[i] == !atomic(kind)
        } by {
            if i < entries.len() { assert(updated[i] == entries[i]); }
        }
    }
    Some(entry)
}
}


verus! {
pub(crate) proof fn top_live<K>(
    m: Map<u64, Node<K>>, d: Map<u64, nat>, root: NodeId,
    seen: Ids, stacks: Seq<Ids>, choices: Seq<bool>,
)
    requires
        forest(m, d), m.contains_key(root.0),
        follows(m, root, seen, stacks, choices), stacks.last().len() > 0,
    ensures m.contains_key(stacks.last().last().0), seen.len() < m.dom().len(),
        !seen.contains(stacks.last().last()),
{
    prefix_frontier(m, d, root, seen, stacks, choices, seen.len() as int);
    assert(seen.take(seen.len() as int) =~= seen);
    assert(stacks.last().contains(stacks.last().last()));
    remaining_bound(m, d, root, seen, stacks, choices);
}
}
