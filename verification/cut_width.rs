use crate::{NodeId, NodeKind, node::Node, cursor::{atomic, node_width, pending_width,
    pending_offset, subtree_width, lookup}, forest::{forest, children, subtree_cut},
    traversal::{frontier, frontier_bound, advance, preserve}, prune::unlinked};
use vstd::prelude::*;

verus! {
type Tree = Map<u64, Node<NodeKind>>;
type Ids = Seq<NodeId>;
type Rank = Map<u64, nat>;

// Once enough visits are available, extra fuel cannot affect the result.
proof fn stable(m: Tree, d: Rank, root: NodeId, seen: Ids, stack: Ids, a: nat, b: nat)
    requires forest(m, d), frontier(m, d, root, seen, stack),
        a + seen.len() >= m.dom().len(), b + seen.len() >= m.dom().len(),
    ensures pending_width(m, stack, a) == pending_width(m, stack, b),
    decreases a,
{
    if stack.len() > 0 {
        frontier_bound(m, d, root, seen, stack);
        let id = stack.last();
        let expand = !atomic(m[id.0].kind);
        preserve(m, d, root, seen, stack, expand);
        stable(m, d, root, seen.push(id), advance(m, stack, expand),
            (a - 1) as nat, (b - 1) as nat);
    }
}

// The walk exhausts the top portion of a stack before touching the rest.
proof fn split(m: Tree, d: Rank, root: NodeId, seen: Ids, rest: Ids, local: Ids, fuel: nat)
    requires forest(m, d), frontier(m, d, root, seen, rest + local),
        fuel + seen.len() >= m.dom().len(),
    ensures pending_width(m, rest + local, fuel)
        == pending_width(m, local, fuel) + pending_width(m, rest, m.dom().len()),
    decreases fuel,
{
    let stack = rest + local;
    if local.len() == 0 {
        assert(stack =~= rest);
        stable(m, d, root, seen, rest, fuel, m.dom().len());
    } else {
        frontier_bound(m, d, root, seen, stack);
        let id = local.last();
        assert(stack.last() == id);
        let expand = !atomic(m[id.0].kind);
        preserve(m, d, root, seen, stack, expand);
        assert(stack.drop_last() =~= rest + local.drop_last());
        assert(advance(m, stack, expand) =~= rest + advance(m, local, expand));
        split(m, d, root, seen.push(id), rest, advance(m, local, expand), (fuel - 1) as nat);
    }
}

spec fn paired(a: Ids, b: Ids, target: NodeId) -> bool {
    a == b || exists|i: int| 0 <= i < a.len() && a[i] == target && b == #[trigger] a.remove(i)
}

proof fn paired_push(a: Ids, b: Ids, c: Ids, e: Ids, target: NodeId)
    requires paired(a, b, target), paired(c, e, target),
        !(a.contains(target) && c.contains(target)),
    ensures paired(a + c, b + e, target),
{
    if a != b {
        let i = choose|i: int| 0 <= i < a.len() && a[i] == target && b == #[trigger] a.remove(i);
        assert(a.contains(target));
        if c != e {
            let j = choose|j: int| 0 <= j < c.len() && c[j] == target && e == #[trigger] c.remove(j);
            assert(c.contains(target));
        }
        assert((a + c).remove(i) =~= b + e);
        assert((a + c)[i] == target);
    } else if c != e {
        let i = choose|i: int| 0 <= i < c.len() && c[i] == target && e == #[trigger] c.remove(i);
        assert((a + c).remove(a.len() + i) =~= b + e);
        assert((a + c)[a.len() + i] == target);
    }
}
}

verus! {
pub(crate) open spec fn ordered(m: Tree, n: Tree, target: NodeId) -> bool {
    &&& subtree_cut(m, n, target)
    &&& forall|p: NodeId| #[trigger] n.contains_key(p.0) && m[target.0].parent == Some(p) ==>
        n[p.0].kind == m[p.0].kind && unlinked(m[p.0].children@, n[p.0].children@, target)
}

proof fn paired_step(m: Tree, n: Tree, target: NodeId, a: Ids, b: Ids)
    requires ordered(m, n, target), m.contains_key(target.0),
        paired(a, b, target), a.len() > 0, a.last() != target,
        n.contains_key(a.last().0), a.no_duplicates(),
        advance(m, a, !atomic(m[a.last().0].kind)).no_duplicates(),
    ensures b.len() > 0, b.last() == a.last(), m[a.last().0].kind == n[b.last().0].kind,
        paired(advance(m, a, !atomic(m[a.last().0].kind)),
            advance(n, b, !atomic(n[b.last().0].kind)), target),
{
    let id = a.last();
    if a != b {
        let i = choose|i: int| 0 <= i < a.len() && a[i] == target && b == #[trigger] a.remove(i);
        assert(i < a.len() - 1);
        assert(b.drop_last() =~= a.drop_last().remove(i));
        assert(a.drop_last()[i] == target);
    }
    assert(b.last() == id);
    assert(paired(a.drop_last(), b.drop_last(), target));
    assert(m.contains_key(id.0));
    let c = children(m, id.0).reverse();
    let e = children(n, id.0).reverse();
    if m[target.0].parent == Some(id) {
        assert(unlinked(children(m, id.0), children(n, id.0), target));
        let s = children(m, id.0);
        let i = choose|i: int| 0 <= i < s.len() && s[i] == target && children(n, id.0) == #[trigger] s.remove(i);
        assert(c[s.len()-1-i] == target);
        assert(c.remove(s.len()-1-i) =~= e);
    } else {
        assert(n[id.0] == m[id.0]);
    }
    if !atomic(m[id.0].kind) {
        let rest = a.drop_last();
        if rest.contains(target) && c.contains(target) {
            let next = rest + c;
            assert(next[rest.index_of(target)] == target);
            assert(next[rest.len() + c.index_of(target)] == target);
        }
        paired_push(rest, b.drop_last(), c, e, target);
    }
}
}

verus! {
proof fn compare(
    m: Tree, n: Tree, d: Rank, e: Rank, root: NodeId, target: NodeId,
    seen: Ids, kept: Ids, a: Ids, b: Ids, f: nat, g: nat, base: nat,
)
    requires
        forest(m, d), forest(n, e), ordered(m, n, target), m.contains_key(target.0),
        frontier(m, d, root, seen, a), frontier(n, e, root, kept, b),
        paired(a, b, target), f + seen.len() >= m.dom().len(), g + kept.len() >= n.dom().len(),
    ensures ({
        let hit = pending_offset(m, a, f, Some(target), base).is_some();
        &&& seen.contains(target) ==> !hit
        &&& pending_width(m, a, f) == pending_width(n, b, g)
            + if hit { subtree_width(m, target) } else { 0nat }
    }),
    decreases f,
{
    hide(forest);
    hide(atomic);
    hide(node_width);
    if a.len() == 0 {
        assert(a == b);
    } else {
        frontier_bound(m, d, root, seen, a);
        let id = a.last();
        assert(a.contains(id));
        assert(!n.contains_key(target.0));
        if id == target {
            if b.contains(target) { assert(n.contains_key(target.0)); }
            let i = choose|i: int| 0 <= i < a.len() && a[i] == target && b == #[trigger] a.remove(i);
            assert(i == a.len() - 1);
            assert(b =~= a.drop_last());
            assert(a =~= b + seq![id]);
            stable(m, d, root, seen, a, f, m.dom().len());
            split(m, d, root, seen, b, seq![id], m.dom().len());
            preserve(m, d, root, seen, a, false);
            stable(m, d, root, seen.push(id), b, m.dom().len(), (f-1) as nat);
            assert(seen.push(id)[seen.len() as int] == target);
            assert(seen.push(id).contains(target));
            compare(m, n, d, e, root, target, seen.push(id), kept, b, b, (f-1) as nat, g, base);
        } else {
            if a != b {
                let i = choose|i: int| 0 <= i < a.len() && a[i] == target && b == #[trigger] a.remove(i);
                assert(i < a.len()-1);
                assert(b.last() == id);
            }
            assert(b.contains(id));
            frontier_bound(n, e, root, kept, b);
            let expand = !atomic(m[id.0].kind);
            preserve(m, d, root, seen, a, expand);
            paired_step(m, n, target, a, b);
            preserve(n, e, root, kept, b, expand);
            if seen.contains(target) {
                assert(seen.push(id)[seen.index_of(target)] == target);
                assert(seen.push(id).contains(target));
            }
            compare(m, n, d, e, root, target, seen.push(id), kept.push(id),
                advance(m, a, expand), advance(n, b, expand), (f-1) as nat, (g-1) as nat,
                base + node_width(m[id.0].kind));
        }
    }
}

pub(crate) proof fn after_cut(
    m: Tree, n: Tree, d: Rank, e: Rank, root: NodeId, target: NodeId,
)
    requires forest(m, d), forest(n, e), ordered(m, n, target),
        m.contains_key(target.0), n.contains_key(root.0),
    ensures subtree_width(m, root) == subtree_width(n, root)
        + if lookup(m, root, Some(target)).is_some() { subtree_width(m, target) } else { 0nat },
{
    assert(m.contains_key(root.0));
    assert forall|x: NodeId| #[trigger] seq![root].contains(x) implies x == root by {
        assert(seq![root][seq![root].index_of(x)] == root);
    }
    compare(m, n, d, e, root, target, seq![], seq![], seq![root], seq![root],
        m.dom().len(), n.dom().len(), 0);
}
}

verus! {
pub(crate) proof fn ancestor_rank(m: Tree, d: Rank, id: NodeId, block: NodeId)
    requires forest(m, d), m.contains_key(id.0),
        crate::ancestor::nearest(m, d, id) == Some(block),
    ensures m.contains_key(block.0), crate::ancestor::is_block(m[block.0].kind),
        block != id ==> d[block.0] < d[id.0],
    decreases d[id.0],
{
    if !crate::ancestor::is_block(m[id.0].kind) {
        let parent = m[id.0].parent.unwrap();
        assert(crate::forest::edge(m, parent.0, id, d));
        ancestor_rank(m, d, parent, block);
    }
}

// Tie the actual emitted range to the surviving block, including the
// absence of a record for zero-width or cursor-invisible subtrees.
fn remove_checked(
    doc: &mut crate::Document, id: NodeId, log: &mut Vec<crate::remap::Change>,
    Ghost(d): Ghost<Rank>,
) -> (removed: bool)
    requires old(doc).arena.indexed(), crate::forest::roots_match(old(doc).arena.nodes@, old(doc).blocks@),
        crate::offset::measurable(old(doc).arena.nodes@, d, id),
    ensures ({
        let m = old(doc).arena.nodes@;
        let n = final(doc).arena.nodes@;
        &&& removed == m.contains_key(id.0)
        &&& match crate::ancestor::nearest(m, d, id) {
            Some(block) if removed && block != id => {
                &&& n.contains_key(block.0)
                &&& if final(log)@.len() == old(log)@.len() {
                    subtree_width(n, block) == subtree_width(m, block)
                } else {
                    match final(log)@.last() {
                        crate::remap::Change::Delete { block: b, start, end } =>
                            b == block && start < end <= subtree_width(m, block)
                            && subtree_width(n, block) + (end - start) == subtree_width(m, block),
                        _ => false,
                    }
                }
            },
            _ => final(log)@ == old(log)@,
        }
    }),
{
    let removed = doc.remove_with_changes(id, log);
    proof {
        let m = old(doc).arena.nodes@;
        let n = doc.arena.nodes@;
        assert(forest(m, d));
        assert(log@ == crate::offset::deletion_log(m, d, id, old(log)@));
        if removed {
            if let Some(block) = crate::ancestor::nearest(m, d, id) {
                if block != id {
                    ancestor_rank(m, d, id, block);
                    crate::forest::exact_cut(m, n, d, id, block, d[block.0]);
                    assert(n.contains_key(block.0));
                }
            }
        }
    }
    removed
}
}

verus! {
// A supplied node starts childless. Reversing this insertion is an
// ordered cut even when the supplied ID was previously retired.
pub(crate) proof fn reverse_insert(
    m: Tree, n: Tree, d: Rank, e: Rank, id: NodeId, index: int,
)
    requires
        forest(m, d), forest(n, e), !m.contains_key(id.0),
        n[id.0].children@.len() == 0,
        match n[id.0].parent {
            None => n == m.insert(id.0, n[id.0]),
            Some(p) => {
                &&& m.contains_key(p.0)
                &&& n == m.insert(id.0, n[id.0]).insert(p.0, n[p.0])
                &&& n[p.0].parent == m[p.0].parent
                &&& n[p.0].kind == m[p.0].kind
                &&& 0 <= index <= m[p.0].children@.len()
                &&& n[p.0].children@ == m[p.0].children@.insert(index, id)
            },
        },
    ensures ordered(n, m, id), n.contains_key(id.0),
        subtree_width(n, id) == node_width(n[id.0].kind),
        forall|b: NodeId| #[trigger] m.contains_key(b.0) ==>
            subtree_width(n, b) == subtree_width(m, b)
                + if lookup(n, b, Some(id)).is_some() { node_width(n[id.0].kind) } else { 0nat },
{
    if let Some(p) = n[id.0].parent {
        let s = children(n, p.0);
        assert(s.no_duplicates());
        assert(s[index] == id);
        assert(s.remove(index) =~= children(m, p.0));
        crate::prune::erase(s, index);
    }
    assert(m.dom().subset_of(n.dom()));
    assert forall|k: u64| n.contains_key(k) implies (!#[trigger] m.contains_key(k) ==
        (k == id.0 || (n[k].parent.is_some() && !m.contains_key(n[k].parent.unwrap().0)))) by {
        if k != id.0 && n[k].parent.is_some() {
            assert(m[k].parent == n[k].parent);
            assert(crate::forest::edge(m, m[k].parent.unwrap().0, NodeId(k), d));
        }
    }
    assert(ordered(n, m, id));
    assert(n.dom().len() > 0) by {
        assert(n.dom().contains(id.0));
        assert(n.dom() != Set::<u64>::empty());
    }
    assert(advance(n, seq![id], !atomic(n[id.0].kind)) =~= Seq::<NodeId>::empty());
    reveal_with_fuel(pending_width, 2);
    assert(subtree_width(n, id) == node_width(n[id.0].kind));
    assert forall|b: NodeId| #[trigger] m.contains_key(b.0) implies
        subtree_width(n, b) == subtree_width(m, b)
            + if lookup(n, b, Some(id)).is_some() { node_width(n[id.0].kind) } else { 0nat } by {
        after_cut(n, m, e, d, b, id);
    }
}
}

verus! {
// The only pre-existing node whose children change is the parent.
// The path upward from it, including block kinds, is unchanged.
pub(crate) proof fn same_ancestor(
    m: Tree, n: Tree, d: Rank, e: Rank, id: NodeId, p: NodeId,
)
    requires
        forest(m, d), forest(n, e), m.contains_key(p.0),
        !m.contains_key(id.0), ordered(n, m, id),
        forall|k: u64| #[trigger] m.contains_key(k) ==> n[k].parent == m[k].parent,
    ensures crate::ancestor::nearest(m, d, p) == crate::ancestor::nearest(n, e, p),
    decreases d[p.0],
{
    assert(n.contains_key(p.0));
    if n[id.0].parent != Some(p) { assert(m[p.0] == n[p.0]); }
    assert(n[p.0].kind == m[p.0].kind);
    if let Some(q) = m[p.0].parent {
        assert(crate::forest::edge(m, q.0, p, d));
        assert(crate::forest::edge(n, q.0, p, e));
        same_ancestor(m, n, d, e, id, q);
    }
}
}
