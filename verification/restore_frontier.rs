use crate::order::{Order, insert, order};
use crate::restore_model::{Slots, Walk, live_before, original};
use crate::snapshot_shape::children;
use crate::{Document, NodeId};
use vstd::prelude::*;

verus! {
type Parent = Option<NodeId>;

// Projection keeps the order of one sibling list even while the decoder
// temporarily visits children of an earlier sibling.
pub(crate) open spec fn project(todo: Slots, p: Parent) -> Slots
    decreases todo.len(),
{
    if todo.len() == 0 { seq![] } else {
        let rest = project(todo.skip(1), p);
        if todo[0].0 == p { seq![todo[0]] + rest } else { rest }
    }
}

pub(crate) open spec fn total(src: Document, ids: Walk, p: Parent) -> nat {
    if live_before(p, ids.len() as int) { order(src)[original(ids, p)].len() } else { 0 }
}

pub(crate) open spec fn suffix(src: Document, ids: Walk, todo: Slots, q: Order, p: Parent) -> bool {
    let n = total(src, ids, p);
    &&& q[p].len() <= n <= u32::MAX
    &&& project(todo, p) == children(p, n as u32).skip(q[p].len() as int)
}

pub(crate) open spec fn frontier(src: Document, ids: Walk, todo: Slots, q: Order) -> bool {
    forall|p: Parent| #[trigger] suffix(src, ids, todo, q, p)
}

proof fn prepend(xs: Slots, todo: Slots, parent: Parent, p: Parent)
    requires forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]).0 == parent,
    ensures project(xs + todo, p) == if parent == p { xs + project(todo, p) } else { project(todo, p) },
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(xs + todo =~= todo);
        assert(xs + project(todo, p) =~= project(todo, p));
    } else {
        let tail = xs.skip(1);
        assert forall|i: int| 0 <= i < tail.len() implies (#[trigger] tail[i]).0 == parent by {
            assert(tail[i] == xs[i+1]);
        }
        prepend(tail, todo, parent, p);
        assert((xs + todo).skip(1) =~= tail + todo);
        assert((xs + todo)[0] == xs[0]);
        assert(seq![xs[0]] + (tail + project(todo, p)) =~= xs + project(todo, p));
    }
}

pub(crate) proof fn start(src: Document, q: Order)
    requires src.blocks@.len() <= u32::MAX, forall|p: Parent| (#[trigger] q[p]).len() == 0,
    ensures frontier(src, seq![], children(None, src.blocks@.len() as u32), q),
{
    let roots = children(None, src.blocks@.len() as u32);
    assert(roots + seq![] =~= roots);
    assert forall|p: Parent| #[trigger] suffix(src, seq![], roots, q, p) by {
        prepend(roots, seq![], None, p);
        assert(q[p].len() == 0);
        if p.is_none() {
            assert(total(src, seq![], p) == src.blocks@.len());
            assert(roots.skip(0) =~= roots);
        } else {
            assert(total(src, seq![], p) == 0);
            assert(children(p, 0).skip(0) =~= seq![]);
        }
    }
}

pub(crate) proof fn head(src: Document, ids: Walk, todo: Slots, q: Order)
    requires frontier(src, ids, todo, q), todo.len() > 0,
    ensures ({
        let (p, k) = todo[0];
        &&& live_before(p, ids.len() as int)
        &&& k == q[p].len()
        &&& k < order(src)[original(ids, p)].len()
    }),
{
    let p = todo[0].0;
    assert(suffix(src, ids, todo, q, p));
    assert(project(todo, p).len() > 0);
    assert(project(todo, p)[0] == todo[0]);
    assert(q[p].len() < total(src, ids, p));
    assert(children(p, total(src, ids, p) as u32)[q[p].len() as int] == todo[0]);
}

pub(crate) proof fn done(src: Document, ids: Walk, todo: Slots, q: Order, p: Parent)
    requires frontier(src, ids, todo, q), todo.len() == 0, live_before(p, ids.len() as int),
    ensures q[p].len() == order(src)[original(ids, p)].len(),
{
    assert(suffix(src, ids, todo, q, p));
    assert(project(todo, p).len() == 0);
}

pub(crate) proof fn fresh(src: Document, ids: Walk, todo: Slots, q: Order)
    requires frontier(src, ids, todo, q), ids.len() < u32::MAX,
    ensures q[Some(NodeId(ids.len() as u64))].len() == 0,
{
    let p = Some(NodeId(ids.len() as u64));
    assert(suffix(src, ids, todo, q, p));
    assert(!live_before(p, ids.len() as int));
}

pub(crate) proof fn advance(src: Document, ids: Walk, todo: Slots, q: Order, id: NodeId)
    requires frontier(src, ids, todo, q), todo.len() > 0, ids.len() < u32::MAX,
        src.arena.nodes@.contains_key(id.0), src.arena.nodes@[id.0].children@.len() <= u32::MAX,
    ensures frontier(src, ids.push(id),
        children(Some(NodeId(ids.len() as u64)), src.arena.nodes@[id.0].children@.len() as u32)
            + todo.skip(1),
        insert(q, todo[0].0, todo[0].1 as int, NodeId(ids.len() as u64))),
{
    head(src, ids, todo, q);
    let (parent, index) = todo[0];
    let child = NodeId(ids.len() as u64);
    let count = src.arena.nodes@[id.0].children@.len() as u32;
    let added = children(Some(child), count);
    let rest = todo.skip(1);
    let next = insert(q, parent, index as int, child);
    assert(parent != Some(child));
    assert forall|p: Parent| #[trigger] suffix(src, ids.push(id), added + rest, next, p) by {
        assert(suffix(src, ids, todo, q, p));
        prepend(added, rest, Some(child), p);
        if p == Some(child) {
            assert(total(src, ids, p) == 0);
            assert(project(rest, p) =~= seq![]);
            assert(original(ids.push(id), p) == Some(id));
            assert(total(src, ids.push(id), p) == count);
            assert(project(added + rest, p) =~= added.skip(0));
        } else {
            if let Some(a) = p {
                if a.0 < ids.len() { assert(ids.push(id)[a.0 as int] == ids[a.0 as int]); }
            }
            assert(total(src, ids.push(id), p) == total(src, ids, p));
            if p == parent {
                let all = children(p, total(src, ids, p) as u32);
                assert(next[p].len() == q[p].len() + 1);
                assert(project(rest, p) =~= project(todo, p).skip(1));
                assert(project(rest, p) =~= all.skip(next[p].len() as int));
            } else {
                assert(next[p] == q[p]);
                assert(project(rest, p) == project(todo, p));
            }
        }
    }
}
}
