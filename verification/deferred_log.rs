use crate::{
    Affinity, Document, NodeId, TextBlockPosition,
    destination::{available, complete},
    remap::{Change, admissible, failed_at, mappable, outcome, prefix, stranded, valid, valid_through},
    removals::{Pending, batch, chosen, finalized, keep, live_block, restored_text, retained},
    structural_width::fits, text::recorded, trace,
    transactions::{end, left, right},
    wrap::sound, wrapping::in_bounds,
};
use vstd::prelude::*;

verus! {
type Log = Seq<Change>;
type Logs = Seq<Log>;
type Rows = Seq<(NodeId, String)>;

proof fn unfiltered(pending: Pending, cs: Log, n: int)
    requires pending.valid(), pending.snapshots@.len() == 0, 0 <= n <= cs.len(),
    ensures retained(pending.starts@, cs, n) == cs.take(n),
    decreases n,
{
    if n > 0 {
        unfiltered(pending, cs, n-1);
        assert(keep(pending.starts@, cs[n-1], n-1));
        assert(cs.take(n-1).push(cs[n-1]) =~= cs.take(n));
    } else {
        assert(cs.take(0) =~= Seq::<Change>::empty());
    }
}

pub(crate) proof fn compose(x: Log, y: Log, p: TextBlockPosition)
    requires admissible(x, p), admissible(y, end(x, p)),
    ensures admissible(x+y, p), end(x+y, p) == end(y, end(x, p)),
{
    right(x, y, p, y.len() as int);
    assert forall|i: int| 0 <= i < (x+y).len() implies
        #[trigger] valid(prefix(x+y, p, i), (x+y)[i]) by {
        if i < x.len() {
            left(x, y, p, i);
            assert(valid(prefix(x, p, i), x[i]));
        } else {
            right(x, y, p, i-x.len());
            assert(valid(prefix(y, end(x, p), i-x.len()), y[i-x.len()]));
        }
    }
}

// Append the one diff for a restored block. Its entire new rendering
// has the width of the block in the committed tree.
proof fn diff(
    d: Document, p: TextBlockPosition, block: NodeId,
    before: String, after: String, x: Log, y: Log,
)
    requires
        fits(d, 0), admissible(x, p), before@.len() <= usize::MAX,
        restored_text(d.arena.nodes@, block, after),
        recorded(Some(TextBlockPosition { block, offset: 0, affinity: Affinity::Downstream }),
            before@, after@, x, y),
        end(x, p).block == block ==> end(x, p).offset <= before@.len(),
    ensures
        admissible(y, p), end(y, p).block == end(x, p).block,
        end(y, p).affinity == end(x, p).affinity,
        if end(x, p).block == block { in_bounds(d, end(y, p)) } else { end(y, p) == end(x, p) },
{
    let at = TextBlockPosition { block, offset: 0, affinity: Affinity::Downstream };
    let q = end(x, p);
    let delta = y.skip(x.len() as int);
    crate::mixed::delta(Some(at), before@, after@, x, y);
    if q.block == block {
        assert(live_block(d.arena.nodes@, block));
        trace::endpoint_after_records(q, at, before@, after@, delta, before@.len() as usize);
        trace::replacement_affinity(q, Some(at), before@, after@, delta);
    } else {
        trace::other_records(q, at, before@, after@, delta);
    }
    compose(x, delta, p);
}

spec fn seen(rows: Rows, n: int, block: NodeId) -> bool {
    exists|i: int| 0 <= i < n && #[trigger] rows[i].0 == block
}

proof fn visit(pending: Pending, n: int, block: NodeId)
    requires pending.valid(), 0 <= n < pending.snapshots@.len(),
    ensures ({
        let rows = pending.snapshots@;
        &&& seen(rows, n+1, block) == (seen(rows, n, block) || rows[n].0 == block)
        &&& rows[n].0 == block ==> !seen(rows, n, block)
    }),
{
    let rows = pending.snapshots@;
    if seen(rows, n, block) {
        let i = choose|i: int| 0 <= i < n && #[trigger] rows[i].0 == block;
        assert(rows[i].0 != rows[n].0);
    }
    if seen(rows, n+1, block) {
        let i = choose|i: int| 0 <= i < n+1 && #[trigger] rows[i].0 == block;
        if i < n { assert(seen(rows, n, block)); }
    }
}

spec fn saved_bound(pending: Pending, q: TextBlockPosition) -> bool {
    let rows = pending.snapshots@;
    forall|i: int| 0 <= i < rows.len() && #[trigger] rows[i].0 == q.block
        ==> q.offset <= rows[i].1@.len()
}

// The diffs for different snapshots have disjoint targets. The endpoint
// stays at its cutoff position until its own block's diff has been applied.
proof fn update_prefix(
    d: Document, pending: Pending, at: Option<TextBlockPosition>, init: Log,
    updates: Logs, deletions: Logs, p: TextBlockPosition, n: int,
)
    requires
        fits(d, 0), pending.valid(), admissible(init, p),
        batch(pending.snapshots@, d.arena.nodes@, at, init, updates, deletions),
        saved_bound(pending, end(init, p)), 0 <= n < updates.len(),
    ensures ({
        let q = end(init, p);
        let r = end(updates[n], p);
        &&& admissible(updates[n], p)
        &&& r.block == q.block && r.affinity == q.affinity
        &&& if live_block(d.arena.nodes@, q.block) && seen(pending.snapshots@, n, q.block) {
            in_bounds(d, r)
        } else { r == q }
    }),
    decreases n,
{
    if n > 0 {
        let rows = pending.snapshots@;
        let m = d.arena.nodes@;
        let i = n-1;
        let (block, before) = rows[i];
        let q = end(init, p);
        update_prefix(d, pending, at, init, updates, deletions, p, i);
        visit(pending, i, q.block);
        if live_block(m, block) {
            let pos = TextBlockPosition { block, offset: 0, affinity: Affinity::Downstream };
            let after = choose|s: String| #[trigger] restored_text(m, block, s)
                && recorded(Some(pos), before@, s@, updates[i], updates[n]);
            if block == q.block {
                assert(!seen(rows, i, block));
                assert(q.offset <= before@.len());
            }
            diff(d, p, block, before, after, updates[i], updates[n]);
        } else {
            assert(updates[n] == updates[i]);
        }
    }
}
}

verus! {
// Once a removal has no destination the mapping stops. All remaining
// records are removals too, so none can introduce an arithmetic failure.
spec fn safe(cs: Log, p: TextBlockPosition) -> bool {
    forall|i: int| 0 <= i < cs.len() ==>
        #[trigger] valid(prefix(cs, p, i), cs[i]) || stranded(prefix(cs, p, i), cs[i])
}

// Before a removal can fail, all preceding records must have been
// applicable. A failed endpoint reports its own original block.
spec fn reports(cs: Log, p: TextBlockPosition, block: NodeId) -> bool {
    forall|i: int| 0 <= i < cs.len() && valid_through(cs, p, i)
        && #[trigger] stranded(prefix(cs, p, i), cs[i]) ==> prefix(cs, p, i).block == block
}

proof fn no_failures(cs: Log, p: TextBlockPosition, block: NodeId)
    requires admissible(cs, p),
    ensures reports(cs, p, block),
{
    assert forall|i: int| 0 <= i < cs.len() && valid_through(cs, p, i)
        && #[trigger] stranded(prefix(cs, p, i), cs[i]) implies prefix(cs, p, i).block == block by {
        assert(valid(prefix(cs, p, i), cs[i]));
    }
}

proof fn append_removal(
    cs: Log, p: TextBlockPosition, block: NodeId, at: Option<TextBlockPosition>, original: NodeId,
)
    requires safe(cs, p), reports(cs, p, original),
        at.is_none() && admissible(cs, p) ==> end(cs, p).block == original,
    ensures ({
        let next = cs.push(Change::RemoveBlock { block, into: at });
        let q = end(cs, p);
        let r = end(next, p);
        &&& safe(next, p) && reports(next, p, original)
        &&& admissible(next, p) == (admissible(cs, p) && (q.block != block || at.is_some()))
        &&& admissible(next, p) ==> if q.block == block {
            r.block == at.unwrap().block && r.offset == at.unwrap().offset && r.affinity == q.affinity
        } else { r == q }
    }),
{
    let c = Change::RemoveBlock { block, into: at };
    let next = cs.push(c);
    let n = cs.len() as int;
    assert(next =~= cs + seq![c]);
    left(cs, seq![c], p, n);
    assert forall|i: int| 0 <= i < n implies
        #[trigger] prefix(next, p, i) == prefix(cs, p, i) by {
        left(cs, seq![c], p, i);
    }
    assert forall|i: int| 0 <= i < next.len() && valid_through(next, p, i)
        && #[trigger] stranded(prefix(next, p, i), next[i]) implies
        prefix(next, p, i).block == original by {
        assert forall|j: int| 0 <= j < i implies #[trigger] valid(prefix(cs, p, j), cs[j]) by {
            assert(valid(prefix(next, p, j), next[j]));
        }
        if i < n {
            assert(valid_through(cs, p, i));
            assert(stranded(prefix(cs, p, i), cs[i]));
        } else {
            assert(admissible(cs, p));
        }
    }
    assert forall|i: int| 0 <= i < next.len() implies
        #[trigger] valid(prefix(next, p, i), next[i]) || stranded(prefix(next, p, i), next[i]) by {
        if i < n {
            assert(valid(prefix(cs, p, i), cs[i]) || stranded(prefix(cs, p, i), cs[i]));
        }
    }
    if admissible(next, p) {
        assert forall|i: int| 0 <= i < n implies #[trigger] valid(prefix(cs, p, i), cs[i]) by {
            assert(valid(prefix(next, p, i), next[i]));
        }
        assert(valid(prefix(next, p, n), next[n]));
    } else if admissible(cs, p) && valid(end(cs, p), c) {
        assert forall|i: int| 0 <= i < next.len() implies
            #[trigger] valid(prefix(next, p, i), next[i]) by {
            if i < n { assert(valid(prefix(cs, p, i), cs[i])); }
        }
    }
}

proof fn removal_prefix(
    d: Document, pending: Pending, at: Option<TextBlockPosition>, init: Log,
    updates: Logs, deletions: Logs, p: TextBlockPosition, n: int,
)
    requires
        pending.valid(), batch(pending.snapshots@, d.arena.nodes@, at, init, updates, deletions),
        at.is_some() ==> live_block(d.arena.nodes@, at.unwrap().block),
        admissible(updates.last(), p), 0 <= n < updates.len(),
    ensures ({
        let cs = updates.last() + deletions[n];
        let q = end(updates.last(), p);
        let r = end(cs, p);
        let lost = !live_block(d.arena.nodes@, q.block) && seen(pending.snapshots@, n, q.block);
        &&& safe(cs, p) && reports(cs, p, q.block)
        &&& admissible(cs, p) == (!lost || at.is_some())
        &&& admissible(cs, p) ==> if lost {
            r.block == at.unwrap().block && r.offset == at.unwrap().offset && r.affinity == q.affinity
        } else { r == q }
    }),
    decreases n,
{
    let rows = pending.snapshots@;
    let m = d.arena.nodes@;
    let q = end(updates.last(), p);
    if n > 0 {
        let i = n-1;
        let block = rows[i].0;
        removal_prefix(d, pending, at, init, updates, deletions, p, i);
        visit(pending, i, q.block);
        if !live_block(m, block) {
            let prior = updates.last() + deletions[i];
            assert(updates.last() + deletions[n] =~=
                prior.push(Change::RemoveBlock { block, into: at }));
            append_removal(prior, p, block, at, q.block);
            if at.is_some() { assert(at.unwrap().block != block); }
        } else {
            assert(deletions[n] == deletions[i]);
        }
    } else {
        assert(updates.last() + deletions[0] =~= updates.last());
        no_failures(updates.last(), p, q.block);
    }
}
}

verus! {
pub(crate) proof fn finish(
    d: Document, pending: Pending, prior: Log, out: Log, p: TextBlockPosition,
)
    requires
        sound(d), fits(d, 0), pending.valid(), finalized(d, pending, prior, out),
        ({
            let base = retained(pending.starts@, prior, prior.len() as int);
            let q = end(base, p);
            &&& admissible(base, p)
            &&& q.block == p.block && q.affinity == p.affinity
            &&& if pending.starts@.contains_key(p.block.0) {
                forall|i: int| 0 <= i < pending.snapshots@.len()
                    && #[trigger] pending.snapshots@[i].0 == p.block
                    ==> q.offset <= pending.snapshots@[i].1@.len()
            } else { in_bounds(d, q) }
        }),
    ensures
        mappable(out, p), admissible(out, p) == available(d),
        forall|id: NodeId| #[trigger] outcome(out, p, Err(id)) ==> id == p.block,
        admissible(out, p) ==> {
            let r = end(out, p);
            &&& in_bounds(d, r) && r.affinity == p.affinity
            &&& live_block(d.arena.nodes@, p.block) ==> r.block == p.block
            &&& !live_block(d.arena.nodes@, p.block) ==> r.offset == 0
            &&& !live_block(d.arena.nodes@, p.block) ==> chosen(d.arena.nodes@, d.blocks@,
                Some(TextBlockPosition { block: r.block, offset: 0, affinity: Affinity::Downstream }))
        },
{
    let rows = pending.snapshots@;
    let n = rows.len() as int;
    let base = retained(pending.starts@, prior, prior.len() as int);
    let q = end(base, p);
    let m = d.arena.nodes@;
    if n == 0 {
        unfiltered(pending, prior, prior.len() as int);
        assert(prior.take(prior.len() as int) =~= prior);
        assert(!pending.starts@.contains_key(p.block.0));
        assert(live_block(m, p.block));
        return;
    }

    let (at, updates, deletions) = choose|at: Option<TextBlockPosition>, updates: Logs, deletions: Logs|
        chosen(m, d.blocks@, at)
        && #[trigger] batch(rows, m, at, base, updates, deletions)
        && updates.len() == n + 1
        && out == updates.last() + deletions.last();
    complete(d, at);
    if pending.starts@.contains_key(p.block.0) {
        let i = choose|i: int| 0 <= i < n && #[trigger] rows[i].0.0 == p.block.0;
        assert(rows[i].0 == p.block);
        assert(seen(rows, n, p.block));
    } else {
        assert(live_block(m, p.block));
    }
    assert forall|i: int| 0 <= i < n && #[trigger] rows[i].0 == q.block implies
        q.offset <= rows[i].1@.len() by {
        assert(rows[i].0.0 == p.block.0);
        assert(pending.starts@.contains_key(p.block.0));
    }
    update_prefix(d, pending, at, base, updates, deletions, p, n);
    removal_prefix(d, pending, at, base, updates, deletions, p, n);
    assert(reports(out, p, p.block));
    assert forall|id: NodeId| #[trigger] outcome(out, p, Err(id)) implies id == p.block by {
        let i = choose|i: int| #[trigger] failed_at(out, p, id, i);
        assert(stranded(prefix(out, p, i), out[i]));
    }
    if live_block(m, p.block) {
        assert(available(d));
        assert(in_bounds(d, end(updates.last(), p)));
    } else if at.is_some() {
        assert(live_block(m, end(out, p).block));
        assert(at == Some(TextBlockPosition { block: end(out, p).block, offset: 0, affinity: Affinity::Downstream }));
    }
    assert(safe(out, p));
}
}
