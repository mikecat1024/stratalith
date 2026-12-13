use crate::{
    BlockSpan, Document, Edit, NodeId, TextBlockPosition, deferred_log, destination::available,
    mixed::origin, mutation::{changed, ready}, node_capture, node_delta,
    pruned_log::{filter, simple}, remap::{Change, admissible, mappable},
    removals::live_block, structural_batch::{batch, narrow, outcome, trace},
    structural_width::{budget, copied, cost}, transactions::end, validation::{valid_span, span_bounds},
    tree::{Staged, copy_structure}, wrapping::{in_bounds, preserve_positions},
};
use vstd::prelude::*;

verus! {
type Log = Seq<Change>;

// Before the first removal the endpoint follows the live block. A cut
// freezes its coordinates in that block's first saved rendering until
// finalization decides between a diff and a fallback.
spec fn cutoff(s: Staged, id: NodeId) -> int {
    if s.removed_blocks.starts@.contains_key(id.0) {
        s.removed_blocks.starts@[id.0] as int
    } else { s.changes@.len() as int }
}

spec fn tracked(s: Staged, p: TextBlockPosition) -> bool {
    let n = cutoff(s, p.block);
    let log = s.changes@.take(n);
    let q = end(log, p);
    let saved = s.removed_blocks.snapshots@;
    &&& simple(s.changes@)
    &&& 0 <= n <= s.changes@.len()
    &&& admissible(log, p)
    &&& q.block == p.block && q.affinity == p.affinity
    &&& if s.removed_blocks.starts@.contains_key(p.block.0) {
        forall|i: int| 0 <= i < saved.len() && #[trigger] saved[i].0 == p.block ==>
            q.offset <= saved[i].1@.len()
    } else { in_bounds(s.document, q) }
}

proof fn frozen(a: Staged, b: Staged, e: Edit, p: TextBlockPosition)
    requires changed(a, b, e), ready(a, cost(e)), ready(b, 0), tracked(a, p),
        a.removed_blocks.starts@.contains_key(p.block.0),
        simple(b.changes@), a.changes@.len() <= b.changes@.len(),
        b.changes@.take(a.changes@.len() as int) == a.changes@,
    ensures tracked(b, p),
{
    hide(changed);
    node_capture::keep(a, b, e, p.block);
    let n = cutoff(a, p.block);
    assert(cutoff(b, p.block) == n);
    assert(b.changes@.take(n) =~= a.changes@.take(n));
    let x = a.removed_blocks.snapshots@;
    let y = b.removed_blocks.snapshots@;
    let j = choose|j: int| 0 <= j < x.len() && #[trigger] x[j].0.0 == p.block.0;
    assert(y[j] == x[j]);
    let q = end(b.changes@.take(n), p);
    assert(q.offset <= x[j].1@.len());
    assert forall|i: int| 0 <= i < y.len() && #[trigger] y[i].0 == p.block
        implies q.offset <= y[i].1@.len() by {
        if i < j { assert(y[i].0 != y[j].0); }
        if j < i { assert(y[j].0 != y[i].0); }
    }
}

proof fn advance(a: Staged, b: Staged, e: Edit, p: TextBlockPosition)
    requires changed(a, b, e), ready(a, cost(e)), tracked(a, p),
    ensures tracked(b, p),
{
    node_delta::extends(a, b, e);
    let xs = a.changes@;
    let ys = b.changes@;
    let n = xs.len() as int;
    assert(ready(a, cost(e) + 0));
    assert(ready(b, 0));
    assert forall|i: int| 0 <= i < ys.len() implies match #[trigger] ys[i] {
        Change::Insert { .. } => true,
        Change::Delete { start, end, .. } => start <= end,
        _ => false,
    } by {
        if i < n { assert(ys[i] == xs[i]); }
    }
    if a.removed_blocks.starts@.contains_key(p.block.0) {
        frozen(a, b, e, p);
        return;
    }
    assert(xs.take(n) =~= xs);
    let q = end(xs, p);
    assert(in_bounds(a.document, q));
    node_capture::advance(a, b, e, p.block);
    if b.removed_blocks.starts@.contains_key(p.block.0) {
        assert(cutoff(b, p.block) == n);
        let saved = b.removed_blocks.snapshots@;
        assert forall|i: int| 0 <= i < saved.len() && #[trigger] saved[i].0 == p.block
            implies q.offset <= saved[i].1@.len() by {
            assert(saved[i].1@.len() == crate::cursor::subtree_width(a.document.arena.nodes@, p.block));
        }
    } else {
        node_delta::advance(a, b, e, q);
        let tail = ys.skip(n);
        deferred_log::compose(xs, tail, p);
        assert(ys =~= xs + tail);
        assert(ys.take(ys.len() as int) =~= ys);
        assert(in_bounds(b.document, end(tail, q)));
    }
}

proof fn follow(a: Document, xs: Seq<Edit>, states: Seq<Staged>, p: TextBlockPosition, n: int)
    requires
        batch(a, xs), in_bounds(a, p), origin(a, states[0]),
        states.len() == xs.len()+1, 0 <= n <= xs.len(),
        forall|i: int| 0 <= i < xs.len() ==> changed(states[i], states[i+1],#[trigger] xs[i]),
    ensures ready(states[n], budget(xs, n)), tracked(states[n], p),
    decreases n,
{
    if n == 0 {
        let s = states[0];
        copy_structure(a, s.document);
        preserve_positions(a, s.document);
        copied(a, s.document, budget(xs, 0));
        assert(!s.removed_blocks.starts@.contains_key(p.block.0));
        assert(cutoff(s, p.block) == 0);
    } else {
        follow(a, xs, states, p, n-1);
        let e = xs[n-1];
        let prior = states[n-1];
        assert(changed(prior, states[n], e));
        assert(budget(xs, n-1) == cost(e) + budget(xs, n));
        narrow(prior, budget(xs, n-1), cost(e));
        advance(prior, states[n], e, p);
        assert(ready(prior, cost(e)+budget(xs, n)));
    }
}
}

verus! {
pub(crate) open spec fn mapped(b: Document, cs: Log, p: TextBlockPosition) -> bool {
    let q = end(cs, p);
    &&& mappable(cs, p)
    &&& admissible(cs, p) == available(b)
    &&& forall|id: NodeId| #[trigger] crate::remap::outcome(cs, p, Err(id)) ==> id == p.block
    &&& admissible(cs, p) ==> {
        &&& in_bounds(b, q) && q.affinity == p.affinity
        &&& if live_block(b.arena.nodes@, p.block) { q.block == p.block } else {
            &&& q.offset == 0
            &&& crate::removals::chosen(b.arena.nodes@, b.blocks@, Some(TextBlockPosition {
                block: q.block, offset: 0, affinity: crate::Affinity::Downstream,
            }))
        }
    }
}

pub(crate) proof fn position(a: Document, xs: Seq<Edit>, b: Document, cs: Log, p: TextBlockPosition)
    requires batch(a, xs), outcome(a, xs, Some((b, cs))), in_bounds(a, p),
    ensures mapped(b, cs, p),
{
    let states = choose|states: Seq<Staged>| #[trigger] trace(a, xs, states, Some((b, cs)));
    let last = states.last();
    follow(a, xs, states, p, xs.len() as int);
    assert(budget(xs, xs.len() as int) == 0);
    filter(last.removed_blocks.starts@, last.changes@, p, cutoff(last, p.block));
    deferred_log::finish(b, last.removed_blocks, last.changes@, cs, p);
}

// Rejection can precede staging, stop at a disallowed edit or follow
// successful staging when there is no text block left for a selection.
pub(crate) open spec fn selected(
    a: Document, b: Document, xs: Seq<Edit>, before: BlockSpan, after: BlockSpan, result: Option<Log>,
) -> bool {
    match result {
        None => {
            &&& b == a && after == before
            &&& !valid_span(a, before) || outcome(a, xs, None)
                || exists|d: Document, cs: Log| #[trigger] outcome(a, xs, Some((d, cs))) && !available(d)
        },
        Some(cs) => {
            &&& valid_span(a, before) && valid_span(b, after)
            &&& outcome(a, xs, Some((b, cs))) && available(b)
            &&& mapped(b, cs, before.anchor) && mapped(b, cs, before.focus)
            &&& after.anchor == end(cs, before.anchor) && after.focus == end(cs, before.focus)
        },
    }
}
}

verus! {
pub(crate) proof fn check(a: Document, xs: Seq<Edit>, s: BlockSpan)
    requires batch(a, xs),
    ensures crate::validation::checkable(a, s),
{
    span_bounds(a, s);
    let m = a.arena.nodes@;
    if live_block(m, s.anchor.block) {
        assert(crate::cursor::subtree_width(m, s.anchor.block) + budget(xs, 0) <= usize::MAX);
    }
    if live_block(m, s.focus.block) {
        assert(crate::cursor::subtree_width(m, s.focus.block) + budget(xs, 0) <= usize::MAX);
    }
}

pub(crate) proof fn endpoints(
    a: Document, xs: Seq<Edit>, b: Document, cs: Log, s: BlockSpan,
)
    requires batch(a, xs), outcome(a, xs, Some((b, cs))), valid_span(a, s),
    ensures crate::commit::ready(cs, s), mapped(b, cs, s.anchor), mapped(b, cs, s.focus),
{
    span_bounds(a, s);
    position(a, xs, b, cs, s.anchor);
    position(a, xs, b, cs, s.focus);
}

pub(crate) proof fn rejected(
    a: Document, xs: Seq<Edit>, b: Document, cs: Log, s: BlockSpan, id: NodeId,
)
    requires
        outcome(a, xs, Some((b, cs))), mapped(b, cs, s.anchor), mapped(b, cs, s.focus),
        crate::commit::mapped(cs, s, Err(id)),
    ensures selected(a, a, xs, s, s, None),
{
    assert(!available(b));
    assert(exists|d: Document, log: Log| #[trigger] outcome(a, xs, Some((d, log))) && !available(d));
}
}
