use crate::{
    Document, Edit, NodeId, assigned_prefix::cursor, cursor::subtree_width,
    mixed::origin, mutation::{advance, changed, member, permitted, ready}, remap::Change,
    removals::{finalized, live_block, readable}, stage::{completed, prefix},
    structural_width::{budget, copied, cost, fits},
    tree::{Staged, same_nodes}, wrap::{EditHandler, sound},
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn batch(doc: Document, xs: Seq<Edit>) -> bool {
    sound(doc) && fits(doc, budget(xs, 0)) && shape(xs)
}

pub(crate) open spec fn shape(xs: Seq<Edit>) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> member(#[trigger] xs[i])
}

// Only wrapping consumes implicit IDs. InsertNode has its own explicit
// allocation rule, including the case where a node moves within the batch.
pub(crate) proof fn no_wrap(xs: Seq<Edit>, n: int)
    requires shape(xs), 0 <= n <= xs.len(),
    ensures crate::wrapping::budget(xs, n) == 0,
    decreases n,
{
    if n > 0 {
        assert(member(xs[n-1]));
        no_wrap(xs, n-1);
    }
}

pub(crate) proof fn narrow(s: Staged, room: nat, needed: nat)
    requires ready(s, room), needed <= room,
    ensures ready(s, needed),
{
    let m = s.document.arena.nodes@;
    assert forall|b: NodeId| #[trigger] live_block(m, b) implies
        subtree_width(m, b) + needed <= usize::MAX by {
        assert(subtree_width(m, b) + room <= usize::MAX);
    }
}

// The staging callback shares its text writer with typing and wraps.
// Recover the same width, pending-cut and log invariants for that path.
proof fn write<H: EditHandler>(a: Staged, b: Staged, e: Edit)
    requires ready(a, cost(e)), e is ReplaceNodeText,
        Staged::apply::<H>.ensures((a, e), Ok(b)),
    ensures changed(a, b, e),
{
    let x = a.changes@;
    let y = b.changes@;
    let delta = y.skip(x.len() as int);
    let m = a.document.arena.nodes@;
    assert(crate::trace::write_result(a.document, b.document, e, Some(delta)));
    if let Edit::ReplaceNodeText { node, text } = e {
        let d = choose|d: Map<u64, nat>| #[trigger] crate::forest::forest(m, d);
        let at = crate::offset::location(m, d, node);
        let v = crate::text::field(m[node.0].kind).unwrap()@;
        assert(crate::text::recorded(at, v, text@, seq![], delta));
        if let Some(pos) = at {
            let (p, s) = choose|p: usize, s: usize|
                #[trigger] crate::remap::common_ends(v, text@, p as int, s as int)
                && delta == crate::remap::replacement_records(seq![], pos, p,
                    (v.len()-p) as usize, (text@.len()-p) as usize, s);
        }
        assert(delta.len() <= 2);
    }
    assert(b.removed_blocks.bounded(y.len()));
    assert forall|rest: nat| #[trigger] fits(a.document, cost(e) + rest)
        implies fits(b.document, rest) by {
        crate::structural_width::written(a.document, b.document, e, delta, rest);
    }
    assert forall|rest: nat| #[trigger] ready(a, cost(e)+rest) implies ready(b, rest) by {
        assert(fits(a.document, cost(e)+rest));
    }
}

proof fn reachable<H: EditHandler>(initial: Staged, xs: Seq<Edit>, states: Seq<Staged>, i: int)
    requires
        ready(initial, budget(xs, 0)),
        forall|j: int| 0 <= j < xs.len() ==> member(#[trigger] xs[j]),
        prefix(initial, xs, Staged::apply::<H>, states), 0 <= i < states.len(),
    ensures
        ready(states[i], budget(xs, i)),
        states[i].document.arena.next_id == cursor(initial.document.arena.next_id, xs, i),
        i > 0 ==> changed(states[i-1], states[i], xs[i-1]),
        i < xs.len() ==> Staged::apply::<H>.requires((states[i], xs[i])),
    decreases i,
{
    if i > 0 {
        reachable::<H>(initial, xs, states, i-1);
        let a = states[i-1];
        let b = states[i];
        let e = xs[i-1];
        assert(member(e));
        assert(Staged::apply::<H>.ensures((a, e), Ok(b)));
        assert(budget(xs, i-1) == cost(e) + budget(xs, i));
        if e is ReplaceNodeText {
            narrow(a, budget(xs, i-1), cost(e));
            write::<H>(a, b, e);
        }
        assert(changed(a, b, e));
        assert(ready(a, cost(e) + budget(xs, i)));
        assert(ready(b, budget(xs, i)));
        assert(advance(a.document.arena.next_id, e) == cursor(initial.document.arena.next_id, xs, i));
    }
    if i < xs.len() {
        assert(member(xs[i]));
        assert(budget(xs, i) == cost(xs[i]) + budget(xs, i+1));
        narrow(states[i], budget(xs, i), cost(xs[i]));
    }
}

pub(crate) proof fn path<H: EditHandler>(
    doc: Document, initial: Staged, xs: Seq<Edit>, states: Seq<Staged>,
)
    requires
        batch(doc, xs), same_nodes(doc, initial.document),
        initial.document.blocks@ == doc.blocks@, initial.document.arena.next_id == doc.arena.next_id,
        sound(initial.document), initial.changes@.len() == 0,
        initial.removed_blocks.bounded(0), initial.removed_blocks.snapshots@.len() == 0,
        prefix(initial, xs, Staged::apply::<H>, states),
    ensures
        forall|i: int| 0 <= i < states.len()-1 ==> changed(states[i], states[i+1], #[trigger] xs[i]),
        ready(states.last(), budget(xs, states.len()-1)),
        states.last().document.arena.next_id == cursor(doc.arena.next_id, xs, states.len()-1),
        states.len()-1 < xs.len() ==> Staged::apply::<H>.requires((states.last(), xs[states.len()-1])),
        states.len()-1 == xs.len() ==> Staged::finish.requires((states.last(),)),
{
    copied(doc, initial.document, budget(xs, 0));
    assert(ready(initial, budget(xs, 0)));
    assert forall|i: int| 0 <= i < states.len()-1 implies
        changed(states[i], states[i+1], #[trigger] xs[i]) by {
        reachable::<H>(initial, xs, states, i+1);
    }
    let n = states.len()-1;
    reachable::<H>(initial, xs, states, n);
    if n == xs.len() {
        assert(readable(states.last().document.arena));
    }
}

pub(crate) open spec fn trace(
    doc: Document, xs: Seq<Edit>, states: Seq<Staged>, result: Option<(Document, Seq<Change>)>,
) -> bool {
    let n = states.len()-1;
    let last = states.last();
    &&& 0 <= n <= xs.len()
    &&& origin(doc, states[0])
    &&& forall|i: int| 0 <= i < n ==> changed(states[i], states[i+1], #[trigger] xs[i])
    &&& match result {
        None => n < xs.len() && !permitted(last.document, xs[n]),
        Some((b, cs)) => n == xs.len() && b == last.document
            && finalized(b, last.removed_blocks, last.changes@, cs),
    }
}

pub(crate) open spec fn outcome(
    doc: Document, xs: Seq<Edit>, result: Option<(Document, Seq<Change>)>,
) -> bool {
    &&& exists|states: Seq<Staged>| #[trigger] trace(doc, xs, states, result)
    &&& match result {
        None => true,
        Some((b, _)) => sound(b) && b.arena.next_id == cursor(doc.arena.next_id, xs, xs.len() as int),
    }
}

proof fn reserved(xs: Seq<Edit>, states: Seq<Staged>, n: int, rest: nat)
    requires
        0 <= n < states.len() <= xs.len() + 1,
        fits(states[0].document, budget(xs, 0) + rest),
        forall|i: int| 0 <= i < states.len()-1 ==> changed(states[i], states[i+1], #[trigger] xs[i]),
    ensures fits(states[n].document, budget(xs, n) + rest),
    decreases n,
{
    if n > 0 {
        reserved(xs, states, n-1, rest);
        assert(changed(states[n-1], states[n], xs[n-1]));
        assert(budget(xs, n-1) == cost(xs[n-1]) + budget(xs, n));
        assert(fits(states[n-1].document, cost(xs[n-1]) + (budget(xs, n) + rest)));
    }
}

pub(crate) proof fn remaining(a: Document, b: Document, xs: Seq<Edit>, cs: Seq<Change>, rest: nat)
    requires sound(a), fits(a, budget(xs, 0) + rest), outcome(a, xs, Some((b, cs))),
    ensures fits(b, rest),
{
    let states = choose|states: Seq<Staged>| #[trigger] trace(a, xs, states, Some((b, cs)));
    copied(a, states[0].document, budget(xs, 0) + rest);
    reserved(xs, states, xs.len() as int, rest);
    assert(budget(xs, xs.len() as int) == 0);
}

pub(crate) proof fn conclude<H: EditHandler>(
    doc: Document, initial: Staged, xs: Seq<Edit>, states: Seq<Staged>,
    result: Result<(Document, Vec<Change>), H::Error>,
)
    requires
        batch(doc, xs), same_nodes(doc, initial.document),
        initial.document.blocks@ == doc.blocks@, initial.document.arena.next_id == doc.arena.next_id,
        sound(initial.document), initial.changes@.len() == 0,
        initial.removed_blocks.bounded(0), initial.removed_blocks.snapshots@.len() == 0,
        completed(initial, xs, Staged::apply::<H>, Staged::finish, states, result),
    ensures outcome(doc, xs, match result { Ok((b, cs)) => Some((b, cs@)), Err(_) => None }),
{
    path::<H>(doc, initial, xs, states);
    assert(origin(doc, states[0]));
    match result {
        Ok((b, cs)) => {
            assert(Staged::finish.ensures((states.last(),), (b, cs)));
            assert(trace(doc, xs, states, Some((b, cs@))));
        },
        Err(error) => {
            let e = xs[states.len()-1];
            assert(member(e));
            assert(Staged::apply::<H>.ensures((states.last(), e), Err(error)));
            assert(!permitted(states.last().document, e));
            assert(trace(doc, xs, states, None));
        },
    }
}
}

verus! {
// With a selection, the single-write path updates a private copy. An
// invalid target must fail. On success the exact field write and its log
// agree with the copy, and every saved position maps from the original.
pub(crate) open spec fn lone(a: Document, b: Document, e: Edit, r: Option<Seq<Change>>) -> bool {
    &&& r.is_some() == permitted(a, e)
    &&& match r {
        None => a == b,
        Some(log) => {
            &&& sound(b) && crate::mixed::maps(a, b, log)
            &&& exists|copy: Document| sound(copy) && same_nodes(a, copy)
                && copy.blocks@ == a.blocks@ && copy.arena.next_id == a.arena.next_id
                && #[trigger] crate::trace::write_result(copy, b, e, Some(log))
        },
    }
}

pub(crate) proof fn target(a: Document, xs: Seq<Edit>)
    requires batch(a, xs), crate::trace::single_replace(xs), permitted(a, xs[0]),
    ensures crate::mixed::available(a, xs[0]),
{
    assert(budget(xs, 1) == 0);
    if let Edit::ReplaceNodeText { node, text } = xs[0] {
        crate::structural_width::available(a, node, text);
    }
}
}
