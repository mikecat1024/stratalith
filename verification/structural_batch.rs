use crate::{
    Document, Edit, NodeId, assigned_prefix::cursor, cursor::subtree_width,
    mixed::origin, mutation::{advance, changed, node_edit, permitted, ready}, remap::Change,
    removals::{finalized, live_block, readable}, stage::{completed, prefix},
    structural_width::{budget, copied, cost, fits},
    tree::{Staged, same_nodes}, wrap::{EditHandler, sound},
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn batch(doc: Document, xs: Seq<Edit>) -> bool {
    &&& sound(doc)
    &&& fits(doc, budget(xs, 0))
    &&& forall|i: int| 0 <= i < xs.len() ==> node_edit(#[trigger] xs[i])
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

proof fn reachable<H: EditHandler>(initial: Staged, xs: Seq<Edit>, states: Seq<Staged>, i: int)
    requires
        ready(initial, budget(xs, 0)),
        forall|j: int| 0 <= j < xs.len() ==> node_edit(#[trigger] xs[j]),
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
        assert(node_edit(e));
        assert(Staged::apply::<H>.ensures((a, e), Ok(b)));
        assert(changed(a, b, e));
        assert(budget(xs, i-1) == cost(e) + budget(xs, i));
        assert(ready(a, cost(e) + budget(xs, i)));
        assert(ready(b, budget(xs, i)));
        assert(advance(a.document.arena.next_id, e) == cursor(initial.document.arena.next_id, xs, i));
    }
    if i < xs.len() {
        assert(node_edit(xs[i]));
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
            assert(node_edit(e));
            assert(Staged::apply::<H>.ensures((states.last(), e), Err(error)));
            assert(!permitted(states.last().document, e));
            assert(trace(doc, xs, states, None));
        },
    }
}
}
