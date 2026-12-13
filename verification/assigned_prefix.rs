use crate::{
    Document, Edit, NodeId, mutation::changed, remap::Change, reservations::plan,
    reserved_ids, seed_ids::bindings, structural_batch::{outcome, trace}, tree::Staged,
};
use vstd::prelude::*;

verus! {
// Only a fresh insertion consumes an ID. Restoring or moving an existing
// node leaves the next allocation unchanged.
pub(crate) open spec fn cursor(next: u64, xs: Seq<Edit>, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        next as nat
    } else {
        let before = cursor(next, xs, n - 1);
        match xs[n - 1] {
            Edit::InsertNode { id, .. } if id.0 == before => before + 1,
            _ => before,
        }
    }
}

pub(crate) proof fn agrees<K>(
    next: u64, known: Map<K, NodeId>, keys: spec_fn(NodeId) -> Option<K>,
    xs: Seq<Edit>, n: int, fresh: Map<K, NodeId>,
)
    requires 0 <= n <= xs.len(), plan(next, known, keys, xs, n) == Ok(fresh),
    ensures cursor(next, xs, n) == next + fresh.len(), cursor(next, xs, n) <= u64::MAX,
    decreases n,
{
    if n > 0 {
        let prior = plan(next, known, keys, xs, n - 1);
        assert(prior.is_ok());
        let prefix = match prior { Ok(m) => m, Err(_) => return };
        agrees(next, known, keys, xs, n - 1, prefix);
        if let Edit::InsertNode { id, .. } = xs[n - 1] {
            let k = keys(id).unwrap();
            if id.0 < next {
                assert(fresh == prefix);
            } else if prefix.contains_key(k) {
                reserved_ids::establish(next, known, keys, xs, n - 1, prefix);
                assert(id == prefix[k]);
                assert(id.0 < cursor(next, xs, n - 1));
                assert(fresh == prefix);
            } else {
                assert(id.0 == cursor(next, xs, n - 1));
                assert(fresh == prefix.insert(k, id));
                assert(fresh.len() == prefix.len() + 1);
            }
        }
    }
}

pub(crate) open spec fn bound<K>(doc: Document, known: Map<K, NodeId>) -> bool {
    forall|x: NodeId| #[trigger] doc.arena.nodes@.contains_key(x.0) ==>
        exists|k: K| #[trigger] known.contains_key(k) && known[k] == x
}

pub(crate) proof fn seeded<K>(
    doc: Document, keys: spec_fn(NodeId) -> Option<K>, known: Map<K, NodeId>,
)
    requires bindings(doc, keys, known),
    ensures bound(doc, known),
{
    assert forall|x: NodeId| #[trigger] doc.arena.nodes@.contains_key(x.0) implies
        exists|k: K| #[trigger] known.contains_key(k) && known[k] == x by {
        assert(known.contains_key(keys(x).unwrap()));
    }
}

proof fn replacement_ids(a: Staged, b: Staged, e: Edit)
    requires changed(a, b, e), e is ReplaceNodeText,
    ensures
        b.document.arena.next_id == a.document.arena.next_id,
        b.document.arena.nodes@.dom() == a.document.arena.nodes@.dom(),
{
    assert(crate::trace::same_tree(a.document.arena.nodes@, b.document.arena.nodes@));
}

proof fn source(xs: Seq<Edit>, states: Seq<Staged>, n: int, x: NodeId)
    requires
        0 <= n < states.len() <= xs.len() + 1,
        forall|i: int| 0 <= i < states.len()-1 ==> changed(states[i], states[i+1], #[trigger] xs[i]),
        states[n].document.arena.nodes@.contains_key(x.0),
    ensures
        states[0].document.arena.nodes@.contains_key(x.0)
            || exists|i: int| 0 <= i < n && (#[trigger] xs[i] matches Edit::InsertNode { id, .. } && id == x),
    decreases n,
{
    if n > 0 {
        let prior = states[n-1].document.arena.nodes@;
        if prior.contains_key(x.0) {
            source(xs, states, n-1, x);
        } else {
            assert(changed(states[n-1], states[n], xs[n-1]));
            if xs[n-1] is ReplaceNodeText {
                replacement_ids(states[n-1], states[n], xs[n-1]);
            }
            assert(xs[n-1] matches Edit::InsertNode { id, .. } && id == x);
        }
    }
}

proof fn monotone(next: u64, xs: Seq<Edit>, i: int, j: int)
    requires 0 <= i <= j <= xs.len(),
    ensures cursor(next, xs, i) <= cursor(next, xs, j),
    decreases j-i,
{
    if i < j { monotone(next, xs, i, j-1); }
}

// Ordinary transactions may move nodes from the starting tree. An ID
// already retired at entry can have no source in a successful batch.
pub(crate) proof fn ordinary(a: Document, b: Document, xs: Seq<Edit>, cs: Seq<Change>)
    requires crate::identity::permitted(a, xs), outcome(a, xs, Some((b, cs))),
    ensures
        a.arena.next_id <= b.arena.next_id,
        forall|k: u64| k < a.arena.next_id && !a.arena.nodes@.contains_key(k)
            ==> !#[trigger] b.arena.nodes@.contains_key(k),
{
    monotone(a.arena.next_id, xs, 0, xs.len() as int);
    let states = choose|states: Seq<Staged>| #[trigger] trace(a, xs, states, Some((b, cs)));
    assert forall|k: u64| k < a.arena.next_id && !a.arena.nodes@.contains_key(k)
        implies !#[trigger] b.arena.nodes@.contains_key(k) by {
        if b.arena.nodes@.contains_key(k) {
            source(xs, states, xs.len() as int, NodeId(k));
            assert(!states[0].document.arena.nodes@.contains_key(k));
            let i = choose|i: int| 0 <= i < xs.len()
                && (#[trigger] xs[i] matches Edit::InsertNode { id, .. } && id == NodeId(k));
            assert(crate::identity::retired(a, xs[i]) == Some(NodeId(k)));
        }
    }
}

pub(crate) proof fn retained<K>(
    a: Document, b: Document, known: Map<K, NodeId>, fresh: Map<K, NodeId>,
    keys: spec_fn(NodeId) -> Option<K>, xs: Seq<Edit>, cs: Seq<Change>,
)
    requires
        bound(a, known), known.submap_of(known.union_prefer_right(fresh)),
        reserved_ids::covers(known, fresh, keys, xs, xs.len() as int),
        outcome(a, xs, Some((b, cs))),
    ensures bound(b, known.union_prefer_right(fresh)),
{
    let all = known.union_prefer_right(fresh);
    let states = choose|states: Seq<Staged>| #[trigger] trace(a, xs, states, Some((b, cs)));
    assert forall|x: NodeId| #[trigger] b.arena.nodes@.contains_key(x.0) implies
        exists|k: K| #[trigger] all.contains_key(k) && all[k] == x by {
        if a.arena.nodes@.contains_key(x.0) {
            let k = choose|k: K| #[trigger] known.contains_key(k) && known[k] == x;
            assert(all.contains_key(k) && all[k] == x);
        } else {
            source(xs, states, xs.len() as int, x);
            assert(!states[0].document.arena.nodes@.contains_key(x.0));
            let i = choose|i: int| 0 <= i < xs.len()
                && (#[trigger] xs[i] matches Edit::InsertNode { id, .. } && id == x);
            assert(all.contains_key(keys(x).unwrap()) && all[keys(x).unwrap()] == x);
        }
    }
}
}
