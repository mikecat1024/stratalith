use crate::operation_order::{pair, suffix_laws};
use crate::sibling::{Sibling, earlier, key};
use vstd::prelude::*;

verus! {
// The projected key stores the scalar index in the sequence field.
// The original sequence number breaks the remaining ties.
pub(crate) proof fn laws(a: Sibling, b: Sibling, c: Sibling)
    ensures
        earlier(a, b) && earlier(b, c) ==> earlier(a, c),
        earlier(a, b) ==> !earlier(b, a),
        (!earlier(a, b) && !earlier(b, a)) == (a == b),
{
    let x = key(a.0);
    let y = key(b.0);
    let z = key(c.0);
    pair(x, y);
    pair(y, x);
    pair(y, z);
    pair(x, z);
    suffix_laws(x, y, z, 0);
    if x == y && a.0.insertion.sequence == b.0.insertion.sequence {
        assert(a.0 == b.0);
    }
}
}

use crate::element::ElementId;
use crate::sibling::{link, ordered, position, ranked, stable, stamp};

verus! {
pub(crate) type Times = spec_fn(ElementId) -> u64;

pub(crate) open spec fn arranged(ids: Seq<ElementId>, times: Times) -> bool {
    forall|i: int, j: int| 0 <= i < j < ids.len() ==>
        earlier((#[trigger] ids[i], times(ids[i])), (#[trigger] ids[j], times(ids[j])))
}

pub(crate) proof fn linked(before: Seq<ElementId>, new: Sibling, times: Times, pos: usize)
    requires
        arranged(before, times), !before.contains(new.0), times(new.0) == new.1,
        pos <= before.len(),
        forall|i: int| 0 <= i < before.len() ==>
            (i < pos) == earlier((#[trigger] before[i], times(before[i])), new),
    ensures
        arranged(before.insert(pos as int, new.0), times),
        before.insert(pos as int, new.0).to_set() == before.to_set().insert(new.0),
{
    let after = before.insert(pos as int, new.0);
    assert forall|i: int, j: int| 0 <= i < j < after.len() implies
        earlier((#[trigger] after[i], times(after[i])), (#[trigger] after[j], times(after[j]))) by {
        if i == pos {
            let y = before[j-1];
            assert(after[j] == y && y != new.0);
            assert(!earlier((y, times(y)), new));
            laws(new, (y, times(y)), new);
        } else if j == pos {
            assert(earlier((before[i], times(before[i])), new));
        } else {
            let p = if i < pos { i } else { i-1 };
            let q = if j < pos { j } else { j-1 };
            assert(after[i] == before[p] && after[j] == before[q]);
        }
    }
    assert forall|id: ElementId| after.contains(id) <==> before.contains(id) || id == new.0 by {
        if after.contains(id) {
            let j = choose|j: int| 0 <= j < after.len() && after[j] == id;
            if j < pos { assert(before[j] == id); }
            if j > pos { assert(before[j-1] == id); }
        }
        if before.contains(id) {
            let j = choose|j: int| 0 <= j < before.len() && before[j] == id;
            if j < pos { assert(after[j] == id); }
            else { assert(after[j+1] == id); }
        }
        assert(after[pos as int] == new.0);
    }
    assert(after.to_set() =~= before.to_set().insert(new.0));
}

// The run map is borrowed for the search, then mutably borrowed to link
// the ID. Only pre-existing siblings need to be resolvable during search.
fn insert<F: Fn(ElementId) -> u64>(
    ids: &mut Vec<ElementId>, new: Sibling, read: F, times: Ghost<Times>,
)
    requires
        arranged(old(ids)@, times@), stable(read, old(ids)@),
        forall|i: int| 0 <= i < old(ids)@.len() ==>
            stamp(read, #[trigger] old(ids)@[i]) == times@(old(ids)@[i]),
        !old(ids)@.contains(new.0), times@(new.0) == new.1,
    ensures
        arranged(final(ids)@, times@),
        final(ids)@.to_set() == old(ids)@.to_set().insert(new.0),
        final(ids)@.len() == old(ids)@.len() + 1,
{
    proof {
        assert(ordered(read, ids@));
    }
    let pos = position(ids, new, read);
    link(ids, pos, new.0);
    proof {
        assert forall|i: int| 0 <= i < old(ids)@.len() implies
            (i < pos) == earlier((#[trigger] old(ids)@[i], times@(old(ids)@[i])), new) by {
            assert((i < pos) == earlier(ranked(read, old(ids)@[i]), new));
        }
        linked(old(ids)@, new, times@, pos);
    }
}
}

verus! {
// The first disagreement would place each of two IDs before the other.
proof fn agreement(a: Seq<ElementId>, b: Seq<ElementId>, times: Times, i: int)
    requires arranged(a, times), arranged(b, times), a.to_set() == b.to_set(),
        0 <= i <= a.len(), i <= b.len(), a.take(i) == b.take(i),
    ensures a == b,
    decreases a.len() - i,
{
    if i < a.len() {
        let x = a[i];
        assert(a.to_set().contains(x));
        assert(b.to_set().contains(x));
        assert(b.contains(x));
        let j = choose|j: int| 0 <= j < b.len() && b[j] == x;
        if j < i {
            assert(a[j] == a.take(i)[j] && b[j] == b.take(i)[j]);
            laws((x, times(x)), (x, times(x)), (x, times(x)));
            assert(false);
        }
        let y = b[i];
        assert(b.to_set().contains(y));
        assert(a.to_set().contains(y));
        assert(a.contains(y));
        let k = choose|k: int| 0 <= k < a.len() && a[k] == y;
        if k < i {
            assert(a[k] == a.take(i)[k] && b[k] == b.take(i)[k]);
            laws((y, times(y)), (y, times(y)), (y, times(y)));
            assert(false);
        }
        if x != y {
            assert(i < j && i < k);
            laws((x, times(x)), (y, times(y)), (x, times(x)));
            assert(false);
        }
        assert(a.take(i+1) =~= b.take(i+1));
        agreement(a, b, times, i+1);
    } else {
        if i < b.len() {
            let y = b[i];
            assert(b.to_set().contains(y));
            assert(a.to_set().contains(y));
            assert(a.contains(y));
            let k = choose|k: int| 0 <= k < a.len() && a[k] == y;
            assert(a[k] == a.take(i)[k] && b[k] == b.take(i)[k]);
            laws((y, times(y)), (y, times(y)), (y, times(y)));
            assert(false);
        }
        assert(a =~= a.take(i));
        assert(b =~= b.take(i));
    }
}

#[verifier::prophetic]
spec fn available<F: Fn(ElementId) -> u64>(read: F, delivery: Seq<ElementId>, times: Times) -> bool {
    stable(read, delivery) && forall|i: int| 0 <= i < delivery.len() ==>
        stamp(read, #[trigger] delivery[i]) == times(delivery[i])
}

fn deliver<F: Fn(ElementId) -> u64 + Copy>(
    delivery: &[ElementId], read: F, times: Ghost<Times>,
) -> (out: Vec<ElementId>)
    requires available(read, delivery@, times@), delivery@.no_duplicates(),
    ensures arranged(out@, times@), out@.to_set() == delivery@.to_set(),
{
    let mut ids = Vec::new();
    let mut i = 0;
    while i < delivery.len()
        invariant i <= delivery.len(), available(read, delivery@, times@), delivery@.no_duplicates(),
            arranged(ids@, times@), ids@.to_set() == delivery@.take(i as int).to_set(),
        decreases delivery.len() - i,
    {
        let id = delivery[i];
        let time = read(id);
        proof {
            assert(time == times@(id));
            assert forall|j: int| 0 <= j < ids.len() implies {
                let k = #[trigger] ids@[j];
                &&& read.requires((k,))
                &&& stamp(read, k) == times@(k)
                &&& forall|t: u64| read.ensures((k,), t) ==> stamp(read, k) == t
            } by {
                let k = ids@[j];
                assert(ids@.to_set().contains(k));
                assert(delivery@.take(i as int).to_set().contains(k));
                assert(delivery@.take(i as int).contains(k));
                let p = choose|p: int| 0 <= p < i && delivery@.take(i as int)[p] == k;
                assert(delivery@[p] == k);
            }
            if ids@.contains(id) {
                assert(ids@.to_set().contains(id));
                assert(delivery@.take(i as int).to_set().contains(id));
                assert(delivery@.take(i as int).contains(id));
                let p = choose|p: int| 0 <= p < i && delivery@.take(i as int)[p] == id;
                assert(delivery@[p] != id);
                assert(false);
            }
        }
        insert(&mut ids, (id, time), read, times);
        proof {
            assert(delivery@.take(i+1) =~= delivery@.take(i as int).push(id));
            delivery@.take(i as int).lemma_push_to_set_commute(id);
        }
        i += 1;
    }
    proof { assert(delivery@.take(i as int) =~= delivery@); }
    ids
}

fn two_deliveries<F: Fn(ElementId) -> u64 + Copy, G: Fn(ElementId) -> u64 + Copy>(
    a: &[ElementId], b: &[ElementId], left: F, right: G, times: Ghost<Times>,
) -> (out: (Vec<ElementId>, Vec<ElementId>))
    requires available(left, a@, times@), available(right, b@, times@),
        a@.no_duplicates(), b@.no_duplicates(), a@.to_set() == b@.to_set(),
    ensures out.0@ == out.1@, arranged(out.0@, times@), out.0@.to_set() == a@.to_set(),
{
    let x = deliver(a, left, times);
    let y = deliver(b, right, times);
    proof {
        assert(x@.take(0) =~= y@.take(0));
        agreement(x@, y@, times@, 0);
    }
    (x, y)
}
}
