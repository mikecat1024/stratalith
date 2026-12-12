use super::*;

verus! {
// A finite witness lists the free slots in allocation order. Retired slots
// are absent. Updating the contents of occupied slots leaves it unchanged.
spec fn first(q: Seq<usize>) -> Option<usize> {
    if q.len() == 0 { None } else { Some(q[0]) }
}

#[verifier::opaque]
spec fn next(q: Seq<usize>, k: int) -> Option<usize> {
    if k + 1 < q.len() { Some(q[k+1]) } else { None }
}

spec fn entry(a: NodeArena, q: Seq<usize>, k: int) -> bool {
    &&& q[k] < a.slots.len()
    &&& match a.slots@[q[k] as int] {
        Slot::Vacant { next: n, .. } => n == next(q, k),
        _ => false,
    }
}

spec fn chain(a: NodeArena, q: Seq<usize>) -> bool {
    &&& a.free_head == first(q)
    &&& q.no_duplicates()
    &&& forall|k: int| 0 <= k < q.len() ==> #[trigger] entry(a, q, k)
}

impl NodeArena {
    pub(crate) closed spec fn free_valid(&self) -> bool {
        exists|q: Seq<usize>| chain(*self, q)
    }

    pub(crate) closed spec fn capacity_available(&self) -> bool { self.slots.len() < usize::MAX }

    pub(crate) proof fn head(&self)
        requires self.free_valid(), self.count() < usize::MAX, self.capacity_available(),
        ensures self.can_insert(),
    {
        let q = choose|q: Seq<usize>| chain(*self, q);
        if q.len() > 0 { assert(entry(*self, q, 0)); }
    }
}

pub(super) proof fn empty(a: NodeArena)
    requires a.free_head.is_none(),
    ensures a.free_valid(),
{
    assert(chain(a, Seq::empty()));
}

pub(super) proof fn pop(a: NodeArena, b: NodeArena, i: usize)
    requires
        a.free_valid(), a.free_head == Some(i),
        i < a.slots.len(), b.slots.len() == a.slots.len(),
        match a.slots@[i as int] { Slot::Vacant { next, .. } => next == b.free_head, _ => false },
        forall|k: int| 0 <= k < a.slots.len() && k != i ==> #[trigger] b.slots@[k] == a.slots@[k],
    ensures b.free_valid(),
{
    let q = choose|q: Seq<usize>| chain(a, q);
    let tail = q.drop_first();
    assert(q[0] == i);
    assert(entry(a, q, 0));
    assert(next(q, 0) == first(tail)) by { reveal(next); }
    assert(tail.no_duplicates()) by {
        assert forall|j: int,k: int| 0 <= j < k < tail.len() implies tail[j] != tail[k] by { assert(q[j+1] != q[k+1]); }
    }
    assert forall|k: int| 0 <= k < tail.len() implies #[trigger] entry(b, tail, k) by {
        assert(entry(a, q, k+1));
        assert(q[k+1] != i);
        assert(next(q,k+1) == next(tail,k)) by { reveal(next); }
    }
    assert(chain(b, tail));
}

pub(super) proof fn push(a: NodeArena, b: NodeArena, i: usize)
    requires
        a.free_valid(), i < a.slots.len(), a.slots@[i as int] is Occupied,
        b.slots.len() == a.slots.len(), b.free_head == Some(i),
        match b.slots@[i as int] { Slot::Vacant { next, .. } => next == a.free_head, _ => false },
        forall|k: int| 0 <= k < a.slots.len() && k != i ==> #[trigger] b.slots@[k] == a.slots@[k],
    ensures b.free_valid(),
{
    let q = choose|q: Seq<usize>| chain(a, q);
    let result = seq![i] + q;
    assert forall|k: int| 0 <= k < q.len() implies #[trigger] q[k] != i by { assert(entry(a,q,k)); }
    assert forall|k: int| 0 <= k < result.len() implies #[trigger] entry(b, result, k) by {
        if k == 0 { assert(next(result, 0) == first(q)) by { reveal(next); } }
        else {
            assert(entry(a,q,k-1));
            assert(q[k-1] != i);
            assert(next(result,k) == next(q,k-1)) by { reveal(next); }
        }
    }
    assert(chain(b, result));
}

pub(super) proof fn unchanged(a: NodeArena, b: NodeArena)
    requires
        a.free_valid(), b.free_head == a.free_head,
        b.slots.len() == a.slots.len(),
        forall|k: int| 0 <= k < a.slots.len() && a.slots@[k] is Vacant ==> #[trigger] b.slots@[k] == a.slots@[k],
    ensures b.free_valid(),
{
    let q = choose|q: Seq<usize>| chain(a, q);
    assert forall|k: int| 0 <= k < q.len() implies #[trigger] entry(b,q,k) by { assert(entry(a,q,k)); }
    assert(chain(b, q));
}
}
