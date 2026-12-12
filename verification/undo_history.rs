use crate::element::{OperationId, TextOperation};
use crate::undo_order::{later, pair, transitive};
use crate::undo_update::{Groups, Write, collision, processed, safe, select, targets, write};
use vstd::prelude::*;

verus! {
pub(crate) type Records = Seq<TextOperation>;

// A retry may repeat a write. Two different flags at one stamp are invalid.
pub(crate) open spec fn consistent(xs: Records) -> bool {
    forall|i: int, j: int| 0 <= i < xs.len() && 0 <= j < xs.len() &&
        (#[trigger] xs[i]).edit is SetUndone && (#[trigger] xs[j]).edit is SetUndone &&
        write(xs[i]).0 == write(xs[j]).0 ==> write(xs[i]).1 == write(xs[j]).1
}

pub(crate) open spec fn issued(xs: Records, n: int, id: OperationId, w: Write) -> bool {
    exists|i: int| 0 <= i < n && targets(#[trigger] xs[i]).contains(id) && write(xs[i]) == w
}

// Characterize the winner by membership and maximality, independent of
// the sequence in which writes were merged.
pub(crate) open spec fn greatest(
    xs: Records, n: int, id: OperationId, best: Option<Write>,
) -> bool {
    &&& best.is_some() ==> issued(xs, n, id, best.unwrap())
    &&& forall|w: Write| #[trigger] issued(xs, n, id, w) ==>
        best.is_some() && !later(w.0, best.unwrap().0)
}

pub(crate) open spec fn holds(xs: Records, n: int, groups: &Groups) -> bool {
    &&& 0 <= n <= xs.len()
    &&& forall|id: OperationId| greatest(xs, n, id, #[trigger] groups.latest(id))
}

pub(crate) proof fn start(xs: Records, groups: &Groups)
    requires forall|id: OperationId| #[trigger] groups.latest(id) == None,
    ensures holds(xs, 0, groups),
{
    assert forall|id: OperationId| greatest(xs, 0, id, #[trigger] groups.latest(id)) by {
        assert forall|w: Write| !#[trigger] issued(xs, 0, id, w) by {}
    }
}

pub(crate) proof fn ready(xs: Records, n: int, groups: &Groups)
    requires holds(xs, n, groups), consistent(xs), 0 <= n < xs.len(),
    ensures safe(groups, xs[n]),
{
    assert forall|id: OperationId| #[trigger] targets(xs[n]).contains(id)
        implies !collision(groups.latest(id), write(xs[n])) by {
        if let Some(w) = groups.latest(id) {
            assert(issued(xs, n, id, w));
            let i = choose|i: int| 0 <= i < n && targets(#[trigger] xs[i]).contains(id) && write(xs[i]) == w;
            assert(xs[i].edit is SetUndone);
            assert(xs[n].edit is SetUndone);
        }
    }
}

proof fn extend(xs: Records, n: int, id: OperationId, w: Write)
    requires 0 <= n < xs.len(),
    ensures issued(xs, n+1, id, w) == (issued(xs, n, id, w)
        || (targets(xs[n]).contains(id) && write(xs[n]) == w)),
{
    if issued(xs, n+1, id, w) {
        let i = choose|i: int| 0 <= i < n+1 && targets(#[trigger] xs[i]).contains(id) && write(xs[i]) == w;
        if i < n { assert(issued(xs, n, id, w)); }
    }
    if issued(xs, n, id, w) {
        let i = choose|i: int| 0 <= i < n && targets(#[trigger] xs[i]).contains(id) && write(xs[i]) == w;
        assert(issued(xs, n+1, id, w));
    }
}

proof fn maximum(xs: Records, n: int, id: OperationId, prior: Option<Write>, best: Option<Write>)
    requires 0 <= n < xs.len(), greatest(xs, n, id, prior),
        best == if targets(xs[n]).contains(id) { select(prior, write(xs[n])) } else { prior },
    ensures greatest(xs, n+1, id, best),
{
    let new = write(xs[n]);
    if best.is_some() {
        extend(xs, n, id, best.unwrap());
    }
    assert forall|w: Write| #[trigger] issued(xs, n+1, id, w) implies
        best.is_some() && !later(w.0, best.unwrap().0) by {
        extend(xs, n, id, w);
        if issued(xs, n, id, w) {
            assert(prior.is_some());
            let old = prior.unwrap();
            assert(!later(w.0, old.0));
            if best != prior {
                pair(new.0, old.0);
                transitive(w.0, new.0, old.0);
            }
        } else {
            pair(new.0, new.0);
        }
    }
}

pub(crate) proof fn advance(xs: Records, n: int, before: &Groups, after: &Groups)
    requires holds(xs, n, before), 0 <= n < xs.len(),
        processed(before, after, targets(xs[n]), write(xs[n])),
    ensures holds(xs, n+1, after),
{
    assert forall|id: OperationId| greatest(xs, n+1, id, #[trigger] after.latest(id)) by {
        maximum(xs, n, id, before.latest(id), after.latest(id));
    }
}
}
