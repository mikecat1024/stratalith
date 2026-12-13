use super::{EditGroup, LamportClock, OperationId, Selection, UndoHistory, edit_group};
#[cfg(verus_keep_ghost)]
use crate::history_trace::{appended, budget, capacity};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) type Record = (OperationId, Selection, Option<u128>);

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) type State = (UndoHistory<EditGroup>, Selection, LamportClock);

pub(crate) open spec fn edge(
    rs: Seq<State>, dispatch: Selection, xs: Seq<Record>, i: int,
) -> bool {
    let (id, after, time) = xs[i];
    let before = if i == 0 { dispatch } else { xs[i-1].1 };
    let prior = rs[i].2.time();
    &&& edit_group::recorded(rs[i].0, rs[i+1].0, id, before, after, time)
    &&& rs[i+1].1 == after
    &&& rs[i+1].2.time() == if prior < id.sequence { id.sequence } else { prior }
}

pub(crate) open spec fn trace(
    a: State, dispatch: Selection, xs: Seq<Record>, rs: Seq<State>,
) -> bool {
    &&& rs.len() == xs.len() + 1 && rs[0] == a
    &&& forall|i: int| 0 <= i < xs.len() ==> #[trigger] edge(rs, dispatch, xs, i)
}

pub(crate) open spec fn outcome(
    a: State, b: State, dispatch: Selection, xs: Seq<Record>, success: bool,
) -> bool {
    if success {
        exists|rs: Seq<State>| #[trigger] trace(a, dispatch, xs, rs) && rs.last() == b
    } else {
        b == a
    }
}

proof fn extend(rs: Seq<State>, dispatch: Selection, xs: Seq<Record>, i: int, b: State)
    requires
        0 <= i < xs.len(), rs.len() == i+1,
        forall|j: int| 0 <= j < i ==> #[trigger] edge(rs, dispatch, xs, j),
        edge(rs.push(b), dispatch, xs, i),
    ensures forall|j: int| 0 <= j <= i ==> #[trigger] edge(rs.push(b), dispatch, xs, j),
{
    assert forall|j: int| 0 <= j <= i implies #[trigger] edge(rs.push(b), dispatch, xs, j) by {
        if j < i {
            assert(edge(rs, dispatch, xs, j));
            assert(rs.push(b)[j+1] == rs[j+1]);
        }
    }
}
}

// A failed transaction may have accumulated a prefix of records. Only the
// complete batch can change history, including the open group and redo branch.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires result.is_ok() ==> old(h).valid() && budget(*old(h), records.len() as int),
    ensures
        r == result,
        outcome((*old(h), *old(sel), *old(clock)), (*final(h), *final(sel), *final(clock)),
            dispatch, records@, result.is_ok()),
        result.is_err() || records.len() == 0 ==> *final(h) == *old(h)
            && *final(sel) == *old(sel) && *final(clock) == *old(clock),
))]
pub(super) fn finish<E>(
    h: &mut UndoHistory<EditGroup>,
    sel: &mut Selection,
    clock: &mut LamportClock,
    dispatch: Selection,
    records: &[Record],
    result: Result<(), E>,
) -> Result<(), E> {
    result?;
    let mut before = dispatch;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost a = (*h, *sel, *clock);
        let ghost mut rs = seq![a];
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= records.len(), h.valid(), budget(*h, records.len() - i),
            before == if i == 0 { dispatch } else { records@[i-1].1 },
            rs.len() == i + 1, rs[0] == a, rs.last() == (*h, *sel, *clock),
            forall|j: int| 0 <= j < i ==> #[trigger] edge(rs, dispatch, records@, j),
        decreases records.len() - i,
    ))]
    while i < records.len() {
        let (id, after, at) = records[i];
        #[cfg(verus_keep_ghost)]
        proof! { capacity(*h, records.len() - i, before, at); }
        edit_group::record(h, sel, clock, id, before, after, at);
        #[cfg(verus_keep_ghost)]
        proof! {
            let b = (*h, *sel, *clock);
            appended(rs.last().0, *h, id, before, after, at, records.len() - i);
            assert(rs.push(b)[i as int] == rs.last());
            extend(rs, dispatch, records@, i as int, b);
            rs = rs.push(b);
        }
        before = after;
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(trace(a, dispatch, records@, rs)); }
    Ok(())
}
