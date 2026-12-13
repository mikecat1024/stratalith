use super::{LamportClock, OperationId, Selection, UndoHistory};
#[cfg(verus_keep_ghost)]
use crate::{boundary::HistoryCommand, endpoint::SessionId, session_selection::owned};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) struct EditGroup {
    pub(super) operations: Vec<OperationId>,
    pub(super) before: Selection,
    pub(super) after: Selection,
    // Nanoseconds preserve the full precision of the caller's Duration.
    pub(super) last_typing_at: Option<u128>,
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn owned_history(history: UndoHistory<EditGroup>, session: SessionId) -> bool {
    &&& history.valid()
    &&& forall|i: int| 0 <= i < history.entries().len() ==> {
        let group = #[trigger] history.entries()[i];
        &&& group.operations@.len() > 0
        &&& owned(group.before, session) && owned(group.after, session)
    }
}

pub(super) open spec fn consecutive(group: EditGroup, before: Selection, now: Option<u128>) -> bool {
    &&& group.after == before
    &&& match (group.last_typing_at, now) {
        (Some(last), Some(t)) => last <= t <= last + 500 * 1_000_000,
        _ => false,
    }
}

pub(super) open spec fn extends(
    history: UndoHistory<EditGroup>, before: Selection, now: Option<u128>,
) -> bool {
    history.is_open() && consecutive(history.entries().last(), before, now)
}

pub(super) open spec fn room(
    history: UndoHistory<EditGroup>, before: Selection, now: Option<u128>,
) -> bool {
    if extends(history, before, now) {
        history.entries().last().operations@.len() < usize::MAX
    } else {
        history.boundary() < usize::MAX
    }
}

pub(super) open spec fn recorded(
    prior: UndoHistory<EditGroup>, next: UndoHistory<EditGroup>, id: OperationId,
    before: Selection, after: Selection, now: Option<u128>,
) -> bool {
    let last = next.entries().last();
    &&& next.valid() && next.is_open()
    &&& next.target(HistoryCommand::Redo).is_none()
    &&& last.after == after && last.last_typing_at == now
    &&& if extends(prior, before, now) {
        let previous = prior.entries().last();
        &&& next.boundary() == prior.boundary()
        &&& next.entries().drop_last() == prior.entries().drop_last()
        &&& last.before == previous.before
        &&& last.operations@ == previous.operations@.push(id)
    } else {
        &&& next.boundary() == prior.boundary() + 1
        &&& next.entries().drop_last() == prior.entries().take(prior.boundary() as int)
        &&& last.before == before
        &&& last.operations@ == seq![id]
    }
}

pub(super) proof fn recorded_owned(
    prior: UndoHistory<EditGroup>, next: UndoHistory<EditGroup>, id: OperationId,
    before: Selection, after: Selection, now: Option<u128>, session: SessionId,
)
    requires
        owned_history(prior, session), owned(before, session), owned(after, session),
        recorded(prior, next, id, before, after, now),
    ensures owned_history(next, session),
{
    let xs = prior.entries();
    let ys = next.entries();
    assert forall|i: int| 0 <= i < ys.len() implies {
        let group = #[trigger] ys[i];
        &&& group.operations@.len() > 0
        &&& owned(group.before, session) && owned(group.after, session)
    } by {
        if i < ys.len() - 1 {
            assert(ys[i] == ys.drop_last()[i]);
            if extends(prior, before, now) {
                assert(xs.drop_last()[i] == xs[i]);
            } else {
                assert(xs.take(prior.boundary() as int)[i] == xs[i]);
            }
        } else if extends(prior, before, now) {
            assert(ys[i].before == xs[xs.len() - 1].before);
        }
    }
}
}

impl EditGroup {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == consecutive(*self, before, now)))]
    fn continues_typing(&self, before: Selection, now: Option<u128>) -> bool {
        match (self.last_typing_at, now) {
            (Some(last), Some(t)) => self.after == before && t >= last && t - last <= 500_000_000,
            _ => false,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires old(history).valid(), room(*old(history), before, typing_at),
    ensures
        *final(selection) == after, final(history).valid(),
        final(clock).time() == if old(clock).time() < id.sequence { id.sequence } else { old(clock).time() },
        recorded(*old(history), *final(history), id, before, after, typing_at),
))]
pub(super) fn record(
    history: &mut UndoHistory<EditGroup>,
    selection: &mut Selection,
    clock: &mut LamportClock,
    id: OperationId,
    before: Selection,
    after: Selection,
    typing_at: Option<u128>,
) {
    clock.observe(id.sequence);
    if let Some(group) = history.open_group_mut() {
        if group.continues_typing(before, typing_at) {
            group.operations.push(id);
            group.after = after;
            group.last_typing_at = typing_at;
            *selection = after;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(history.entries().drop_last() =~= old(history).entries().drop_last());
            }
            return;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(history.entries() =~= old(history).entries()); }
    history.record(EditGroup {
        operations: vec![id],
        before,
        after,
        last_typing_at: typing_at,
    });
    *selection = after;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(history.entries().drop_last() =~= old(history).entries().take(old(history).boundary() as int));
        assert(history.entries().last().operations@ =~= seq![id]);
    }
}

// Called only for a newly applied remote operation. A duplicate or
// rejected operation must leave the current typing group open.
#[cfg(any(feature = "sync", test, verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        crate::local_history::closed(*old(history), *final(history)),
        *final(selection) == next,
        final(clock).time() == if old(clock).time() < time { time } else { old(clock).time() },
))]
pub(super) fn remote_applied(
    history: &mut UndoHistory<EditGroup>,
    selection: &mut Selection,
    clock: &mut LamportClock,
    next: Selection,
    time: u64,
) {
    clock.observe(time);
    *selection = next;
    history.close_group();
}
