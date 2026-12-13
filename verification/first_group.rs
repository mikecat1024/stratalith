pub(crate) use crate::document_cycle::Groups;
use crate::{
    ApplyOutcome, DocumentOperation, HistoryCommand, LamportClock, OperationId, Selection, UndoHistory,
    document_cycle::{applied, attempt, delivered, replay_group}, document_local::{known, linked},
    document_effects::result, document_trace::State, head_log, heads::{self, Heads}, publication,
    replay::issued, writer::Writer,
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn current(heads: &Heads, s: State, id: OperationId, time: u64) -> bool {
    &&& head_log::indexed(heads, s.0.entries())
    &&& heads@ == Map::empty().insert(Writer(id.writer), issued(id.writer, time as int))
}

pub(crate) fn initial(s: &State, id: OperationId, mut heads: Heads) -> (out: Heads)
    requires
        s.0.entries().len() == 1, s.0.entries()[0].id == id, id.sequence == 1, id.operation == 0,
        heads::valid(&heads), heads@ == Map::empty(),
    ensures current(&out, *s, id, 1),
{
    let ghost empty = heads;
    heads::record(&mut heads, id);
    proof {
        head_log::empty(&empty);
        let xs = s.0.entries();
        head_log::append(&empty, &heads, seq![], xs[0]);
        assert(xs =~= Seq::empty().push(xs[0]));
        assert(id == issued(id.writer, 1));
    }
    heads
}

proof fn appended(a: State, b: State, ids: Seq<OperationId>, key: OperationId, undo: bool, deps: Seq<OperationId>)
    requires delivered(a, b, ids, key, undo, deps),
    ensures b.0.entries() == a.0.entries().push(b.0.entries().last()), b.0.entries().last().id == key,
{
    let op = choose|op: DocumentOperation| op.id == key && op.dependencies@ == deps
        && (op.edit matches crate::DocumentEdit::SetUndone { targets, undone } && targets@ == ids && undone == undo)
        && #[trigger] result(&a.0, &a.1, &b.0, &b.1, op, Ok(ApplyOutcome::Applied));
    assert(crate::document_log::same(b.0.entries().last(), op));
}

// Undo and redo move the boundary of the same group. Each command adds
// one log entry, with the preceding local operation as its only dependency.
pub(crate) open spec fn synced(
    h: Groups, sel: Selection, clock: LamportClock, s: State, id: OperationId,
    before: Selection, after: Selection, show: bool,
) -> bool {
    &&& id.operation == 0 && id.sequence == 1
    &&& h.valid() && h.entries().len() == 1
    &&& h.entries()[0].operations@ == seq![id]
    &&& h.entries()[0].before == before && h.entries()[0].after == after
    &&& h.boundary() == if show { 1usize } else { 0usize }
    &&& sel == if show { after } else { before }
    &&& show == !s.1.undone.inactive(id)
    &&& 1 <= clock.time() && clock.time() == s.0.entries().len()
    &&& linked(s, seq![id], clock.time())
    &&& s.0.index().contains_key(issued(id.writer, clock.time() as int))
}

pub(crate) fn begin(
    s: &State, id: OperationId, before: Selection, after: Selection, mut clock: LamportClock, typing_at: Option<u128>,
) -> (out: (Groups, Selection, LamportClock))
    requires
        clock.time() == 0, id.operation == 0, id.sequence == 1, linked(*s, seq![id], id.sequence),
        s.0.entries().len() == 1, !s.1.undone.inactive(id),
    ensures
        synced(out.0, out.1, out.2, *s, id, before, after, true),
        out.1 == after, out.2.time() == 1, out.0.is_open(),
        out.0.entries()[0].last_typing_at == typing_at,
{
    let mut h = UndoHistory::default();
    let mut sel = before;
    let ghost start = (h, sel, clock);
    let records = [(id, after, typing_at)];
    let result = publication::finish::<()>(&mut h, &mut sel, &mut clock, before, &records, Ok(()));
    assert(result.is_ok());
    proof {
        let rs = choose|rs: Seq<publication::State>|
            #[trigger] publication::trace(start, before, records@, rs)
            && rs.last() == (h, sel, clock);
        assert(publication::edge(rs, before, records@, 0));
        assert(rs[1] == rs.last());
    }
    assert(h.entries()[0] == h.entries().last());
    assert(seq![id][0] == id);
    assert(issued(id.writer, clock.time() as int) == id);
    (h, sel, clock)
}

pub(crate) fn toggle(
    h: &mut Groups, sel: &mut Selection, clock: &mut LamportClock, s: &mut State,
    heads: &mut Heads,
    id: OperationId, command: HistoryCommand, Ghost(before): Ghost<Selection>, Ghost(after): Ghost<Selection>,
)
    requires
        synced(*old(h), *old(sel), *old(clock), *old(s), id, before, after, command is Undo),
        current(old(heads), *old(s), id, old(clock).time()),
        old(clock).time() < u64::MAX,
    ensures
        synced(*final(h), *final(sel), *final(clock), *final(s), id, before, after, command is Redo),
        current(final(heads), *final(s), id, final(clock).time()),
        final(h).entries() == old(h).entries(), !final(h).is_open(),
        *final(sel) == if command is Undo { before } else { after },
        final(clock).time() == old(clock).time()+1,
        delivered(*old(s), *final(s), seq![id], issued(id.writer, old(clock).time()+1),
            command is Undo, seq![issued(id.writer, old(clock).time() as int)]),
{
    let ghost time = clock.time();
    let ghost prev = issued(id.writer, time as int);
    let ghost next = issued(id.writer, time+1);
    let ghost undo = command is Undo;
    let ghost at = (0usize, if undo { 0usize } else { 1usize });
    let deps = heads::dependencies(heads);
    proof {
        assert(h.target(command) == Some(at));
        assert(heads@.dom() =~= set![Writer(id.writer)]);
        assert(deps@.len() == 1);
        assert(heads@.contains_key(Writer(deps@[0].writer)));
        assert(deps@[0] == prev);
        assert(deps@ =~= seq![prev]);
        assert(known(*s, deps@));
    }
    replay_group(h, sel, clock, s, id.writer, command, deps, Ghost(at));
    proof {
        applied(*old(s), *s, seq![id], next, undo, seq![prev]);
        appended(*old(s), *s, seq![id], next, undo, seq![prev]);
        assert(seq![id][0] == id);
        assert(seq![id].contains(id));
        assert(s.1.undone.inactive(id) == undo);
        assert(s.0.index().contains_key(next));
        assert(next == issued(id.writer, clock.time() as int));
    }
    let records = s.0.records();
    let latest = records[records.len() - 1].id;
    assert(latest == next);
    heads::record(heads, latest);
    proof {
        head_log::append(old(heads), heads, old(s).0.entries(), s.0.entries().last());
        assert(heads@ =~= Map::empty().insert(Writer(id.writer), next));
    }
}

// A repeated request still enters replay. With no target group, replay
// returns before issuing a timestamp or invoking the delivery callback.
pub(crate) fn request(
    h: &mut Groups, sel: &mut Selection, clock: &mut LamportClock, s: &mut State,
    heads: &mut Heads,
    id: OperationId, command: HistoryCommand, Ghost(before): Ghost<Selection>,
    Ghost(after): Ghost<Selection>, Ghost(show): Ghost<bool>,
) -> (changed: bool)
    requires
        synced(*old(h), *old(sel), *old(clock), *old(s), id, before, after, show),
        current(old(heads), *old(s), id, old(clock).time()),
        old(clock).time() < u64::MAX,
    ensures
        changed == ((command is Undo) == show),
        synced(*final(h), *final(sel), *final(clock), *final(s), id, before, after, command is Redo),
        current(final(heads), *final(s), id, final(clock).time()),
        final(h).entries() == old(h).entries(),
        changed ==> final(clock).time() == old(clock).time()+1 && !final(h).is_open(),
        changed ==> delivered(*old(s), *final(s), seq![id], issued(id.writer, old(clock).time()+1),
            command is Undo, seq![issued(id.writer, old(clock).time() as int)]),
        !changed ==> *final(h) == *old(h) && *final(sel) == *old(sel)
            && *final(clock) == *old(clock) && *final(s) == *old(s) && *final(heads) == *old(heads),
{
    if h.target_group(command).is_some() {
        assert((command is Undo) == show);
        toggle(h, sel, clock, s, heads, id, command, Ghost(before), Ghost(after));
        true
    } else {
        assert(h.target(command).is_none());
        assert((command is Redo) == show);
        let reply = attempt(h, sel, clock, s, id.writer, command, heads::dependencies(heads));
        assert(reply == Ok(false));
        reply.unwrap()
    }
}
}
