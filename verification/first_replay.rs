use crate::{LamportClock, OperationId, Selection, UndoHistory, edit_group};
use crate::document_cycle::{applied, cycle, delivered};
use crate::document_local::{known, linked};
use crate::document_render::origins;
use crate::document_trace::{State, valid};
use crate::first_cycle::{advance, display, seeded};
use crate::replay::issued;
use crate::targets::changes;
use vstd::prelude::*;

verus! {
pub(crate) open spec fn displayed(s: State, node: OperationId, id: OperationId, body: Seq<char>) -> bool {
    let t = &s.1.texts@[node].state;
    let u = &t.union;
    &&& s.1.texts@.contains_key(node)
    &&& s.1.texts@[node].rendered() == body
    &&& s.1.texts@[node].visible_ids() == Seq::new(body.len(), |i: int|
        crate::ElementId { insertion: id, character: i as u32 })
    &&& crate::reindex::rendered(u.runs@, u.order@, u.order@.len() as int) == body
    &&& crate::scalar_text::text(u.runs@, u.roots@, &t.undone_groups) == body
}

// The only observed head at each step is the preceding operation from
// this writer. The first insertion may span more than one run.
pub(crate) fn replay(
    state: &mut State, id: OperationId, node: OperationId, before: Selection, after: Selection,
    body: Ghost<Seq<char>>,
) -> (out: Ghost<State>)
    requires
        id.operation == 0, id.sequence == 1,
        seeded(*old(state), id, node, body@), linked(*old(state), seq![id], id.sequence),
        origins(*old(state)), changes(&old(state).0, id, node),
        !old(state).1.undone.inactive(id), old(state).0.entries().len() == 1,
    ensures
        valid(out@), valid(*final(state)),
        out@.0.entries().len() == 2, final(state).0.entries().len() == 3,
        out@.1.undone.inactive(id), !final(state).1.undone.inactive(id),
        displayed(*old(state), node, id, body@), displayed(out@, node, id, seq![]),
        displayed(*final(state), node, id, body@),
        delivered(*old(state), out@, seq![id], issued(id.writer, 2), true, seq![id]),
        delivered(out@, *final(state), seq![id], issued(id.writer, 3), false, seq![issued(id.writer, 2)]),
{
    let mut history = UndoHistory::default();
    let mut clock = LamportClock::default();
    let mut selection = before;
    edit_group::record(&mut history, &mut selection, &mut clock, id, before, after, None);
    let undo = OperationId { sequence: 2, ..id };
    let undo_deps = vec![id];
    let redo_deps = vec![undo];
    proof {
        assert(history.entries()[0] == history.entries().last());
        assert(history.entries()[0].operations@ == seq![id]);
        assert(undo == issued(id.writer, 2));
        assert(undo_deps@ =~= seq![id]);
        assert(redo_deps@ =~= seq![undo]);
        assert(seq![id][0] == id);
        assert(known(*state, undo_deps@));
        display(*state, id, node, body@);
    }
    let undone = cycle(&mut history, &mut selection, &mut clock, state, id.writer, undo_deps, redo_deps);
    proof {
        let middle = undone@.2;
        assert(undone@.0 == before && selection == after);
        assert(undone@.1.boundary() == 0 && history.boundary() == 1);
        assert(clock.time() == 3);
        applied(*old(state), middle, seq![id], undo, true, seq![id]);
        applied(middle, *state, seq![id], issued(id.writer, 3), false, seq![undo]);
        advance(*old(state), middle, id, node, body@);
        advance(middle, *state, id, node, body@);
        assert(changes(&middle.0, id, node));
        assert(changes(&state.0, id, node));
        assert(seq![id].contains(id));
        display(middle, id, node, body@);
        display(*state, id, node, body@);
    }
    Ghost(undone@.2)
}
}
