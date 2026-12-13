use crate::{ApplyError, ApplyOutcome, DocumentEdit, DocumentOperation, NodeEdit, OperationId};
use crate::{dependencies, document_winners, selective, targets};
use crate::document_effects::ready;
use crate::{Affinity, LamportClock, Selection, UndoHistory};
use crate::{anchor_side::Side, endpoint::{Anchor, Endpoint, SessionId, Target}};
use crate::document_flags::aligned;
use crate::document_log::{indexed, Log};
use vstd::prelude::*;

verus! {
// This witness connects dependency validation and the real log to selective
// undo. Structural patch validation and rebuilding the tree are separate.
pub(crate) fn witness() {
    let (mut log, effects) = selective::empty();
    let root = OperationId { writer: [0; 16], sequence: 0, operation: 0 };
    let id = OperationId { writer: [1; 16], sequence: 1, operation: 0 };
    let patch = DocumentOperation {
        id,
        dependencies: Vec::new(),
        edit: DocumentEdit::Patch(vec![NodeEdit::Place { node: root, parent: None, after: None }]),
    };
    let ghost initial = log;
    let validate = |prior: &Log| -> (r: Result<(), ApplyError>)
        requires prior.valid(), dependencies::admissible(prior, &patch),
        ensures r.is_ok(),
    { dependencies::validate(prior, &patch) };
    proof { crate::operation_order::order_laws(); }
    let inserted = log.try_record(id, &patch, validate);
    proof {
        assert(inserted == Ok(ApplyOutcome::Applied));
        assert(log.entries().len() == 1);
        assert(log.entries()[0].id == id);
        assert(indexed(&log));
        assert(log.entries()[0].edit matches DocumentEdit::Patch(edits)
            && edits@.len() == 1 && edits@[0] == (NodeEdit::Place { node: root, parent: None, after: None }));
        assert forall|t: OperationId, n: OperationId| !#[trigger] targets::changes(&log, t, n) by {
            if log.index().contains_key(t) {
                assert(t == id);
                if let DocumentEdit::Patch(edits) = log.entries()[0].edit {
                    assert forall|j: int| 0 <= j < edits@.len() implies
                        !targets::touches(#[trigger] edits@[j], n) by { assert(j == 0); }
                }
            }
        }
        document_winners::patch(&initial, &log, &effects.undone);
        assert(ready(&log, &effects));
        assert(aligned(&log, &effects));
        assert(!effects.undone.inactive(id));
    }

    let mut state = (log, effects);
    let mut history = UndoHistory::default();
    let mut clock = LamportClock::default();
    let end = Endpoint {
        session: SessionId(1),
        anchor: Anchor { block: root, target: Target::Boundary { node: root, side: Side::After } },
        affinity: Affinity::Downstream,
    };
    let start = Endpoint {
        anchor: Anchor { block: root, target: Target::Boundary { node: root, side: Side::Before } },
        affinity: Affinity::Upstream,
        ..end
    };
    let before = Selection { anchor: start, focus: start };
    let after = Selection { anchor: end, focus: end };
    let mut selection = before;
    crate::edit_group::record(&mut history, &mut selection, &mut clock, id, before, after, None);
    let undo_id = OperationId { sequence: 2, ..id };
    proof {
        assert(history.entries().len() == 1);
        assert(history.entries()[0].operations@ == seq![id]);
        assert(crate::document_local::linked(state, seq![id], 1));
    }
    let run = crate::document_cycle::cycle(&mut history, &mut selection, &mut clock,
        &mut state, id.writer, vec![id], vec![undo_id]);
    assert(run@.0 == before && selection == after);
    assert(seq![id][0] == id);
    assert(seq![id].contains(id));
    assert(run@.2.1.undone.inactive(id));
    assert(!state.1.undone.inactive(id));
    assert(state.0.entries().len() == 3 && clock.time() == 3);
}
}
