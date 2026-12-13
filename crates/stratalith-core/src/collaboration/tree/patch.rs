use super::{
    ApplyError, ApplyOutcome, DocumentEdit, DocumentOperation, NodeEdit, OperationId, OperationLog,
    RecordError, TextEdit, TextOperation, TextReplica, dependencies, patch_check, patch_text,
    selective::Effects,
};
#[cfg(verus_keep_ghost)]
use crate::{FIRST_TEXT, first_cycle, first_patch, first_publish, document_local, document_render, targets};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

type Log = OperationLog<OperationId, DocumentOperation>;

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn initial(op: DocumentOperation, body: Seq<char>) -> bool {
    &&& 0 < body.len() <= u32::MAX as int + 1
    &&& op.edit matches DocumentEdit::Patch(edits) && patch_check::canonical(edits@, body)
}

spec fn published(before: &Effects, after: &Effects, op: DocumentOperation) -> bool {
    &&& before.undone == after.undone
    &&& btree_map_wf(&after.texts)
    &&& forall|body: Seq<char>| #[trigger] initial(op, body) ==>
        patch_text::filled(after.texts@, op.id, FIRST_TEXT, body)
}

proof fn validated(op: DocumentOperation, body: Seq<char>)
    requires initial(op, body),
    ensures first_patch::initial(op, FIRST_TEXT, body),
{
    if let DocumentEdit::Patch(xs) = op.edit {
        first_patch::created(xs@, FIRST_TEXT, body);
    }
}

proof fn recorded(op: DocumentOperation, stored: DocumentOperation, body: Seq<char>)
    requires initial(op, body), cloned(op, stored),
    ensures initial(stored, body),
{
    if let (DocumentEdit::Patch(xs), DocumentEdit::Patch(ys)) = (op.edit, stored.edit) {
        assert(cloned(xs@[0], ys@[0]));
        assert(cloned(xs@[1], ys@[1]));
        assert(cloned(xs@[2], ys@[2]));
        assert(patch_check::canonical(ys@, body));
    }
}
}

// Check all references before mutating any text replica. Only a new record
// may reach this callback, and the log is extended after the edits succeed.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires first_publish::empty(old(log), old(state)), dependencies::admissible(old(log), op),
        exists|body: Seq<char>| #[trigger] initial(*op, body),
    ensures r == Ok(ApplyOutcome::Applied),
        final(log).entries().len() == 1, final(log).entries()[0].id == op.id,
        document_local::linked((*final(log), *final(state)), seq![op.id], op.id.sequence),
        document_render::origins((*final(log), *final(state))),
        targets::changes(final(log), op.id, FIRST_TEXT), !final(state).undone.inactive(op.id),
        forall|body: Seq<char>| #[trigger] initial(*op, body) ==>
            initial(final(log).entries()[0], body),
        forall|body: Seq<char>| #[trigger] initial(*op, body) ==>
            first_cycle::seeded((*final(log), *final(state)), op.id, FIRST_TEXT, body),
))]
pub(super) fn apply<
    R: Fn(&Log, OperationId) -> Result<(), ApplyError> + Copy,
    V: Fn(&TextReplica, OperationId, &TextEdit) -> Result<(), ApplyError>,
    M: Fn(&NodeEdit) -> Result<(), ApplyError>,
    A: Fn(&mut TextReplica, &TextOperation) -> Result<ApplyOutcome, ApplyError>,
>(
    log: &mut Log,
    state: &mut Effects,
    op: &DocumentOperation,
    reference: R,
    validate_existing: V,
    relocate: M,
    apply_existing: A,
) -> Result<ApplyOutcome, ApplyError> {
    let publish = {
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            requires first_publish::empty(prior, old(s)), dependencies::admissible(prior, op),
                exists|body: Seq<char>| #[trigger] initial(*op, body),
            ensures r == Ok(()), published(old(s), final(s), *op),
        ))]
        |prior: &Log, s: &mut Effects| -> Result<(), ApplyError> {
            dependencies::validate(prior, op)?;
            let DocumentEdit::Patch(edits) = &op.edit else {
                return Err(ApplyError::ConflictingOperation(op.id));
            };
            let check = {
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    requires reference.requires((prior, node)),
                ))]
                |node: OperationId| -> Result<(), ApplyError> { reference(prior, node) }
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                let text = choose|body: Seq<char>| #[trigger] initial(*op, body);
                assert(patch_check::canonical(edits@, text));
                validated(*op, text);
                assert(first_patch::one(edits@, FIRST_TEXT, text));
            }
            patch_check::validate(op.id, edits, &s.texts, check, validate_existing, relocate)?;
            let result = patch_text::apply(&mut s.texts, op.id, edits, apply_existing);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|body: Seq<char>| #[trigger] initial(*op, body) implies
                    patch_text::filled(s.texts@, op.id, FIRST_TEXT, body) by {
                    validated(*op, body);
                    assert(first_patch::one(edits@, FIRST_TEXT, body));
                }
            }
            result
        }
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::operation_order::order_laws();
        assert forall|s: &mut Effects| *s == *state implies
            #[trigger] publish.requires((&*log, s)) by {}
    }
    let outcome = log.try_record_with(op.id, op, state, publish);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(outcome == Ok(ApplyOutcome::Applied));
        assert(published(old(state), state, *op));
        let text = choose|body: Seq<char>| #[trigger] initial(*op, body);
        validated(*op, text);
        first_publish::committed(old(log), old(state), log, state, *op, FIRST_TEXT, text);
        assert forall|body: Seq<char>| #[trigger] initial(*op, body) implies
            initial(log.entries()[0], body) by {
            recorded(*op, log.entries().last(), body);
        }
        assert forall|body: Seq<char>| #[trigger] initial(*op, body) implies
            first_cycle::seeded((*log, *state), op.id, FIRST_TEXT, body) by {
            assert(patch_text::filled(state.texts@, op.id, FIRST_TEXT, body));
        }
    }
    match outcome {
        Ok(value) => Ok(value),
        Err(RecordError::ConflictingId) => Err(ApplyError::ConflictingOperation(op.id)),
        Err(RecordError::Apply(error)) => Err(error),
    }
}
