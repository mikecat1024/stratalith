use crate::{ApplyError, ApplyOutcome, DocumentEdit, DocumentOperation, LamportClock, NodeEdit};
use crate::{NodeKind, OperationId, Selection, TextEdit, TextOperation, TextReplica, FIRST_TEXT, ROOT_PARAGRAPH};
use crate::{document_log::Log, document_patch, document_trace::{valid, State}, first_replay::{displayed, replay}};
use crate::replay::issued;
use vstd::{prelude::*, std_specs::btree::lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq};

verus! {
pub(crate) fn read(s: &State) -> (r: String)
    requires valid(*s), s.1.texts@.contains_key(FIRST_TEXT),
    ensures r@ == s.1.texts@[FIRST_TEXT].rendered(),
{
    let found = s.1.texts.get(&FIRST_TEXT);
    proof {
        crate::operation_order::order_laws();
        lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq(&s.1.texts, &FIRST_TEXT, found);
        crate::text_replica::validity(&s.1.texts@[FIRST_TEXT]);
    }
    found.unwrap().text()
}

pub(crate) open spec fn written(s: State, id: OperationId, body: Seq<char>) -> bool {
    &&& crate::document_local::linked(s, seq![id], id.sequence)
    &&& crate::document_render::origins(s)
    &&& crate::targets::changes(&s.0, id, FIRST_TEXT)
    &&& s.0.entries().len() == 1 && s.0.entries()[0].id == id
    &&& s.0.entries()[0].edit is Patch
    &&& !s.1.undone.inactive(id)
    &&& crate::first_cycle::seeded(s, id, FIRST_TEXT, body)
}

// Construct the input to document admission. The editor's tree diff and
// selection resolution are separate obligations. No callback contract is
// needed for a patch using just the built-in paragraph and its first text.
pub(crate) fn write<
    R: Fn(&Log, OperationId) -> Result<(), ApplyError> + Copy,
    V: Fn(&TextReplica, OperationId, &TextEdit) -> Result<(), ApplyError>,
    M: Fn(&NodeEdit) -> Result<(), ApplyError>,
    A: Fn(&mut TextReplica, &TextOperation) -> Result<ApplyOutcome, ApplyError>,
>(
    writer: [u8; 16], body: String,
    reference: R, validate_existing: V, relocate: M, apply_existing: A,
) -> (s: State)
    requires 0 < body@.len() <= u32::MAX as int + 1,
    ensures written(s, issued(writer, 1), body@), document_patch::initial(s.0.entries()[0], body@),
{
    let clock = LamportClock::default();
    let id = crate::issue::next(writer, &clock).unwrap();
    let (mut log, mut effects) = crate::selective::empty();
    let edit = TextReplica::default().prepare_replace(0..0, body).unwrap();
    let op = DocumentOperation {
        id, dependencies: Vec::new(),
        edit: DocumentEdit::Patch(vec![
            NodeEdit::Place { node: FIRST_TEXT, parent: Some(ROOT_PARAGRAPH), after: None },
            NodeEdit::Kind { node: FIRST_TEXT, kind: NodeKind::Text(crate::kind::Text(String::new())) },
            NodeEdit::Text { node: FIRST_TEXT, edit },
        ]),
    };
    proof {
        assert(id == issued(writer, 1));
        assert(document_patch::initial(op, body@));
    }
    let reply = document_patch::apply(&mut log, &mut effects, &op, reference,
        validate_existing, relocate, apply_existing);
    assert(reply == Ok(ApplyOutcome::Applied));
    assert(seq![id][0] == id);
    assert(log.index()[id] == 0);
    (log, effects)
}

fn insert<
    R: Fn(&Log, OperationId) -> Result<(), ApplyError> + Copy,
    V: Fn(&TextReplica, OperationId, &TextEdit) -> Result<(), ApplyError>,
    M: Fn(&NodeEdit) -> Result<(), ApplyError>,
    A: Fn(&mut TextReplica, &TextOperation) -> Result<ApplyOutcome, ApplyError>,
>(
    writer: [u8; 16], body: String, before: Selection, after: Selection,
    reference: R, validate_existing: V, relocate: M, apply_existing: A,
) -> (run: Ghost<(State, State, State)>)
    requires 0 < body@.len() <= u32::MAX as int + 1,
    ensures ({
        let (written, undone, restored) = run@;
        let id = issued(writer, 1);
        &&& valid(written) && valid(undone) && valid(restored)
        &&& written.0.entries().len() == 1 && written.0.entries()[0].id == id
        &&& undone.0.entries().len() == 2 && restored.0.entries().len() == 3
        &&& displayed(written, FIRST_TEXT, id, body@)
        &&& displayed(undone, FIRST_TEXT, id, seq![])
        &&& displayed(restored, FIRST_TEXT, id, body@)
        &&& !written.1.undone.inactive(id) && undone.1.undone.inactive(id)
        &&& !restored.1.undone.inactive(id)
    }),
{
    let mut state = write(writer, body, reference, validate_existing, relocate, apply_existing);
    let id = state.0.records()[0].id;
    let ghost written = state;
    let first = read(&state);
    let middle = replay(&mut state, id, FIRST_TEXT, before, after, Ghost(body@));
    let last = read(&state);
    assert(first@ == body@ && last@ == body@);
    Ghost((written, middle@, state))
}

#[verifier::spinoff_prover]
fn witness<
    R: Fn(&Log, OperationId) -> Result<(), ApplyError> + Copy,
    V: Fn(&TextReplica, OperationId, &TextEdit) -> Result<(), ApplyError>,
    M: Fn(&NodeEdit) -> Result<(), ApplyError>,
    A: Fn(&mut TextReplica, &TextOperation) -> Result<ApplyOutcome, ApplyError>,
>(before: Selection, after: Selection, reference: R, validate_existing: V, relocate: M, apply_existing: A) {
    hide(valid);
    let mut body = String::new();
    body.push('猫');
    body.push('🌱');
    assert(body@ =~= seq!['猫', '🌱']);
    let run = insert([1; 16], body, before, after, reference, validate_existing, relocate, apply_existing);
    let ghost r = run@.2.1.texts@[FIRST_TEXT];
    assert(r.rendered() == body@);
    assert(r.visible_ids().len() == 2);
    assert(r.rendered() =~= seq!['猫', '🌱']);
    assert(r.visible_ids()[1].character == 1);
}
}
