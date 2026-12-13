use crate::{ApplyError, ApplyOutcome, BlockSpan, Document, DocumentOperation, LamportClock, NodeEdit, NodeId, NodeMap};
use crate::{OperationId, Selection, TextEdit, TextOperation, TextReplica, FIRST_TEXT, ROOT_PARAGRAPH};
use crate::{document_log::Log, document_patch, document_trace::{valid, State}, first_replay::{displayed, replay}};
use crate::{
    Affinity, TextBlockPosition, construction::paragraph, dispatch::ChangeSet,
    first_preview, leaf_run, first_steps::{bindings, change}, first_tracked::within,
    heads::{self, Heads}, initial_patch, rebuild_initial, replay::issued, wrap::sound,
};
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

pub(crate) struct Preview {
    pub(crate) link: bool,
    pub(crate) shortcut: bool,
    pub(crate) typing_at: Option<u128>,
    pub(crate) document: Document,
    pub(crate) ids: NodeMap,
    pub(crate) changes: ChangeSet,
    pub(crate) after: BlockSpan,
    pub(crate) transported: BlockSpan,
    pub(crate) op: DocumentOperation,
}

pub(crate) open spec fn prepared(p: Preview, id: OperationId, text: Seq<char>) -> bool {
    &&& p.op.id == id && p.op.dependencies@ == seq![]
    &&& document_patch::initial(p.op, text)
    &&& paragraph(p.document, text, p.changes.records())
    &&& p.ids.valid() && p.ids.covers(p.document) && bindings(p.ids, true)
    &&& forall|local: NodeId| #[trigger] p.ids.key(local).is_some()
        ==> p.document.arena.nodes@.contains_key(local.0)
    &&& change(Ok(Some(p.changes)), text, false, true)
    &&& p.after == crate::leaf_preview::caret(NodeId(0), text) && within(p.after, text, true)
}

// Reserve the one command step, then build its patch from the staged tree.
// The leaf ID and payload come from the actual preview of the transaction.
pub(crate) fn stage(
    doc: &Document, ids: &NodeMap, heads: &Heads, empty: &State, clock: &LamportClock,
    writer: [u8; 16], before: BlockSpan, body: String, url: bool, now: Option<u128>,
) -> (p: Preview)
    requires
        first_preview::empty(*doc), sound(*doc), ids.valid(), ids.key(NodeId(0)) == Some(ROOT_PARAGRAPH),
        heads::valid(heads), heads@ == Map::empty(), clock.time() == 0,
        crate::first_publish::empty(&empty.0, &empty.1),
        forall|local: NodeId| #[trigger] ids.key(local).is_some() ==> doc.arena.nodes@.contains_key(local.0),
        within(before, body@, false), 0 < body@.len() <= u32::MAX as int + 1,
    ensures
        prepared(p, issued(writer, 1), body@), body@.len() <= usize::MAX,
        p.transported == crate::leaf_positions::mapped(before, NodeId(0), body@),
        crate::validation::valid_span(p.document, p.transported),
        p.typing_at == now, !p.link, p.shortcut == crate::shortcut_trigger::triggers(body@),
{
    let bytes = body.as_str().as_bytes().len();
    proof {
        crate::typing::scalar_bound(body@);
        assert(bytes == vstd::utf8::encode_utf8(body@).len());
    }
    proof {
        first_preview::space(*doc, body@);
        crate::leaf_preview::empty_bounds(*doc, before);
    }
    let leaf_run::Draft { link, shortcut, step, changes, reserved, transported } = leaf_run::stage(
        doc, before, before, before, body, url, crate::command_input::Intent::Insert,
        now, writer, clock);
    let id = reserved.unwrap()[0];
    let (document, after, suffix) = (step.document, step.after, step.suffix);
    assert(id == issued(writer, 1));
    proof { first_preview::initial(*doc, body, document, changes.records()); }
    let known = std::collections::HashSet::new();
    let source = initial_patch::Source { log: &empty.0, known: &known, effects: &empty.1, heads };
    let (op, ids) = initial_patch::prepare(doc, ids, &document, source, suffix, id).unwrap().unwrap();
    assert(document_patch::initial(op, body@));
    Preview { link, shortcut, typing_at: step.typing_at, document, ids, changes, after, transported, op }
}

// Admission never invokes callbacks for existing runs on this patch.
pub(crate) fn admit<
    R: Fn(&Log, OperationId) -> Result<(), ApplyError> + Copy,
    V: Fn(&TextReplica, OperationId, &TextEdit) -> Result<(), ApplyError>,
    M: Fn(&NodeEdit) -> Result<(), ApplyError>,
    A: Fn(&mut TextReplica, &TextOperation) -> Result<ApplyOutcome, ApplyError>,
>(
    mut s: State, op: &DocumentOperation, Ghost(text): Ghost<Seq<char>>,
    reference: R, validate_existing: V, relocate: M, apply_existing: A,
) -> (out: State)
    requires
        crate::first_publish::empty(&s.0, &s.1), document_patch::initial(*op, text),
        op.id.operation == 0, op.id.sequence == 1, op.dependencies@ == seq![],
    ensures written(out, op.id, text), document_patch::initial(out.0.entries()[0], text),
{
    let reply = document_patch::apply(&mut s.0, &mut s.1, op, reference,
        validate_existing, relocate, apply_existing);
    assert(reply == Ok(ApplyOutcome::Applied));
    assert(seq![op.id][0] == op.id);
    assert(s.0.index()[op.id] == 0);
    s
}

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
    let (view, ids, _, _) = rebuild_initial::initial();
    let clock = LamportClock::default();
    let heads = heads::empty();
    let empty = crate::selective::empty();
    let start = TextBlockPosition { block: NodeId(0), offset: 0, affinity: Affinity::Downstream };
    let before = BlockSpan::caret(start);
    proof { crate::commit::unpack(before, start, start); }
    let preview = stage(
        &view.document, &ids, &heads, &empty, &clock, writer, before, body, false, None);
    admit(empty, &preview.op, Ghost(body@),
        reference, validate_existing, relocate, apply_existing)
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
