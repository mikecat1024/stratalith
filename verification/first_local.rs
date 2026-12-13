//! A single local insertion followed by any mix of undo and redo requests.
//! The transaction determines the preview, patch and caret. Capture the
//! saved selection against the preview and resolve it on the published tree.
use crate::{
    ApplyError, ApplyOutcome, BlockSpan, HistoryCommand, LamportClock, NodeEdit, NodeMap,
    OperationId, Selection, TextEdit, TextOperation, TextReplica, document_cycle::delivered,
    document_log::Log, document_trace::State, edit_group::extends, endpoint::SessionId,
    first_group::{self, Groups}, first_handles::{self, saved}, first_insert::{self, Preview, prepared, written},
    first_local_log as log, first_saved::fits_text, first_steps::{self, Answer, change, refresh},
    first_tracked::{Saved, observe, stored, within}, rebuild::History, rebuild_initial,
    heads::{self, Heads}, projection_trace::{consistent, state}, replay::issued,
    replica_write::Projection, selective, text_reads, undo_update::Stamp,
    visible_install::aligned,
};
use std::collections::BTreeSet;
use vstd::{prelude::*, std_specs::btree::btree_set_wf};

verus! {
struct Input {
    typing_at: Option<u128>,
    session: SessionId,
    id: OperationId,
    before: BlockSpan,
    after: BlockSpan,
}

struct Revision {
    state: State,
    heads: Heads,
    groups: Groups,
    current: Selection,
    clock: LamportClock,
    view: Projection,
    ids: NodeMap,
    answer: Answer,
    span: BlockSpan,
}

spec fn valid_input(p: Input, text: Seq<char>) -> bool {
    &&& 0 < text.len() <= usize::MAX
    &&& within(p.before, text, false) && within(p.after, text, true)
}

spec fn visible(commands: Seq<HistoryCommand>, i: int) -> bool {
    i == 0 || commands[i - 1] is Redo
}

// Before the first Undo all Redo requests have no target. Once the group
// has been undone, restoring its text does not reopen it for typing.
spec fn uninterrupted(commands: Seq<HistoryCommand>, i: int) -> bool {
    forall|j: int| 0 <= j < i ==> (#[trigger] commands[j]) is Redo
}

spec fn timely(first: Option<u128>, next: Option<u128>) -> bool {
    match (first, next) {
        (Some(a), Some(b)) => 0 <= b - a <= 500_000_000,
        _ => false,
    }
}

spec fn continuation(r: Revision, first: Option<u128>, uninterrupted_typing: bool) -> bool {
    forall|next: Option<u128>| #[trigger] extends(r.groups, r.current, next)
        == (uninterrupted_typing && timely(first, next))
}

spec fn coherent(r: Revision, p: Input, text: Seq<char>, show: bool) -> bool {
    let g = r.groups.entries()[0];
    &&& g.last_typing_at == p.typing_at
    &&& first_group::current(&r.heads, r.state, p.id, r.clock.time())
    &&& first_group::synced(r.groups, r.current, r.clock, r.state, p.id, g.before, g.after, show)
    &&& saved(g.before, p.session, p.before, p.id, text, false)
    &&& saved(g.after, p.session, p.after, p.id, text, true)
    &&& log::ready(r.state, p.id, text, show)
    &&& first_steps::valid(r.view, r.ids, text, true, show)
    &&& r.span == if show { p.after } else { p.before }
}

proof fn grouping(r: Revision, p: Input, text: Seq<char>, show: bool)
    requires coherent(r, p, text, show),
    ensures continuation(r, p.typing_at, r.groups.is_open()),
{
    hide(first_group::current);
    hide(saved);
    hide(log::ready);
    hide(first_steps::valid);
    assert(r.groups.entries().last() == r.groups.entries()[0]);
    if r.groups.is_open() {
        assert(show);
        assert(r.groups.entries().last().after == r.current);
    }
    assert forall|next: Option<u128>| #[trigger] extends(r.groups, r.current, next)
        == (r.groups.is_open() && timely(p.typing_at, next)) by {
        if let (Some(a), Some(b)) = (p.typing_at, next) {
            assert((0 <= b - a <= 500_000_000) == (a <= b <= a + 500_000_000));
        }
    }
}

spec fn transition(a: Revision, b: Revision, id: OperationId, prior: bool, show: bool) -> bool {
    &&& b.groups.entries() == a.groups.entries()
    &&& if prior == show {
        &&& b.heads == a.heads && b.state == a.state && b.clock == a.clock && b.groups == a.groups
        &&& b.view == a.view && b.ids == a.ids && b.current == a.current && b.span == a.span
    } else {
        &&& !b.groups.is_open()
        &&& b.clock.time() == a.clock.time() + 1
        &&& delivered(a.state, b.state, seq![id], issued(id.writer, a.clock.time() + 1),
            prior, seq![issued(id.writer, a.clock.time() as int)])
    }
}

proof fn advance_open(commands: Seq<HistoryCommand>, i: int, a: Revision, b: Revision, id: OperationId)
    requires
        0 <= i < commands.len(), a.groups.is_open() == uninterrupted(commands, i),
        transition(a, b, id, visible(commands, i), visible(commands, i+1)),
    ensures b.groups.is_open() == uninterrupted(commands, i+1),
{
    hide(delivered);
    if uninterrupted(commands, i) && i > 0 {
        assert(commands[i-1] is Redo);
    }
    if uninterrupted(commands, i+1) {
        assert(commands[i] is Redo);
        assert(uninterrupted(commands, i));
    } else if uninterrupted(commands, i) && (commands[i] is Redo) {
        assert forall|j: int| 0 <= j < i+1 implies (#[trigger] commands[j]) is Redo by {
            if j < i { assert(commands[j] is Redo); }
        }
    }
}

spec fn prefix(
    commands: Seq<HistoryCommand>, p: Input, text: Seq<char>, rs: Seq<Revision>, i: int,
) -> bool {
    let prior = i > 0 && visible(commands, i - 1);
    let show = visible(commands, i);
    let r = rs[i];
    &&& coherent(r, p, text, show)
    &&& r.groups.is_open() == uninterrupted(commands, i)
    &&& continuation(r, p.typing_at, uninterrupted(commands, i))
    &&& change(r.answer, text, prior, show)
    &&& if i == 0 { written(r.state, p.id, text) && r.clock.time() == 1 }
        else { transition(rs[i-1], r, p.id, prior, show) }
}

#[verifier::opaque]
spec fn recorded(commands: Seq<HistoryCommand>, p: Input, text: Seq<char>, rs: Seq<Revision>) -> bool {
    &&& 0 < rs.len() <= commands.len() + 1
    &&& forall|i: int| 0 <= i < rs.len() ==> #[trigger] prefix(commands, p, text, rs, i)
}

proof fn start(commands: Seq<HistoryCommand>, p: Input, text: Seq<char>, r: Revision)
    requires
        coherent(r, p, text, true), written(r.state, p.id, text),
        r.clock.time() == 1, r.groups.is_open(), change(r.answer, text, false, true),
    ensures recorded(commands, p, text, seq![r]),
{
    hide(coherent);
    hide(written);
    hide(continuation);
    grouping(r, p, text, true);
    reveal(recorded);
    assert(seq![r][0] == r);
    assert(prefix(commands, p, text, seq![r], 0));
}

proof fn extend(
    commands: Seq<HistoryCommand>, p: Input, text: Seq<char>, rs: Seq<Revision>, r: Revision,
)
    requires
        recorded(commands, p, text, rs), 0 < rs.len() <= commands.len(),
        coherent(r, p, text, visible(commands, rs.len() as int)),
        change(r.answer, text, visible(commands, rs.len()-1), visible(commands, rs.len() as int)),
        transition(rs.last(), r, p.id, visible(commands, rs.len()-1), visible(commands, rs.len() as int)),
    ensures recorded(commands, p, text, rs.push(r)),
{
    hide(coherent);
    hide(transition);
    hide(written);
    hide(change);
    hide(continuation);
    reveal(recorded);
    let last = rs.len() - 1;
    assert(prefix(commands, p, text, rs, last));
    assert(rs.last() == rs[last]);
    advance_open(commands, last, rs.last(), r, p.id);
    grouping(r, p, text, visible(commands, rs.len() as int));
    let next = rs.push(r);
    assert forall|i: int| 0 <= i < next.len() implies #[trigger] prefix(commands, p, text, next, i) by {
        if i < rs.len() {
            assert(prefix(commands, p, text, rs, i));
            assert(next[i] == rs[i]);
            if i > 0 { assert(next[i-1] == rs[i-1]); }
        } else {
            assert(i == rs.len() && next[i] == r && next[i-1] == rs.last());
        }
    }
}

// Compare the two observations by content. Internal vector capacities and
// representation of the node maps need not be identical across projections.
spec fn agrees(preview: Preview, r: Revision, text: Seq<char>) -> bool {
    let doc = r.view.document;
    let changes = preview.changes.records();
    &&& crate::construction::paragraph(preview.document, text, changes)
    &&& crate::construction::paragraph(doc, text, changes)
    &&& r.answer matches Ok(Some(cs)) && cs.records() == changes
    &&& forall|k: u64| #[trigger] doc.arena.nodes@.contains_key(k) ==>
        r.ids.key(crate::NodeId(k)) == preview.ids.key(crate::NodeId(k))
}

fn begin(
    s: State, id: OperationId, session: SessionId, a: Selection, after: BlockSpan,
    mut view: Projection, mut ids: NodeMap, preview: &Preview, heads: Heads, clock: LamportClock,
    index: &BTreeSet<Stamp>, Ghost(text): Ghost<Seq<char>>, Ghost(p): Ghost<Input>,
) -> (r: Revision)
    requires
        p.session == session, p.id == id, p.after == after, valid_input(p, text),
        p.typing_at == preview.typing_at,
        saved(a, session, p.before, id, text, false), prepared(*preview, id, text),
        consistent(state(view)), view.can_stage(), aligned(state(view), ids),
        crate::diff_witness::published(view, crate::ROOT_PARAGRAPH),
        heads::valid(&heads), heads@ == Map::empty(), clock.time() == 0,
        id.operation == 0, id.sequence == 1, written(s, id, text),
        crate::document_patch::initial(s.0.entries()[0], text),
        btree_set_wf(index), index@ == set![(id.sequence, id)],
    ensures
        coherent(r, p, text, true), r.state == s, r.clock.time() == 1, r.groups.is_open(),
        change(r.answer, text, false, true), agrees(*preview, r, text),
{
    proof {
        log::begin(s, id, text);
        log::project(s, index, id, text, true);
    }
    let history = History { log: &s.0, effects: &s.1, index };
    let answer = refresh(&history, id, &mut view, &mut ids,
        Ghost(text), Ghost(false), Ghost(false), Ghost(true));
    assert(crate::construction::paragraph(preview.document, text, preview.changes.records()));
    let b = first_handles::capture_preview(&preview.document, &preview.ids, &s.1.texts,
        session, after, Ghost(id), Ghost(text));
    let (groups, current, clock) = first_group::begin(&s, id, a, b, clock, preview.typing_at);
    let span = first_handles::resolve(&view, &ids, &s.1.texts, session, current,
        Ghost(after), Ghost(id), Ghost(text), Ghost(true));
    let heads = first_group::initial(&s, id, heads);
    proof {
        let m = view.document.arena.nodes@;
        assert(crate::first_applied::changes(m[1].kind) == preview.changes.records());
        assert forall|k: u64| #[trigger] m.contains_key(k) implies
            ids.key(crate::NodeId(k)) == preview.ids.key(crate::NodeId(k)) by {
            assert(k == 0 || k == 1);
        }
    }
    Revision { state: s, heads, groups, current, clock, view, ids, answer, span }
}

fn step(
    r: &mut Revision, id: OperationId, session: SessionId, index: &BTreeSet<Stamp>,
    command: HistoryCommand, Ghost(text): Ghost<Seq<char>>, Ghost(p): Ghost<Input>, Ghost(prior): Ghost<bool>,
)
    requires
        valid_input(p, text), p.id == id, p.session == session,
        btree_set_wf(index), index@ == set![(id.sequence, id)],
        coherent(*old(r), p, text, prior), old(r).clock.time() < u64::MAX,
    ensures
        coherent(*final(r), p, text, command is Redo),
        transition(*old(r), *final(r), id, prior, command is Redo),
        change(final(r).answer, text, prior, command is Redo),
        final(r).clock.time() <= old(r).clock.time() + 1,
{
    let ghost g = r.groups.entries()[0];
    let ghost time = r.clock.time();
    let ghost show = command is Redo;
    let changed = first_group::request(&mut r.groups, &mut r.current, &mut r.clock, &mut r.state,
        &mut r.heads, id, command, Ghost(g.before), Ghost(g.after), Ghost(prior));
    if !changed {
        r.answer = Ok(None);
        return;
    }
    proof {
        log::next(old(r).state, r.state, id, text, prior, issued(id.writer, time + 1),
            seq![issued(id.writer, time as int)]);
        log::project(r.state, index, id, text, show);
    }
    let history = History { log: &r.state.0, effects: &r.state.1, index };
    r.answer = refresh(&history, id, &mut r.view, &mut r.ids, Ghost(text), Ghost(true),
        Ghost(prior), Ghost(show));
    let ghost expected = if show { p.after } else { p.before };
    assert(saved(r.current, session, expected, id, text, show));
    r.span = first_handles::resolve(&r.view, &r.ids, &r.state.1.texts, session, r.current,
        Ghost(expected), Ghost(id), Ghost(text), Ghost(show));
}
type ResultTrace = (Ghost<Seq<Revision>>, BlockSpan, Option<Saved>);

spec fn complete(
    commands: Seq<HistoryCommand>, p: Input, text: Seq<char>, save: bool, out: ResultTrace,
) -> bool {
    let rs = out.0@;
    &&& rs.len() == commands.len() + 1
    &&& forall|i: int| 0 <= i <= commands.len() ==> #[trigger] prefix(commands, p, text, rs, i)
    &&& out.1 == rs.last().span
    &&& out.1 == if visible(commands, commands.len() as int) { p.after } else { p.before }
    &&& stored(rs.last().view.document, out.1, save, out.2)
}

#[verifier::spinoff_prover]
fn run(
    mut r: Revision, commands: &[HistoryCommand], session: SessionId, id: OperationId,
    index: &BTreeSet<Stamp>, save: bool, Ghost(text): Ghost<Seq<char>>, Ghost(p): Ghost<Input>,
) -> (out: ResultTrace)
    requires
        valid_input(p, text), p.id == id, p.session == session, commands.len() < u64::MAX,
        btree_set_wf(index), index@ == set![(id.sequence, id)], save ==> fits_text(text),
        coherent(r, p, text, true), written(r.state, id, text),
        r.clock.time() == 1, r.groups.is_open(), change(r.answer, text, false, true),
    ensures complete(commands@, p, text, save, out), out.0@[0] == r,
{
    hide(prefix);
    hide(transition);
    hide(change);
    hide(written);
    hide(stored);
    hide(first_group::current);
    hide(first_group::synced);
    hide(log::ready);
    hide(saved);
    hide(first_steps::valid);
    let ghost first = r;
    let ghost mut rs = seq![r];
    proof {
        start(commands@, p, text, r);
        assert(rs.last() == r);
    }
    let mut i = 0;
    while i < commands.len()
        invariant
            i <= commands.len() < u64::MAX, r.clock.time() <= i + 1,
            valid_input(p, text), p.id == id, p.session == session,
            btree_set_wf(index), index@ == set![(id.sequence, id)], save ==> fits_text(text),
            coherent(r, p, text, visible(commands@, i as int)),
            rs.len() == i + 1, rs.last() == r, rs[0] == first, recorded(commands@, p, text, rs),
        decreases commands.len() - i,
    {
        step(&mut r, id, session, index, commands[i], Ghost(text), Ghost(p),
            Ghost(visible(commands@, i as int)));
        proof {
            assert(visible(commands@, i + 1) == (commands@[i as int] is Redo));
            extend(commands@, p, text, rs, r);
            rs = rs.push(r);
        }
        i += 1;
    }
    let ghost show = visible(commands@, i as int);
    let saved = observe(&r.view, &r.ids, Ghost(text), Ghost(show), r.span, save);
    proof { reveal(recorded); }
    (Ghost(rs), r.span, saved)
}

// None records the caret computed by the staged insertion. An explicit
// span exercises the more general history contract for either direction.
spec fn selection(text: Seq<char>, override_span: Option<BlockSpan>) -> BlockSpan {
    match override_span {
        None => crate::leaf_preview::caret(crate::NodeId(0), text),
        Some(span) => span,
    }
}

fn execute<
    R: Fn(&Log, OperationId) -> Result<(), ApplyError> + Copy,
    V: Fn(&TextReplica, OperationId, &TextEdit) -> Result<(), ApplyError>,
    M: Fn(&NodeEdit) -> Result<(), ApplyError>,
    A: Fn(&mut TextReplica, &TextOperation) -> Result<ApplyOutcome, ApplyError>,
>(
    writer: [u8; 16], body: String, commands: &[HistoryCommand], session: SessionId,
    before: BlockSpan, override_span: Option<BlockSpan>, url: bool, now: Option<u128>, save: bool,
    reference: R, validate_existing: V, relocate: M, apply_existing: A,
) -> (out: (ResultTrace, Ghost<Preview>))
    requires
        0 < body@.len() <= u32::MAX as int + 1, body@.len() <= usize::MAX,
        within(before, body@, false),
        override_span matches Some(span) ==> within(span, body@, true),
        commands.len() < u64::MAX, save ==> fits_text(body@),
    ensures
        prepared(out.1@, issued(writer, 1), body@),
        crate::validation::valid_span(out.1@.document, out.1@.transported),
        out.1@.transported == crate::leaf_positions::mapped(before, crate::NodeId(0), body@),
        out.1@.typing_at == now, !out.1@.link, out.1@.shortcut == crate::shortcut_trigger::triggers(body@),
        agrees(out.1@, out.0.0@[0], body@),
        complete(commands@, Input { id: issued(writer, 1), session, before, typing_at: now,
            after: selection(body@, override_span) }, body@, save, out.0),
{
    let (view, ids, _, _) = rebuild_initial::initial();
    let empty = selective::empty();
    let heads = heads::empty();
    let clock = LamportClock::default();
    proof { text_reads::from_effects(&empty.0, &empty.1); }
    let a = first_handles::capture(&view, &ids, &empty.1.texts, session, before,
        Ghost(issued(writer, 1)), Ghost(body@), Ghost(false));
    let resolved = first_handles::resolve(&view, &ids, &empty.1.texts, session, a,
        Ghost(before), Ghost(issued(writer, 1)), Ghost(body@), Ghost(false));
    let preview = first_insert::stage(
        &view.document, &ids, &heads, &empty, &clock, writer, resolved, body, url, now);
    let after = match override_span { Some(span) => span, None => preview.after };
    let s = first_insert::admit(empty, &preview.op, Ghost(body@),
        reference, validate_existing, relocate, apply_existing);
    let (id, index) = crate::first_delivery::recorded(&s, Ghost(body@));
    let ghost p = Input { id, session, before, after, typing_at: now };
    let r = begin(s, id, session, a, after, view, ids, &preview, heads, clock,
        &index, Ghost(body@), Ghost(p));
    let trace = run(r, commands, session, id, &index, save, Ghost(body@), Ghost(p));
    (trace, Ghost(preview))
}

#[verifier::spinoff_prover]
fn witness<
    R: Fn(&Log, OperationId) -> Result<(), ApplyError> + Copy,
    V: Fn(&TextReplica, OperationId, &TextEdit) -> Result<(), ApplyError>,
    M: Fn(&NodeEdit) -> Result<(), ApplyError>,
    A: Fn(&mut TextReplica, &TextOperation) -> Result<ApplyOutcome, ApplyError>,
>(
    session: SessionId, reference: R, validate_existing: V, relocate: M, apply_existing: A,
) {
    use crate::{Affinity, NodeId, TextBlockPosition};
    use vstd::utf8::encode_utf8_push;

    let a = TextBlockPosition { block: NodeId(0), offset: 0, affinity: Affinity::Downstream };
    let b = TextBlockPosition { block: NodeId(0), offset: 0, affinity: Affinity::Upstream };
    let before = BlockSpan::new(a, b);
    let mut body = String::new();
    body.push('猫');
    body.push('🌱');
    proof {
        crate::commit::unpack(before, a, b);
        assert(body@ =~= seq!['猫', '🌱']);
        encode_utf8_push(seq![], '猫');
        encode_utf8_push(seq!['猫'], '🌱');
        assert(seq!['猫'].push('🌱') =~= body@);
        assert(fits_text(body@));
    }
    let commands = [
        HistoryCommand::Redo, HistoryCommand::Undo, HistoryCommand::Undo,
        HistoryCommand::Redo, HistoryCommand::Redo,
    ];
    let writer = [1u8; 16];
    let ((trace, span, saved), preview) = execute::<R, V, M, A>(
        writer, body, &commands, session, before, None, false, Some(500_000_000), true,
        reference, validate_existing, relocate, apply_existing,
    );
    proof {
        let p = Input { id: issued(writer, 1), session, before, typing_at: Some(500_000_000),
            after: crate::leaf_preview::caret(NodeId(0), body@) };
        assert(preview@.transported.anchor == (TextBlockPosition { offset: 2, ..a }));
        assert(preview@.transported.focus == b);
        assert(preview@.after.focus == (TextBlockPosition { offset: 2, ..b }));
        assert forall|i: int| 0 <= i < body@.len() implies
            !crate::shortcut_trigger::is_marker(#[trigger] body@[i]) by {
            assert(i == 0 || i == 1);
        }
        assert(!preview@.link && !preview@.shortcut);
        let rs = trace@;
        assert(prefix(commands@, p, body@, rs, 0));
        assert(prefix(commands@, p, body@, rs, 1));
        assert(prefix(commands@, p, body@, rs, 2));
        assert(prefix(commands@, p, body@, rs, 3));
        assert(prefix(commands@, p, body@, rs, 4));
        assert(prefix(commands@, p, body@, rs, 5));
        assert(rs[1].groups == rs[0].groups && rs[1].answer == Ok(None));
        assert(uninterrupted(commands@, 1));
        assert(extends(rs[1].groups, rs[1].current, Some(1_000_000_000)));
        assert(!extends(rs[1].groups, rs[1].current, Some(1_000_000_001)));
        assert(!extends(rs[1].groups, rs[1].current, None));
        assert(rs[2].span == before);
        assert(rs[3].state == rs[2].state && rs[3].answer == Ok(None));
        assert(rs[4].span == rs[0].span);
        assert(commands@[1] is Undo);
        assert(!uninterrupted(commands@, 4));
        assert(!extends(rs[4].groups, rs[4].current, Some(1_000_000_000)));
        assert(rs[5].state == rs[4].state && rs[5].answer == Ok(None));
        assert(rs[5].clock.time() == 3);
        assert(rs[5].groups.entries()[0].last_typing_at == Some(500_000_000));
        assert(span.focus.offset == 2 && span.focus.affinity == Affinity::Upstream);
        assert(saved.is_some());
    }
}
}
