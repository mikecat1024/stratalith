use crate::{
    Edit, EditError, FIRST_TEXT, NodeId, NodeKind, NodeMap, OperationId, ROOT_PARAGRAPH,
    cursor::{pending_width, subtree_width}, current_text::{self, current}, diff_budget::amount,
    dispatch::ChangeSet, first_applied::{self, installed}, first_cut, first_diff,
    first_projection::{contents, first, materialized, visible_sites}, kind,
    numbering::{cursor, prefix}, projection_trace::{consistent, effect, state},
    propose::{Sites, prepared}, rebuild::History, reconstruct::rebuilt, remap::Change,
    removals::live_block, replay_layout::{scan_witness::sites, walk::keys},
    replica_write::{Destination, Projection}, reservations::plan, stream::{Source, source},
    structural_batch::outcome, structural_width::fits, trace::single_replace, visible_install::aligned,
};
use vstd::prelude::*;

verus! {
pub(crate) type Answer = Result<Option<ChangeSet>, EditError>;
pub(crate) type Output = (Projection, NodeMap, Answer);

// The original paragraph is retained across every revision. Once the
// first leaf receives its ID, hiding it only clears the live binding.
pub(crate) open spec fn hidden(view: Projection, known: bool) -> bool {
    let doc = view.document;
    let m = doc.arena.nodes@;
    let roots = Map::empty().insert(ROOT_PARAGRAPH, NodeId(0));
    &&& doc.blocks@ == seq![NodeId(0)]
    &&& doc.arena.next_id == if known { 2u64 } else { 1u64 }
    &&& m.dom() == set![0u64] && m[0].id == NodeId(0)
    &&& m[0].kind == NodeKind::Paragraph(kind::Paragraph)
    &&& m[0].parent.is_none() && m[0].children@.len() == 0
    &&& view.known@ == if known { roots.insert(FIRST_TEXT, NodeId(1)) } else { roots }
}

pub(crate) open spec fn phase(view: Projection, text: Seq<char>, known: bool, show: bool) -> bool {
    if show {
        let k = view.document.arena.nodes@[1].kind;
        known && installed(view, k) && (k matches NodeKind::Text(t) && t.0@ == text)
    } else { hidden(view, known) }
}

pub(crate) open spec fn bindings(ids: NodeMap, show: bool) -> bool {
    &&& ids.key(NodeId(0)) == Some(ROOT_PARAGRAPH) && ids.back(ROOT_PARAGRAPH) == Some(NodeId(0))
    &&& if show {
        ids.key(NodeId(1)) == Some(FIRST_TEXT) && ids.back(FIRST_TEXT) == Some(NodeId(1))
    } else { ids.back(FIRST_TEXT).is_none() }
}

pub(crate) open spec fn valid(view: Projection, ids: NodeMap, text: Seq<char>, known: bool, show: bool) -> bool {
    &&& phase(view, text, known, show) && bindings(ids, show)
    &&& consistent(state(view)) && view.can_stage() && aligned(state(view), ids)
}

pub(crate) open spec fn change(reply: Answer, text: Seq<char>, prior: bool, show: bool) -> bool {
    let n = text.len() as usize;
    if prior == show { reply == Ok(None) }
    else {
        let delta = if show { Change::Insert { block: NodeId(0), offset: 0, len: n } }
            else { Change::Delete { block: NodeId(0), start: 0, end: n } };
        reply matches Ok(Some(cs)) && cs.0@ == seq![delta]
    }
}

// A transaction with no edits cannot fail. In that case the live
// bindings may be refreshed while the entire projection stays in place.
proof fn unchanged(
    before: Projection, after: Projection, proposed: NodeMap, edits: Seq<Edit>, result: Answer,
)
    requires edits.len() == 0, match result {
        Ok(None) => state(before) == state(after),
        Ok(Some(cs)) => edits.len() > 0 && effect(state(before), state(after), edits, proposed.keys(), Ok(cs.0@)),
        Err(e) => effect(state(before), state(after), edits, proposed.keys(), Err(e)),
    },
    ensures result == Ok(None), state(before) == state(after),
{
    if let Err(e) = result {
        assert(!single_replace(edits));
        assert(plan(before.document.arena.next_id, before.known@, proposed.keys(), edits, 0) == Ok(Map::empty()));
        assert(outcome(before.document, edits, None));
        assert(false);
    }
}

pub(crate) open spec fn transition(
    after: Projection, ids: NodeMap, result: Answer, text: Seq<char>, known: bool, prior: bool, show: bool,
) -> bool {
    valid(after, ids, text, known || show, show) && change(result, text, prior, show)
}

proof fn step(
    before: Projection, after: Projection, seed: NodeMap, ids: NodeMap,
    xs: Sites, values: Seq<NodeKind>, result: Answer, text: Seq<char>, known: bool, prior: bool, show: bool,
)
    requires
        text.len() > 0, phase(before, text, known, prior),
        xs == sites(show), contents(values, text, show),
        rebuilt(before, after, seed, ids, xs, values, result),
    ensures transition(after, ids, result, text, known, prior, show),
{
    let a = state(before);
    let b = state(after);
    let ks = keys(xs);
    let (edits, proposed) = choose|edits: Seq<Edit>, proposed: NodeMap| {
        &&& #[trigger] prepared(before, xs, values, edits)
        &&& #[trigger] prefix(before, ks, xs.len() as int, proposed)
        &&& result.is_ok() ==> proposed == ids
        &&& match result {
            Ok(None) => edits.len() == 0 && a == b,
            Ok(Some(cs)) => edits.len() > 0 && effect(a, b, edits, proposed.keys(), Ok(cs.0@)),
            Err(e) => effect(a, b, edits, proposed.keys(), Err(e)),
        }
    };
    first_diff::generated(before, text, known, prior, show, xs, values, edits, proposed);
    if show == prior {
        unchanged(before, after, proposed, edits, result);
    } else {
        assert(result != Ok(None));
        let answer = match result {
            Ok(value) => Ok(value.unwrap().0@),
            Err(e) => Err(e),
        };
        if show {
            first_applied::applied(before, after, known, values[1], proposed, edits, answer);
        } else {
            let k = before.document.arena.nodes@[1].kind;
            first_cut::applied(before, after, k, proposed, edits, answer);
        }
    }
}

proof fn counted(view: Projection, text: Seq<char>, known: bool, prior: bool, show: bool, xs: Sites)
    requires phase(view, text, known, prior), xs == sites(show),
    ensures cursor(view, keys(xs), xs.len() as int) <= 2,
{
    reveal_with_fuel(cursor, 3);
    assert(keys(xs)[0] == ROOT_PARAGRAPH);
    assert(cursor(view, keys(xs), 1) == view.document.arena.next_id);
    if show { assert(keys(xs)[1] == FIRST_TEXT); }
}

proof fn finished(
    h: &History, id: OperationId, text: Seq<char>, known: bool, prior: bool, show: bool,
    before: Projection, after: Projection, seed: NodeMap, ids: NodeMap, result: Answer,
)
    requires
        first(h, id, text, show), h.covered(), phase(before, text, known, prior), text.len() > 0,
        h.outcome(before, after, seed, ids, result),
    ensures transition(after, ids, result, text, known, prior, show),
{
    hide(History::linked);
    hide(crate::log_activity::canonical);
    let texts = &h.effects.texts;
    let (xs, kinds, flag) = choose|xs: Sites, kinds: Source, flag: bool| {
        &&& #[trigger] h.shown(xs, kinds, flag)
        &&& current_text::result(before, after, seed, ids, texts, xs, kinds, flag, result)
    };
    visible_sites(h, id, text, show, xs, kinds, flag);
    counted(before, text, known, prior, show, xs);
    let values = choose|vs: Seq<NodeKind>| #[trigger] current(texts, xs, source(kinds, flag), vs)
        && rebuilt(before, after, seed, ids, xs, vs, result);
    materialized(h, id, text, show, xs, kinds, flag, values);
    step(before, after, seed, ids, xs, values, result, text, known, prior, show);
}

proof fn room(before: Projection, values: Seq<NodeKind>, text: Seq<char>, known: bool, prior: bool, show: bool)
    requires
        phase(before, text, known, prior), contents(values, text, show), text.len() <= usize::MAX,
        prior && show ==> 2 * text.len() <= usize::MAX,
    ensures fits(before.document, amount(values, values.len() as int)),
{
    let m = before.document.arena.nodes@;
    reveal_with_fuel(amount, 3);
    let width = amount(values, values.len() as int);
    assert(width <= text.len());
    if !show { assert(width == 0); }
    reveal_with_fuel(pending_width, 3);
    if prior {
        assert(m.dom().len() == 2);
        assert(crate::traversal::advance(m, seq![NodeId(0)], true) =~= seq![NodeId(1)]);
        assert(subtree_width(m, NodeId(0)) == text.len());
    } else {
        assert(m.dom().len() == 1);
        assert(subtree_width(m, NodeId(0)) == 0);
    }
    assert forall|b: NodeId| #[trigger] live_block(m, b) implies subtree_width(m, b) + width <= usize::MAX by {
        assert(b == NodeId(0));
    }
}

pub(crate) fn refresh(
    h: &History, id: OperationId, view: &mut Projection, ids: &mut NodeMap,
    Ghost(text): Ghost<Seq<char>>, Ghost(known): Ghost<bool>, Ghost(prior): Ghost<bool>, Ghost(show): Ghost<bool>,
) -> (result: Answer)
    requires
        first(h, id, text, show), 0 < text.len() <= usize::MAX,
        prior && show ==> 2 * text.len() <= usize::MAX,
        phase(*old(view), text, known, prior), consistent(state(*old(view))), old(view).can_stage(),
        aligned(state(*old(view)), *old(ids)),
    ensures transition(*final(view), *final(ids), result, text, known, prior, show),
{
    proof {
        h.inputs();
        assert forall|xs: Sites, kinds: Source, flag: bool, values: Seq<NodeKind>|
            #[trigger] h.shown(xs, kinds, flag)
            && #[trigger] current(&h.effects.texts, xs, source(kinds, flag), values)
            implies fits(view.document, amount(values, values.len() as int)) by {
            materialized(h, id, text, show, xs, kinds, flag, values);
            room(*view, values, text, known, prior, show);
        }
    }
    let mut target = Destination::begin(view, false);
    let fresh = target.view().unissued_node_ids();
    let result = h.update(&mut target, ids, fresh);
    target.finish(result.is_ok());
    proof { finished(h, id, text, known, prior, show, *old(view), *view, *old(ids), *ids, result); }
    result
}
}
