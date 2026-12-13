use crate::{
    BlockSpan, Document, EditGroup, LamportClock, PositionError, Selection, TextBlockPosition,
    UndoHistory, command_endpoints::ordered, command_input::{Intent, Plan, decision, direct, plan, timing},
    edit_group::{owned_history, record, recorded, recorded_owned, room},
    endpoint::SessionId, history_ids, issue, replay::issued, session_selection::owned,
    validation::valid_span, wrap::sound,
};
use vstd::prelude::*;

verus! {
type History = UndoHistory<EditGroup>;

pub(crate) open spec fn collapsed(t: BlockSpan) -> bool {
    t.anchor.block == t.focus.block && t.anchor.offset == t.focus.offset
}

// Expanding the input condition here keeps the grouping rule independent
// of the typing flag returned by the planner. Time is in nanoseconds.
pub(crate) open spec fn stamp(
    before: BlockSpan, target: BlockSpan, text: String, now: Option<u128>,
) -> Option<u128> {
    if before == target && collapsed(target) && text@.len() > 0 { now } else { None }
}

spec fn skip(
    doc: Document, target: BlockSpan, p: [TextBlockPosition; 2],
    text: String, url: bool, intent: Intent,
) -> bool {
    ||| text@.len() == 0 && (intent is Insert || collapsed(target))
    ||| direct(doc, p, text, url) && p[0].offset + text@.len() > usize::MAX
}

// One text write only. The caller supplies the URL classification, resolved
// dispatch span, and the accepted patch's anchors (None for a rejected patch).
// Link wrapping and a shortcut's second, standalone edit are separate steps.
// The Duration conversion and replica acceptance are outside this harness.
fn input(
    doc: &Document, before: BlockSpan, target: BlockSpan, text: String, url: bool, intent: Intent,
    now: Option<u128>, writer: [u8; 16], session: SessionId, dispatch: Selection,
    accepted: Option<Selection>, h: &mut History, s: &mut Selection, clock: &mut LamportClock,
) -> (r: Result<Plan, PositionError>)
    requires
        sound(*doc), valid_span(*doc, target),
        owned_history(*old(h), session), owned(*old(s), session),
        history_ids::ordered(*old(h), old(clock).time()),
        accepted.is_some() && old(clock).time() < u64::MAX ==> (forall|p: [TextBlockPosition; 2]|
            #[trigger] ordered(*doc, target, p) && !skip(*doc, target, p, text, url, intent) ==>
                owned(dispatch, session) && owned(accepted.unwrap(), session)
                && room(*old(h), dispatch, stamp(before, target, text, now))),
    ensures
        owned_history(*final(h), session), owned(*final(s), session),
        history_ids::ordered(*final(h), final(clock).time()),
        exists|p: [TextBlockPosition; 2]| #[trigger] ordered(*doc, target, p)
            && decision(*doc, before, target, p, text, url, intent, r)
            && (skip(*doc, target, p, text, url, intent) == (r.is_err() || r == Ok(Plan::NoOp))),
        if r.is_err() || r == Ok(Plan::NoOp) || accepted.is_none() || old(clock).time() == u64::MAX {
            *final(h) == *old(h) && *final(s) == *old(s) && *final(clock) == *old(clock)
        } else {
            let next = old(clock).time() + 1;
            &&& final(clock).time() == next && *final(s) == accepted.unwrap()
            &&& recorded(*old(h), *final(h), issued(writer, next), dispatch, accepted.unwrap(),
                stamp(before, target, text, now))
        },
{
    let r = plan(doc, before, target, text, url, intent);
    proof {
        let p = choose|p: [TextBlockPosition; 2]| #[trigger] ordered(*doc, target, p)
            && decision(*doc, before, target, p, text, url, intent, r);
        assert(collapsed(target) == (p[0].block == p[1].block && p[0].offset == p[1].offset));
        assert(skip(*doc, target, p, text, url, intent) == (r.is_err() || r == Ok(Plan::NoOp)));
    }
    let (id, at) = match &r {
        Ok(Plan::Direct { typing, .. }) => {
            let Some(id) = issue::next(writer, clock) else { return r; };
            (id, timing(*typing, now))
        },
        Ok(Plan::Stage(input)) => {
            let Some(ids) = issue::reserve(writer, clock, 1) else { return r; };
            (ids[0], timing(input.typing, now))
        },
        _ => return r,
    };
    let Some(after) = accepted else { return r; };
    assert(at == stamp(before, target, text, now));
    record(h, s, clock, id, dispatch, after, at);
    proof {
        recorded_owned(*old(h), *h, id, dispatch, after, at, session);
        history_ids::advance(*old(h), *h, old(clock).time(), id, dispatch, after, at);
    }
    r
}
}
