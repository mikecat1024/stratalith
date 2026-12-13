use crate::{
    BlockSpan, Document, LamportClock, OperationId, command_input::Intent, dispatch::ChangeSet,
    first_preview, issue, leaf_effect::{added, target}, leaf_positions::{self, mapped},
    leaf_preview::{caret, fresh, insertion}, replay::issued, shortcut_trigger::triggers,
    structural_width::fits, text_step::{self, EditStep, Prepared}, validation::valid_span,
};
use vstd::prelude::*;

verus! {
pub(crate) struct Draft {
    pub(crate) link: bool,
    pub(crate) shortcut: bool,
    pub(crate) step: EditStep,
    pub(crate) changes: ChangeSet,
    pub(crate) reserved: Option<Vec<OperationId>>,
    pub(crate) transported: BlockSpan,
}

// Stage one insertion before any optional shortcut. A shortcut that
// appends a conversion must reserve IDs for the expanded batch instead.
pub(crate) fn stage(
    doc: &Document, before: BlockSpan, span: BlockSpan, observer: BlockSpan,
    body: String, url: bool, intent: Intent, now: Option<u128>,
    writer: [u8; 16], clock: &LamportClock,
) -> (d: Draft)
    requires
        target(*doc, span.focus.block), span.anchor.block == span.focus.block,
        valid_span(*doc, span), body@.len() > 0,
        fits(*doc, body@.len()), valid_span(*doc, observer),
    ensures
        !d.link, d.shortcut == triggers(body@),
        d.step.typing_at == (if before == span { now } else { None }),
        d.step.splice.is_none(), d.step.suffix == Some((span.focus, d.step.after.focus)),
        added(*doc, span.focus.block, body, d.step.document),
        d.changes.records() == insertion(span.focus.block, body@),
        valid_span(d.step.document, d.step.after), d.step.after == caret(span.focus.block, body@),
        valid_span(d.step.document, d.transported),
        d.transported == mapped(observer, span.focus.block, body@),
        d.reserved.is_none() == (clock.time() == u64::MAX),
        d.reserved matches Some(ids) ==> ids@ == seq![issued(writer, clock.time() + 1)],
{
    proof {
        crate::validation::span_bounds(*doc, span);
        leaf_positions::boundary(*doc, span.focus);
        leaf_positions::boundary(*doc, span.anchor);
    }
    let input = first_preview::route(doc, before, span, body, url, intent);
    let (link, shortcut) = (input.link, input.shortcut);
    assert(fresh(*doc, input));
    let prepared = text_step::prepare(doc, input, now).unwrap();
    let Prepared::Leaf(mut steps, changes) = prepared else { unreachable!() };
    let reserved = issue::for_steps(writer, clock, &steps);
    proof {
        if reserved.is_some() {
            let ids = reserved.unwrap()@;
            assert(ids[0] == issued(writer, clock.time() + 1));
            assert(ids =~= seq![issued(writer, clock.time() + 1)]);
        }
    }
    let step = steps.pop().unwrap();
    let transported = leaf_positions::transport(
        doc, span.focus.block, Ghost(body), &step.document, &changes, observer);
    Draft { link, shortcut, step, changes, reserved, transported }
}
}
