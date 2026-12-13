use crate::{
    Affinity, BlockSpan, Document, TextBlockPosition,
    command_endpoints::ordered,
    command_input::{decision, plan, Intent, Plan},
    input_patch::{start, end as last},
    mixed::{code_node, same_shape},
    plain::content,
    replacement_frame::frame,
    transactions::{ready, replacement_selection},
    validation::span_bounds, wrap::EditHandler,
};
use vstd::prelude::*;

verus! {
type State = (Document, BlockSpan);

pub(crate) open spec fn noop(t: BlockSpan, text: String, intent: Intent) -> bool {
    text@.len() == 0 && (intent is Insert || t.anchor.offset == t.focus.offset)
}

pub(crate) open spec fn partial(doc: Document, t: BlockSpan) -> bool {
    last(t).offset - start(t).offset < content(doc, t.anchor.block).len()
}

pub(crate) open spec fn local(doc: Document, t: BlockSpan) -> bool {
    ready((doc, t)) && code_node(doc, t.anchor.block) && t.anchor.block == t.focus.block
}

// The existing editor selection may differ from both the host selection
// at dispatch and the range to replace. A no-op keeps the existing one.
pub(crate) open spec fn result(
    initial: State, t: BlockSpan, text: String, intent: Intent, out: State,
) -> bool {
    let block = t.anchor.block;
    let body = content(initial.0, block);
    &&& ready(out) && code_node(out.0, block)
    &&& same_shape(initial.0, out.0) && frame(initial.0, out.0, block)
    &&& out.0.arena.next_id == initial.0.arena.next_id
    &&& if noop(t, text, intent) { out == initial } else {
        &&& out.1.anchor == out.1.focus
        &&& out.1.focus.block == block && out.1.focus.offset == start(t).offset + text@.len()
        &&& out.1.focus.affinity == if text@.len() > 0 { Affinity::Upstream } else { start(t).affinity }
        &&& content(out.0, block) ==
            body.take(start(t).offset as int) + text@ + body.skip(last(t).offset as int)
    }
}

pub(crate) open spec fn routed(
    initial: State, before: BlockSpan, t: BlockSpan, text: String, intent: Intent,
    staged: State, route: Plan,
) -> bool {
    let block = t.anchor.block;
    let group = before == t && t.anchor.offset == t.focus.offset && text@.len() > 0;
    match route {
        Plan::NoOp => noop(t, text, intent),
        Plan::Direct { node, splice, after, typing } => {
            &&& !noop(t, text, intent) && partial(initial.0, t)
            &&& node == block && after == staged.1.focus && typing == group
            &&& splice.range.start == start(t).offset && splice.range.end == last(t).offset
            &&& splice.insert == text
            &&& content(staged.0, block) == content(initial.0, block).take(splice.range.start as int)
                + splice.insert@ + content(initial.0, block).skip(splice.range.end as int)
        },
        Plan::Stage(s) => {
            &&& !noop(t, text, intent) && !partial(initial.0, t)
            &&& s.start == start(t) && s.end == last(t) && s.text == text
            &&& !s.link && !s.shortcut && s.typing == group
        },
    }
}

// Compare the production chooser with the transaction and caret mapping
// before publishing a replica update. Code is literal for either URL flag.
pub(crate) fn preview<H: EditHandler>(
    initial: State, before: BlockSpan, t: BlockSpan, text: String, url: bool, intent: Intent,
) -> (out: (State, Plan))
    requires ready(initial), ready((initial.0, before)), local(initial.0, t),
        intent is Insert ==> before == t,
    ensures result(initial, t, text, intent, out.0),
        routed(initial, before, t, text, intent, out.0, out.1),
        exists|p: [TextBlockPosition; 2]| #[trigger] ordered(initial.0, t, p)
            && decision(initial.0, before, t, p, text, url, intent, Ok(out.1)),
{
    proof { span_bounds(initial.0, t); }
    let copy = text.clone();
    let r = plan(&initial.0, before, t, text, url, intent);
    proof {
        let p = choose|p: [TextBlockPosition; 2]| #[trigger] ordered(initial.0, t, p)
            && decision(initial.0, before, t, p, text, url, intent, r);
        assert(p[0] == start(t) && p[1] == last(t));
        assert(crate::command_input::single(initial.0, t.anchor.block));
    }
    if let Ok(Plan::NoOp) = r {
        return (initial, Plan::NoOp);
    }
    let staged = replacement_selection::<H>(&initial.0, t.anchor, t.focus, copy);
    assert(start(t).offset + text@.len() <= usize::MAX);
    (staged, r.unwrap())
}
}

use crate::{DocumentEdit, DocumentOperation, NodeEdit, NodeId, NodeMap, OperationId, TextEdit, TextReplica,
    element, input_patch, splice_patch, text_replica, transactions::same_value};
use std::collections::BTreeMap;

verus! {
pub(crate) proof fn compose(a: Document, b: Document, c: Document, block: NodeId)
    requires frame(a, b, block), frame(b, c, block),
    ensures frame(a, c, block),
{
    crate::mixed::compose_kinds(a, b, c);
    assert forall|k: u64| #[trigger] a.arena.nodes@.contains_key(k) && k != block.0
        implies same_value(a, c, k) by {
        assert(crate::mixed::kept(a, b, k));
        assert(same_value(b, c, k));
    }
}

// Interpret the wire edit directly against the visible scalar IDs and
// contents of the same revision that supplied the Document Tree.
pub(crate) open spec fn agrees(
    replica: &TextReplica, t: BlockSpan, text: String, staged: State, op: DocumentOperation,
) -> bool {
    let a = start(t).offset as int;
    let b = last(t).offset as int;
    let body = replica.rendered();
    let ids = replica.visible_ids();
    &&& a <= b <= ids.len() == body.len()
    &&& op.edit matches DocumentEdit::Patch(edits) && edits@.len() == 1 && {
        &&& edits@[0] matches NodeEdit::Text {
            edit: TextEdit::Replace { insert_after, deletes, text: insert }, ..
        } && {
            &&& insert@ == text@
            &&& insert_after == if a == 0 { None } else { Some(ids[a - 1]) }
            &&& element::valid(deletes@)
            &&& element::expand(deletes@) == ids.subrange(a, b)
            &&& content(staged.0, t.anchor.block) == body.take(a) + insert@ + body.skip(b)
        }
    }
}

pub(crate) open spec fn aligned(
    doc: Document, block: NodeId, ids: &NodeMap, texts: &BTreeMap<OperationId, TextReplica>,
) -> bool {
    let shared = ids.key(block);
    &&& ids.valid()
    &&& splice_patch::ready(texts, shared)
    &&& shared.is_some() && texts@.contains_key(shared.unwrap()) ==>
        texts@[shared.unwrap()].rendered() == content(doc, block)
}

pub(crate) fn prepare<H: EditHandler>(
    initial: State, before: BlockSpan, t: BlockSpan, text: String, url: bool, intent: Intent,
    texts: &BTreeMap<OperationId, TextReplica>, ids: &NodeMap,
    id: OperationId, dependencies: Vec<OperationId>,
) -> (out: (State, input_patch::Output))
    requires ready(initial), ready((initial.0, before)), local(initial.0, t),
        intent is Insert ==> before == t,
        !noop(t, text, intent), partial(initial.0, t),
        aligned(initial.0, t.anchor.block, ids, texts),
    ensures result(initial, t, text, intent, out.0),
        out.1.0 == t.anchor.block && out.1.1 == out.0.1.focus,
        ({
            let shared = ids.key(t.anchor.block);
            &&& input_patch::patch_result(initial.0, before, t, text, texts, shared, id, dependencies@, out.1)
            &&& out.1.3.is_some() == (shared matches Some(k) && texts@.contains_key(k))
            &&& out.1.3.is_some() ==> ids.back(shared.unwrap()) == Some(t.anchor.block)
                && agrees(&texts@[shared.unwrap()], t, text, out.0, out.1.3.unwrap())
        }),
{
    let ghost shared = ids.key(t.anchor.block);
    let (staged, route) = preview::<H>(initial, before, t, text, url, intent);
    proof {
        let p = choose|p: [TextBlockPosition; 2]| #[trigger] ordered(initial.0, t, p)
            && decision(initial.0, before, t, p, text, url, intent, Ok(route));
        assert(route is Direct);
        input_patch::from_decision(initial.0, before, t, p, text, url, intent, route);
        let d = choose|d: Map<u64, nat>| #[trigger] crate::forest::forest(initial.0.arena.nodes@, d);
        let at = last(t);
        crate::typing::direct_width(initial.0, crate::Edit::InsertHardBreak(at), at, t.anchor.block, d);
        assert(at.offset <= content(initial.0, t.anchor.block).len());
    }
    let r = input_patch::apply(route, texts, ids, id, dependencies,
        Ghost(initial.0), Ghost(before), Ghost(t), Ghost(text));
    proof {
        if r.3.is_some() {
            let op = r.3.unwrap();
            let replica = &texts@[shared.unwrap()];
            text_replica::rendering(replica);
            if let DocumentEdit::Patch(edits) = op.edit {
                if let NodeEdit::Text { edit: TextEdit::Replace { deletes, .. }, .. } = edits@[0] {
                    text_replica::span_contents(deletes@, replica.visible_ids().subrange(
                        start(t).offset as int, last(t).offset as int));
                }
            }
            assert(agrees(replica, t, text, staged, op));
        }
    }
    (staged, r)
}
}
