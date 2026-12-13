use crate::{
    Affinity, BlockSpan, Document, DocumentOperation, NodeId, NodeMap, OperationId, PositionError, TextBlockPosition,
    TextReplica, TextSplice, command_endpoints::ordered,
    command_input::{self, Intent, Plan, decision, single},
    mixed::code_node, plain::{content, leaf}, shortcut_trigger::triggers,
    splice_patch, validation::valid_span, wrap::sound,
};
use std::collections::BTreeMap;
use vstd::prelude::*;

verus! {
pub(crate) type Output = (NodeId, TextBlockPosition, bool, Option<DocumentOperation>);

pub(crate) open spec fn start(target: BlockSpan) -> TextBlockPosition {
    if target.anchor.offset < target.focus.offset { target.anchor } else { target.focus }
}

pub(crate) open spec fn end(target: BlockSpan) -> TextBlockPosition {
    if target.anchor.offset > target.focus.offset { target.anchor } else { target.focus }
}

pub(crate) open spec fn expected(target: BlockSpan, text: String) -> TextSplice {
    TextSplice { range: start(target).offset..end(target).offset, insert: text }
}

pub(crate) open spec fn metadata(
    doc: Document, before: BlockSpan, target: BlockSpan, text: String,
    node: NodeId, after: TextBlockPosition, typing: bool,
) -> bool {
    let block = target.anchor.block;
    &&& block == target.focus.block && single(doc, block)
    &&& node == leaf(doc, block)
    &&& after.block == block && after.offset == start(target).offset + text@.len()
    &&& after.affinity == if text@.len() > 0 { Affinity::Upstream } else { start(target).affinity }
    &&& typing == (target.anchor.offset == target.focus.offset && text@.len() > 0 && before == target)
}

pub(crate) open spec fn direct_facts(
    doc: Document, before: BlockSpan, target: BlockSpan, text: String, plan: Plan,
) -> bool {
    plan matches Plan::Direct { node, splice, after, typing }
        && splice == expected(target, text)
        && metadata(doc, before, target, text, node, after, typing)
}

pub(crate) proof fn from_decision(
    doc: Document, before: BlockSpan, target: BlockSpan, p: [TextBlockPosition; 2],
    text: String, url: bool, intent: Intent, plan: Plan,
)
    requires ordered(doc, target, p), decision(doc, before, target, p, text, url, intent, Ok(plan)),
        plan is Direct,
    ensures direct_facts(doc, before, target, text, plan),
{
    assert(p[0].block == p[1].block);
    assert(p[0] == start(target) && p[1] == end(target));
}

pub(crate) open spec fn patch_result(
    doc: Document, before: BlockSpan, target: BlockSpan, text: String,
    texts: &BTreeMap<OperationId, TextReplica>, shared: Option<OperationId>,
    id: OperationId, dependencies: Seq<OperationId>, r: Output,
) -> bool {
    &&& metadata(doc, before, target, text, r.0, r.1, r.2)
    &&& r.3.is_some() == (shared matches Some(k) && texts@.contains_key(k)
        && end(target).offset <= texts@[k].rendered().len())
    &&& r.3.is_some() ==> splice_patch::prepared(
        &texts@[shared.unwrap()], shared.unwrap(), expected(target, text), id, dependencies, r.3.unwrap())
}

pub(crate) fn apply(
    plan: Plan, texts: &BTreeMap<OperationId, TextReplica>, ids: &NodeMap,
    id: OperationId, dependencies: Vec<OperationId>, Ghost(doc): Ghost<Document>,
    Ghost(before): Ghost<BlockSpan>, Ghost(target): Ghost<BlockSpan>, Ghost(text): Ghost<String>,
) -> (r: Output)
    requires ids.valid(), splice_patch::ready(texts, ids.key(leaf(doc, target.anchor.block))),
        direct_facts(doc, before, target, text, plan),
    ensures patch_result(doc, before, target, text, texts, ids.key(r.0), id, dependencies@, r),
        r.3.is_some() ==> ids.back(ids.key(r.0).unwrap()) == Some(r.0),
{
    let Plan::Direct { node, splice, after, typing } = plan else { unreachable!() };
    let op = splice_patch::prepare(texts, ids, node, splice, id, dependencies).ok();
    (node, after, typing, op)
}

// Only partial replacements keep a surviving leaf. An empty Insert leaves
// even a nonempty selection intact. An empty Replace can delete that range.
pub(crate) open spec fn eligible(
    doc: Document, target: BlockSpan, text: String, url: bool, intent: Intent,
) -> bool {
    let block = target.anchor.block;
    &&& block == target.focus.block && single(doc, block)
    &&& text@.len() > 0 || (intent is Replace && target.anchor.offset != target.focus.offset)
    &&& end(target).offset - start(target).offset < content(doc, block).len()
    &&& code_node(doc, block) || (!url && !triggers(text@))
}

// The chosen leaf determines the shared key used in the patch.
// Ok(None) leaves a staged edit or no-op to its existing command path.
pub(crate) fn route(
    doc: &Document, before: BlockSpan, target: BlockSpan, text: String, url: bool, intent: Intent,
    texts: &BTreeMap<OperationId, TextReplica>, ids: &NodeMap,
    id: OperationId, dependencies: Vec<OperationId>,
) -> (r: Result<Option<Output>, PositionError>)
    requires sound(*doc), valid_span(*doc, target), ids.valid(),
        eligible(*doc, target, text, url, intent) ==>
            splice_patch::ready(texts, ids.key(leaf(*doc, target.anchor.block))),
    ensures ({
        if !eligible(*doc, target, text, url, intent) {
            r == Ok(None)
        } else if start(target).offset + text@.len() > usize::MAX {
            r == Err(PositionError::UnrepresentableDocument)
        } else {
            r matches Ok(Some(out)) && patch_result(*doc, before, target, text, texts,
                ids.key(out.0), id, dependencies@, out)
                && (out.3.is_some() ==> ids.back(ids.key(out.0).unwrap()) == Some(out.0))
        }
    }),
{
    let planned = command_input::plan(doc, before, target, text, url, intent);
    proof {
        let p = choose|p: [TextBlockPosition; 2]| #[trigger] ordered(*doc, target, p)
            && decision(*doc, before, target, p, text, url, intent, planned);
        if target.anchor.block == target.focus.block {
            assert(p[0] == start(target) && p[1] == end(target));
        }
        if planned.is_ok() && planned.unwrap() is Direct {
            from_decision(*doc, before, target, p, text, url, intent, planned.unwrap());
        }
    }
    let plan = planned?;
    if matches!(plan, Plan::Direct { .. }) {
        Ok(Some(apply(plan, texts, ids, id, dependencies,
            Ghost(*doc), Ghost(before), Ghost(target), Ghost(text))))
    } else {
        Ok(None)
    }
}
}
