use crate::{
    BlockSpan, Document, DocumentEdit, NodeEdit, NodeId, NodeMap, OperationId, PositionError,
    ProjectedDocument, TextReplica, binding_trace::{Pair, build, consistent},
    command_input::Intent, input_patch::{Output, patch_result},
    input_route::{self, agrees, local, noop, partial, result}, plain::content, splice_patch,
    transactions::ready, wrap::{EditHandler, sound},
};
use std::collections::BTreeMap;
use vstd::prelude::*;

verus! {
type Projection = ProjectedDocument<OperationId>;
type State = (Document, BlockSpan);

pub(crate) open spec fn listed(doc: Document, xs: Seq<Pair>) -> bool {
    forall|id: NodeId| #[trigger] doc.arena.nodes@.contains_key(id.0) ==>
        exists|k: OperationId| #[trigger] xs.contains((id, k))
}

// Repeated pairs are allowed. The map retains extra pairs, but the initial
// projection only assigns keys to nodes in the current Document Tree.
pub(crate) fn project(doc: Document, requests: Vec<Pair>)
    -> (r: Result<(NodeMap, Projection), PositionError>)
    requires sound(doc), consistent(requests@),
    ensures
        r.is_ok() == listed(doc, requests@),
        r.is_err() ==> r == Err(PositionError::UnrepresentableDocument),
        r matches Ok((ids, view)) ==> {
            &&& ids.valid() && ids.projected(doc, view)
            &&& forall|p: Pair| {
                let present = #[trigger] requests@.contains(p);
                &&& present == (ids.key(p.0) == Some(p.1))
                &&& present == (ids.back(p.1) == Some(p.0))
                &&& (present && doc.arena.nodes@.contains_key(p.0.0)) == (view.lookup(p.1) == Some(p.0))
            }
        },
{
    let (ids, _) = build(requests);
    proof {
        let xs = requests@;
        assert forall|p: Pair| {
            let present = #[trigger] xs.contains(p);
            &&& present == (ids.key(p.0) == Some(p.1))
            &&& present == (ids.back(p.1) == Some(p.0))
        } by {
            if xs.contains(p) { assert(xs[xs.index_of(p)] == p); }
            ids.inverse(p.0, p.1);
        }
        if listed(doc, xs) {
            assert forall|id: NodeId| #[trigger] doc.arena.nodes@.contains_key(id.0)
                implies ids.key(id).is_some() by {
                let k = choose|k: OperationId| #[trigger] xs.contains((id, k));
                assert(ids.key(id) == Some(k));
            }
        } else if ids.covers(doc) {
            assert forall|id: NodeId| #[trigger] doc.arena.nodes@.contains_key(id.0)
                implies (exists|k: OperationId| #[trigger] xs.contains((id, k))) by {
                assert(xs.contains((id, ids.key(id).unwrap())));
            }
        }
        assert(ids.covers(doc) == listed(doc, xs));
    }
    let view = ids.project(doc)?;
    Ok((ids, view))
}

// The caller supplies a ready replica rendering the same revision. The key
// is a witness from the requests. Both runtime lookups use the built maps.
// This checks the proposed wire edit before replica admission.
fn prepare<H: EditHandler>(
    initial: State, before: BlockSpan, t: BlockSpan, text: String, url: bool, intent: Intent,
    requests: Vec<Pair>, Ghost(key): Ghost<OperationId>, texts: &BTreeMap<OperationId, TextReplica>,
    id: OperationId, dependencies: Vec<OperationId>,
) -> (out: (State, Output))
    requires
        ready(initial), ready((initial.0, before)), local(initial.0, t),
        intent is Insert ==> before == t, !noop(t, text, intent), partial(initial.0, t),
        consistent(requests@), listed(initial.0, requests@), requests@.contains((t.anchor.block, key)),
        splice_patch::ready(texts, Some(key)), texts@.contains_key(key),
        texts@[key].rendered() == content(initial.0, t.anchor.block),
    ensures
        result(initial, t, text, intent, out.0),
        out.1.0 == t.anchor.block && out.1.1 == out.0.1.focus,
        patch_result(initial.0, before, t, text, texts, Some(key), id, dependencies@, out.1),
        out.1.3.is_some(), agrees(&texts@[key], t, text, out.0, out.1.3.unwrap()),
        out.1.3.unwrap().edit matches DocumentEdit::Patch(edits) && {
            &&& edits@.len() == 1
            &&& edits@[0] matches NodeEdit::Text { node, .. } && node == key
        },
{
    let (ids, view) = project(initial.0, requests).unwrap();
    assert(ids.key(t.anchor.block) == Some(key));
    let shared = ids.required(t.anchor.block).unwrap();
    let block = view.assigned(&shared);
    assert(block == Some(t.anchor.block));
    input_route::prepare::<H>((view.document, initial.1), before, t, text, url, intent,
        texts, &ids, id, dependencies)
}
}
