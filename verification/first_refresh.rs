use crate::{
    FIRST_TEXT, NodeId, OperationId, ROOT_PARAGRAPH, construction::paragraph,
    diff_witness::published, first_applied, first_projection::first, first_steps::{self, Output},
    projection_trace::{consistent, state}, rebuild::History, rebuild_initial, visible_install::aligned,
};
use vstd::prelude::*;

verus! {
// Observe the tree, permanent bindings, live map and scalar change log.
// The initial paragraph was already published before this refresh.
pub(crate) open spec fn reflects(out: Output, text: Seq<char>, show: bool) -> bool {
    let (view, ids, reply) = out;
    &&& consistent(state(view)) && view.can_stage() && aligned(state(view), ids)
    &&& ids.key(NodeId(0)) == Some(ROOT_PARAGRAPH) && ids.back(ROOT_PARAGRAPH) == Some(NodeId(0))
    &&& if show {
        let k = view.document.arena.nodes@[1].kind;
        &&& reply matches Ok(Some(cs)) && paragraph(view.document, text, cs.0@)
        &&& first_applied::installed(view, k)
        &&& ids.key(NodeId(1)) == Some(FIRST_TEXT) && ids.back(FIRST_TEXT) == Some(NodeId(1))
    } else {
        reply == Ok(None) && published(view, ROOT_PARAGRAPH) && ids.back(FIRST_TEXT).is_none()
    }
}

// Rebuild any one revision of the initial patch on a fresh replica.
// This does not assume the state left by refreshing an earlier prefix.
pub(crate) fn refresh(
    h: &History, id: OperationId, Ghost(text): Ghost<Seq<char>>, Ghost(show): Ghost<bool>,
) -> (out: Output)
    requires first(h, id, text, show), 0 < text.len() <= usize::MAX,
    ensures reflects(out, text, show),
{
    let (mut view, mut ids, _, _) = rebuild_initial::initial();
    let result = first_steps::refresh(h, id, &mut view, &mut ids,
        Ghost(text), Ghost(false), Ghost(false), Ghost(show));
    (view, ids, result)
}
}
