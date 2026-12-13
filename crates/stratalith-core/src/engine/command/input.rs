use crate::{BlockSpan, Document, NodeId, NodeKind, PositionError, TextBlockPosition, kind};
#[cfg(not(verus_keep_ghost))]
use super::{endpoints::selected_endpoints, replacement, shortcuts::may_trigger};
#[cfg(not(verus_keep_ghost))]
use stratalith_replica::text::TextSplice;
#[cfg(verus_keep_ghost)]
use crate::{
    command_endpoints::{ordered, selected_endpoints}, command_replacement as replacement,
    forest::{edge, forest}, mixed::code_node, plain::{content, inline_code, leaf, plain},
    shortcut_trigger::{may_trigger, triggers}, splice::TextSplice, validation::valid_span,
    wrap::sound, wrapping::in_bounds,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Empty typing preserves the selection. An empty replacement deletes its range.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) enum Intent {
    Insert,
    Replace,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == if typing { now } else { None },
))]
pub(super) fn timing<T>(typing: bool, now: Option<T>) -> Option<T> {
    if typing { now } else { None }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) struct StagedInput {
    pub(super) start: TextBlockPosition,
    pub(super) end: TextBlockPosition,
    pub(super) text: String,
    pub(super) link: bool,
    pub(super) shortcut: bool,
    pub(super) typing: bool,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) enum Plan {
    NoOp,
    Direct {
        node: NodeId,
        splice: TextSplice,
        after: TextBlockPosition,
        typing: bool,
    },
    Stage(StagedInput),
}

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn single(doc: Document, id: NodeId) -> bool {
    plain(doc, id) && !inline_code(doc, id)
}

// A lone text child belongs to the selected block. A code block stores
// its text directly and has no children under the placement rules.
proof fn children(doc: Document, at: TextBlockPosition)
    requires sound(doc), in_bounds(doc, at),
    ensures ({
        let id = at.block;
        let m = doc.arena.nodes@;
        let cs = m[id.0].children@;
        &&& code_node(doc, id) ==> cs.len() == 0
        &&& cs.len() == 1 ==> m.contains_key(cs[0].0) && m[cs[0].0].parent == Some(id)
    }),
{
    let m = doc.arena.nodes@;
    let k = at.block.0;
    let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    if m[k].children@.len() > 0 {
        let c = m[k].children@[0];
        assert(m[k].children@.contains(c));
        assert(edge(m, k, c, d));
        assert(crate::placement_invariant::allowed(m, d, Some(at.block), m[c.0].kind));
    }
}

proof fn fit(doc: Document, start: TextBlockPosition, end: TextBlockPosition, text: String)
    requires sound(doc), single(doc, start.block), start.block == end.block,
        start.offset <= end.offset, in_bounds(doc, end),
    ensures end.offset <= content(doc, start.block).len(),
{
    let d = choose|d: Map<u64, nat>| #[trigger] forest(doc.arena.nodes@, d);
    let edit = crate::Edit::InsertText { at: start, text };
    crate::typing::direct_width(doc, edit, start, leaf(doc, start.block), d);
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires sound(*doc), in_bounds(*doc, at),
    ensures r.is_some() == single(*doc, at.block),
        r matches Some((id, body, code)) ==> id == leaf(*doc, at.block)
            && body@ == content(*doc, at.block) && code == code_node(*doc, at.block),
))]
fn direct_leaf(doc: &Document, at: TextBlockPosition) -> Option<(NodeId, &str, bool)> {
    #[cfg(verus_keep_ghost)]
    proof! { children(*doc, at); }
    let block = doc.node(at.block)?;
    if let NodeKind::CodeBlock(kind::CodeBlock { code, .. }) = block.kind() {
        return Some((block.id(), code.as_str(), true));
    }
    let [id] = block.children() else { return None };
    match doc.node(*id)?.kind() {
        NodeKind::Text(kind::Text(body)) => Some((*id, body.as_str(), false)),
        _ => None,
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn direct(
    doc: Document, p: [TextBlockPosition; 2], text: String, url: bool,
) -> bool {
    let a = p[0];
    let b = p[1];
    &&& a.block == b.block && single(doc, a.block)
    &&& a.offset < b.offset || text@.len() > 0
    &&& b.offset - a.offset < content(doc, a.block).len()
    &&& code_node(doc, a.block) || (!url && !triggers(text@))
}

pub(crate) open spec fn decision(
    doc: Document, before: BlockSpan, target: BlockSpan, p: [TextBlockPosition; 2],
    text: String, url: bool, intent: Intent, r: Result<Plan, PositionError>,
) -> bool {
    let a = p[0];
    let b = p[1];
    let local = a.block == b.block;
    let code = local && code_node(doc, a.block);
    let collapsed = local && a.offset == b.offset;
    let typing = collapsed && text@.len() > 0 && before == target;
    if text@.len() == 0 && (intent is Insert || collapsed) {
        r == Ok(Plan::NoOp)
    } else if direct(doc, p, text, url) {
        if a.offset + text@.len() > usize::MAX {
            r == Err(PositionError::UnrepresentableDocument)
        } else {
            r matches Ok(Plan::Direct { node, splice, after, typing: recorded }) && {
                &&& node == leaf(doc, a.block)
                &&& splice.range.start == a.offset && splice.range.end == b.offset
                &&& splice.insert == text
                &&& after.block == a.block && after.offset == a.offset + text@.len()
                &&& after.affinity == if text@.len() > 0 { crate::Affinity::Upstream } else { a.affinity }
                &&& recorded == typing
            }
        }
    } else {
        r == Ok(Plan::Stage(StagedInput {
            start: a, end: b, text, typing,
            link: !code && url && !collapsed, shortcut: !code && triggers(text@),
        }))
    }
}
}

// Code is literal even when the input looks like a link or shortcut.
// A direct splice keeps the original leaf only if some old text survives.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires sound(*document), valid_span(*document, target),
    ensures exists|p: [TextBlockPosition; 2]| #[trigger] ordered(*document, target, p)
        && decision(*document, before, target, p, text, url, intent, r),
))]
pub(super) fn plan(
    document: &Document,
    before: BlockSpan,
    target: BlockSpan,
    text: String,
    url: bool,
    intent: Intent,
) -> Result<Plan, PositionError> {
    let positions = selected_endpoints(document, target)?;
    let [start, end] = positions;
    let local = start.block == end.block;
    let collapsed = local && start.offset == end.offset;
    if text.is_empty() && (matches!(intent, Intent::Insert) || collapsed) {
        return Ok(Plan::NoOp);
    }
    let typing = collapsed && before == target;
    let leaf = if local { direct_leaf(document, start) } else { None };
    let code = matches!(leaf, Some((_, _, true)));
    let web_url = !code && url;
    let shortcut = !code && may_trigger(&text);
    if let Some((node, body, _)) = leaf {
        #[cfg(verus_keep_ghost)]
        proof! { fit(*document, start, end, text); }
        if !web_url && !shortcut && replacement::partial(body, start.offset, end.offset) {
            let (splice, after) = replacement::direct_splice(start, end, text)?;
            return Ok(Plan::Direct { node, splice, after, typing });
        }
    }
    // Keep URL insertion on the staged path, but a caret has no label to wrap.
    let link = web_url && !collapsed;
    Ok(Plan::Stage(StagedInput { start, end, text, link, shortcut, typing }))
}
