use crate::{
    BlockSpan, Document, NodeId, first_map::mapped, first_position::{inside, resolve},
    first_saved::{checkpoint, fits_text}, first_steps::valid, NodeMap,
    field::capacity_error, replica_write::Projection, resolve::point, restore_selection::preserved,
};
use vstd::prelude::*;

verus! {
pub(crate) type Saved = Result<(Document, BlockSpan), &'static str>;

pub(crate) open spec fn within(span: BlockSpan, text: Seq<char>, show: bool) -> bool {
    inside(span.anchor, text, show) && inside(span.focus, text, show)
}

pub(crate) open spec fn follows(prev: BlockSpan, next: BlockSpan, text: Seq<char>, prior: bool, show: bool) -> bool {
    &&& within(next, text, show)
    &&& next == mapped(prev, text, prior, show)
    &&& prev.anchor.affinity == next.anchor.affinity && prev.focus.affinity == next.focus.affinity
}

pub(crate) open spec fn stored(doc: Document, span: BlockSpan, save: bool, out: Option<Saved>) -> bool {
    &&& out.is_some() == save
    &&& match out {
        Some(Ok((restored, positions))) => preserved(doc, span, restored, positions),
        Some(Err(e)) => capacity_error(e),
        None => true,
    }
}

// The endpoint inputs are the actual result of ChangeSet::map_selection.
// Resolve both positions against the current tree before saving that same span.
pub(crate) fn observe(
    view: &Projection, ids: &NodeMap, Ghost(text): Ghost<Seq<char>>, Ghost(show): Ghost<bool>,
    span: BlockSpan, save: bool,
) -> (out: Option<Saved>)
    requires
        valid(*view, *ids, text, true, show), 0 < text.len() <= usize::MAX,
        within(span, text, show), save && show ==> fits_text(text),
    ensures stored(view.document, span, save, out),
{
    let (a, _) = resolve(view, ids, Ghost(text), Ghost(show), span.anchor).unwrap();
    let (b, _) = resolve(view, ids, Ghost(text), Ghost(show), span.focus).unwrap();
    proof {
        let id = if show { NodeId(1) } else { NodeId(0) };
        assert(point(a) == (id, span.anchor.offset as nat));
        assert(point(b) == (id, span.focus.offset as nat));
    }
    if save {
        Some(checkpoint(view, ids, Ghost(text), Ghost(show), span))
    } else {
        None
    }
}
}
