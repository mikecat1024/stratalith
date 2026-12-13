use crate::{
    BlockSpan, Document, NodeId, NodeMap, cursor::{pending_width, subtree_width},
    field::capacity_error, first_steps::valid, layout, replica_write::Projection,
    restore_model::storable, restore_selection::{preserved, roundtrip},
    structural_header::encodable, wrapping::in_bounds,
};
use vstd::{prelude::*, utf8::encode_utf8};

verus! {
// The all-ones length marks an absent string in the snapshot format.
pub(crate) open spec fn fits_text(text: Seq<char>) -> bool {
    encode_utf8(text).len() < u32::MAX
}

pub(crate) fn checkpoint(
    view: &Projection, ids: &NodeMap, Ghost(text): Ghost<Seq<char>>, Ghost(show): Ghost<bool>,
    span: BlockSpan,
) -> (result: Result<(Document, BlockSpan), &'static str>)
    requires
        valid(*view, *ids, text, true, show), 0 < text.len() <= usize::MAX,
        show ==> fits_text(text),
        in_bounds(view.document, span.anchor), in_bounds(view.document, span.focus),
    ensures
        storable(view.document), encodable(view.document, span),
        match result {
            Ok((doc, restored)) => preserved(view.document, span, doc, restored),
            Err(e) => capacity_error(e),
        },
{
    proof {
        let doc = view.document;
        let m = doc.arena.nodes@;
        let root = NodeId(0);
        reveal_with_fuel(pending_width, 3);
        if show {
            crate::typing::scalar_bound(text);
            assert(m.dom().len() == 2);
            assert(layout::fits(m[1].kind));
            assert(crate::traversal::advance(m, seq![root], true) =~= seq![NodeId(1)]);
            assert(subtree_width(m, root) == text.len());
        } else {
            assert(m.dom().len() == 1);
            assert(subtree_width(m, root) == 0);
        }
        assert forall|k: u64| #[trigger] m.contains_key(k) implies
            m[k].children@.len() <= u32::MAX && layout::fits(m[k].kind) by {
            if k != 0 { assert(show && k == 1); }
        }
        assert(storable(doc));
        assert(span.anchor.block == root && span.focus.block == root);
        assert(encodable(doc, span));
    }
    roundtrip(&view.document, span)
}
}
