use crate::{BlockSpan, Document, NodeId, TextBlockPosition, preorder::{self, preorder}, wrap::sound};
use vstd::prelude::*;

verus! {
type Walk = Seq<NodeId>;

pub(crate) open spec fn before(doc: Document, a: NodeId, b: NodeId, first: bool) -> bool {
    forall|ids: Walk, stacks: Seq<Walk>| #[trigger] preorder(doc, ids, stacks)
        ==> first == (ids.index_of(a) < ids.index_of(b))
}

pub(crate) open spec fn in_order(ids: Walk, span: BlockSpan, out: [TextBlockPosition; 2]) -> bool {
    let a = span.anchor;
    let b = span.focus;
    let first = if a.block == b.block {
        a.offset <= b.offset
    } else {
        ids.index_of(a.block) < ids.index_of(b.block)
    };
    if first { out[0] == a && out[1] == b } else { out[0] == b && out[1] == a }
}

pub closed spec fn ordered(doc: Document, span: BlockSpan, out: [TextBlockPosition; 2]) -> bool {
    &&& exists|ids: Walk, stacks: Seq<Walk>| #[trigger] preorder(doc, ids, stacks)
    &&& forall|ids: Walk, stacks: Seq<Walk>| #[trigger] preorder(doc, ids, stacks)
        ==> in_order(ids, span, out)
}

pub(crate) proof fn order_for(
    doc: Document, span: BlockSpan, out: [TextBlockPosition; 2], ids: Walk, stacks: Seq<Walk>,
)
    requires ordered(doc, span, out), preorder(doc, ids, stacks),
    ensures in_order(ids, span, out),
{}

pub(crate) proof fn arrange(
    doc: Document, span: BlockSpan, first: bool, out: [TextBlockPosition; 2],
)
    requires
        sound(doc),
        if span.anchor.block == span.focus.block {
            first == (span.anchor.offset <= span.focus.offset)
        } else {
            before(doc, span.anchor.block, span.focus.block, first)
        },
        if first { out[0] == span.anchor && out[1] == span.focus }
        else { out[0] == span.focus && out[1] == span.anchor },
    ensures ordered(doc, span, out),
{
    preorder::complete(doc);
    assert forall|ids: Walk, stacks: Seq<Walk>| #[trigger] preorder(doc, ids, stacks)
        implies in_order(ids, span, out) by {}
}

pub(crate) proof fn found(
    doc: Document, ids: Walk, stacks: Seq<Walk>, i: int, a: NodeId, b: NodeId,
)
    requires
        preorder(doc, ids, stacks), a != b, ids.contains(a), ids.contains(b),
        0 <= i <= ids.index_of(a) < ids.len(), 0 <= i <= ids.index_of(b) < ids.len(),
        ids[i] == a || ids[i] == b,
    ensures before(doc, a, b, ids[i] == a),
{
    assert((ids[i] == a) == (i == ids.index_of(a)));
    assert((ids[i] == b) == (i == ids.index_of(b)));
    assert forall|v: Walk, s: Seq<Walk>| #[trigger] preorder(doc, v, s)
        implies (ids[i] == a) == (v.index_of(a) < v.index_of(b)) by {
        preorder::unique(doc, ids, stacks, v, s);
    }
}
}
