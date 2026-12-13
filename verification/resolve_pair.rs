use crate::{
    Affinity, Document, NodePosition, PositionError, TextBlockPosition, ancestor, forest::forest,
    offset, resolve::{self, point}, resolve_scan::correct, validation::{endpoint_result, measurable},
    wrap::sound, wrapping::in_bounds,
};
use vstd::prelude::*;

verus! {
// The inverse operation gives the start of the node. Its affinity describes
// that start, while the original affinity determines which node was chosen.
pub(crate) fn roundtrip(doc: &Document, p: TextBlockPosition)
    -> (r: Result<(NodePosition, TextBlockPosition), PositionError>)
    requires sound(*doc), measurable(*doc, p),
    ensures
        r.is_ok() == in_bounds(*doc, p),
        r matches Err(e) ==> endpoint_result(*doc, p) == Err(e),
        r.is_ok() ==> {
            let (q, start) = r.unwrap();
            &&& correct(*doc, p, point(q))
            &&& start.block == p.block && start.affinity == Affinity::Downstream
            &&& start.offset + point(q).1 == p.offset
        },
{
    proof { resolve::ready(*doc, p); }
    let result = p.to_node_position(doc);
    proof { resolve::result(*doc, p, result); }
    let q = result?;
    let id = q.node();
    let local = q.node_offset();
    let ghost m = doc.arena.nodes@;
    let ghost d = choose|d: Map<u64,nat>| #[trigger] forest(m,d);
    proof {
        assert(ancestor::nearest(m,d,id) == Some(p.block));
        assert(offset::measurable(m,d,id));
        resolve::locate_ready(*doc,id,d);
    }
    let original = doc.offset_in_text_block(id);
    proof {
        resolve::location(*doc,id,d,original);
        assert(original.is_ok());
    }
    let start = original.unwrap();
    assert(start.offset + local == p.offset);
    Ok((q, start))
}

pub(crate) fn valid(doc: &Document, p: TextBlockPosition) -> (q: NodePosition)
    requires sound(*doc), in_bounds(*doc, p),
    ensures correct(*doc, p, point(q)),
{
    roundtrip(doc, p).unwrap().0
}
}
