use crate::{
    Document, Edit, NodeId, mixed, plain, remap::Change,
    transactions::{same_value, skips_block, unchanged_splices},
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn frame(a: Document, b: Document, block: NodeId) -> bool {
    &&& mixed::preserves_kinds(a, b)
    &&& forall|k: u64| #[trigger] a.arena.nodes@.contains_key(k) && k != block.0
        ==> same_value(a, b, k)
}

pub(crate) proof fn preserved(
    a: Document, b: Document, block: NodeId, es: Seq<Edit>, cs: Seq<Change>,
)
    requires
        mixed::code_batch(a, es), mixed::code_result(a, b, es), mixed::exact_result(a, b, es, cs),
        forall|i: int| 0 <= i < es.len() ==> match #[trigger] es[i] {
            Edit::Delete(span) => span.anchor.block == block,
            Edit::InsertText { at, .. } => at.block == block,
            _ => false,
        },
    ensures frame(a, b, block),
{
    let values = IMap::new(|id: NodeId| mixed::code_node(a, id), |id: NodeId| plain::content(a, id));
    assert(mixed::seed(a, es, values));
    assert forall|k: u64| #[trigger] a.arena.nodes@.contains_key(k) && k != block.0
        implies same_value(a, b, k) by {
        assert(mixed::kept(a, b, k));
        let id = NodeId(k);
        if mixed::code_node(a, id) {
            assert(skips_block(es, id));
            assert(mixed::tracked(a, id, values));
            unchanged_splices(values, es, es.len() as int, id);
            assert(mixed::tracked(b, id, mixed::code_history(values, es, es.len() as int).0));
        }
    }
}
}
