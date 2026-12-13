use crate::{
    Document, Edit, ListTarget, NodeId, forest::{edge, forest},
    mixed::{self, code_node, code_result, parent_batch, parents},
    order::{batch, order}, plain, wrap::{inline_block, sound},
    wrapping::{budget, eligible},
};
use vstd::prelude::*;

verus! {
spec fn inline(a: Document, id: NodeId) -> bool {
    a.arena.nodes@.contains_key(id.0) && inline_block(a.arena.nodes@[id.0].kind)
}

// A paragraph or heading may itself move, but it cannot acquire another
// paragraph or heading as parent. Each new parent is a quote or list item.
proof fn outside(a: Document, b: Document, es: Seq<Edit>, id: NodeId, block: NodeId, n: int)
    requires
        sound(a), code_result(a, b, es), inline(a, id), inline(a, block), 0 <= n <= es.len(),
    ensures ({
        let p = parent_batch(parents(a), a.arena.next_id as int, es, n);
        p.contains_key(block.0) && p[block.0] != Some(id)
    }),
    decreases n,
{
    if n == 0 {
        let m = a.arena.nodes@;
        let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
        assert(crate::placement_invariant::allowed(m, d, m[block.0].parent, m[block.0].kind));
    } else {
        outside(a, b, es, id, block, n-1);
        let base = a.arena.next_id + budget(es, n-1);
        assert(mixed::created(b, es[n-1], base));
        assert(mixed::kept(a, b, id.0));
        assert(mixed::kept(a, b, block.0));
        match es[n-1] {
            Edit::WrapInQuote(_) => {},
            Edit::WrapInList { list: ListTarget::Existing(_), .. } => {},
            Edit::WrapInList { list: ListTarget::New(_), .. } => {},
            _ => {},
        }
    }
}

// Wrapping affects the old block's siblings and the new container. An
// existing list target may be supplied by a previous edit in the batch.
proof fn children(a: Document, b: Document, es: Seq<Edit>, id: NodeId, n: int)
    requires sound(a), code_result(a, b, es), inline(a, id), 0 <= n <= es.len(),
    ensures batch(order(a), parents(a), a.arena.next_id as int, es, n)[Some(id)]
        == order(a)[Some(id)],
    decreases n,
{
    if n > 0 {
        children(a, b, es, id, n-1);
        let e = es[n-1];
        let base = a.arena.next_id as int;
        assert(mixed::created(b, e, base + budget(es, n-1)));
        assert(mixed::kept(a, b, id.0));
        match e {
            Edit::WrapInQuote(block) => {
                assert(eligible(a, e));
                outside(a, b, es, id, block, n-1);
            },
            Edit::WrapInList { block, list } => {
                if let ListTarget::Existing(target) = list {
                    if !eligible(a, e) {
                        assert(mixed::earlier_list(es, base, n-1, target));
                        let j = choose|j: int| j < n-1
                            && #[trigger] crate::transactions::creates_list(es, base, j, target);
                        assert(target.0 >= base);
                        assert(id.0 < base);
                    }
                    assert(target != id);
                }
                assert(inline(a, block));
                outside(a, b, es, id, block, n-1);
            },
            _ => {},
        }
    }
}

pub(crate) proof fn after_code(a: Document, b: Document, es: Seq<Edit>, id: NodeId)
    requires
        sound(a), sound(b), mixed::code_batch(a, es), code_result(a, b, es), plain::plain(a, id),
    ensures
        plain::plain(b, id), plain::leaf(b, id) == plain::leaf(a, id),
        plain::metadata(a, b, id), code_node(b, id) == code_node(a, id),
        !code_node(a, id) ==> plain::content(b, id) == plain::content(a, id),
{
    assert(mixed::kept(a, b, id.0));
    if !code_node(a, id) {
        children(a, b, es, id, es.len() as int);
        assert(order(a)[Some(id)] == order(b)[Some(id)]);
        let leaf = plain::leaf(a, id);
        assert(mixed::kept(a, b, leaf.0));
        let m = b.arena.nodes@;
        let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
        assert(m[id.0].children@[0] == leaf);
        assert(m[id.0].children@.contains(leaf));
        assert(edge(m, id.0, leaf, d));
    }
}
}
