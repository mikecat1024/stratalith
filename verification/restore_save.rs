use crate::{Document, NodeId, field::word, forest::{forest, edge}, layout,
    restore_model::{Plan, describes, entry}, restore_walk::{self, stack}, wrap::sound};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn live(src: Document, pending: Seq<NodeId>) -> bool {
    forall|i: int| 0 <= i < pending.len() ==>
        src.arena.nodes@.contains_key(#[trigger] pending[i].0)
}

pub(crate) open spec fn tracks(
    src: Document, prefix: Seq<u8>, pending: Seq<NodeId>, written: Seq<u8>, i: int,
) -> bool {
    forall|plan: Plan, raw: Seq<u8>| #[trigger] describes(src, plan, raw) ==> {
        &&& 0 <= i <= plan.ids.len()
        &&& pending == stack(src, plan, i)
        &&& written + plan.body[i] == prefix + raw
    }
}

pub(crate) proof fn start(src: Document, prefix: Seq<u8>)
    requires sound(src),
    ensures live(src, src.blocks@.reverse()),
        tracks(src, prefix, src.blocks@.reverse(), prefix + word(src.blocks@.len() as u32), 0),
{
    let pending = src.blocks@.reverse();
    let written = prefix + word(src.blocks@.len() as u32);
    assert forall|i: int| 0 <= i < pending.len() implies
        src.arena.nodes@.contains_key(#[trigger] pending[i].0) by {
        assert(src.blocks@[pending.len()-1-i] == pending[i]);
        assert(src.blocks@.contains(pending[i]));
    }
    assert forall|plan: Plan, raw: Seq<u8>| #[trigger] describes(src, plan, raw) implies {
        &&& 0 <= 0 <= plan.ids.len()
        &&& pending == stack(src, plan, 0)
        &&& written + plan.body[0] == prefix + raw
    } by {
        restore_walk::start(src, plan, raw);
        assert(written + plan.body[0] =~= prefix + raw);
    }
}

pub(crate) proof fn descend(src: Document, prev: Seq<NodeId>)
    requires sound(src), prev.len() > 0, live(src, prev),
    ensures live(src, prev.drop_last() + src.arena.nodes@[prev.last().0].children@.reverse()),
{
    let m = src.arena.nodes@;
    let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    assert(m.contains_key(prev[prev.len() - 1].0));
    let node = m[prev.last().0];
    let pending = prev.drop_last() + node.children@.reverse();
    assert forall|j: int| 0 <= j < pending.len() implies
        m.contains_key(#[trigger] pending[j].0) by {
        if j < prev.len()-1 {
            assert(prev[j] == pending[j]);
        } else {
            assert(node.children@[pending.len()-1-j] == pending[j]);
            assert(node.children@.contains(pending[j]));
            assert(edge(m, prev.last().0, pending[j], d));
        }
    }
}

pub(crate) proof fn advance(
    src: Document, prefix: Seq<u8>, prev: Seq<NodeId>, before: Seq<u8>, i: int,
)
    requires sound(src), prev.len() > 0, live(src, prev), tracks(src, prefix, prev, before, i),
    ensures ({
        let node = src.arena.nodes@[prev.last().0];
        let pending = prev.drop_last() + node.children@.reverse();
        let written = before + layout::bytes(node.kind) + word(node.children@.len() as u32);
        &&& live(src, pending)
        &&& tracks(src, prefix, pending, written, i+1)
    }),
{
    hide(layout::bytes);
    descend(src, prev);
    let node = src.arena.nodes@[prev.last().0];
    let pending = prev.drop_last() + node.children@.reverse();
    let written = before + layout::bytes(node.kind) + word(node.children@.len() as u32);
    assert forall|plan: Plan, raw: Seq<u8>| #[trigger] describes(src, plan, raw) implies {
        &&& 0 <= i+1 <= plan.ids.len()
        &&& pending == stack(src, plan, i+1)
        &&& written + plan.body[i+1] == prefix + raw
    } by {
        if i == plan.ids.len() {
            restore_walk::start(src, plan, raw);
            assert(false);
        }
        restore_walk::next(src, plan, raw, i);
        assert(entry(src, plan, i));
        assert(written + plan.body[i+1] =~= before + plan.body[i]);
    }
}

pub(crate) proof fn finish(
    src: Document, prefix: Seq<u8>, pending: Seq<NodeId>, written: Seq<u8>, i: int,
)
    requires pending.len() == 0, tracks(src, prefix, pending, written, i),
    ensures forall|plan: Plan, raw: Seq<u8>| #[trigger] describes(src, plan, raw)
        ==> written == prefix + raw,
{
    assert forall|plan: Plan, raw: Seq<u8>| #[trigger] describes(src, plan, raw)
        implies written == prefix + raw by {
        if i < plan.ids.len() {
            restore_walk::next(src, plan, raw, i);
            assert(false);
        }
        assert(written + plan.body[i] =~= written);
    }
}
}
