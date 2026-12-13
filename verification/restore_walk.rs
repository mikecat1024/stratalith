use crate::order::order;
use crate::restore_model::{Plan, describes, entry, original};
use crate::snapshot_shape::children;
use crate::{Document, NodeId};
use vstd::prelude::*;

verus! {
// Decoder slots start at the front. The document walk pops from the back.
pub(crate) open spec fn stack(src: Document, plan: Plan, i: int) -> Seq<NodeId> {
    let slots = plan.todo[i];
    Seq::new(slots.len(), |j: int| {
        let (parent, index) = slots[slots.len() - 1 - j];
        order(src)[original(plan.ids, parent)][index as int]
    })
}

pub(crate) proof fn start(src: Document, plan: Plan, raw: Seq<u8>)
    requires describes(src, plan, raw),
    ensures
        stack(src, plan, 0) == src.blocks@.reverse(),
        stack(src, plan, plan.ids.len() as int).len() == 0,
{
    let roots = src.blocks@;
    let initial = stack(src, plan, 0);
    assert(order(src)[None] == roots);
    assert forall|j: int| 0 <= j < roots.len() implies
        #[trigger] initial[j] == roots.reverse()[j] by {
        let k = roots.len() - 1 - j;
        assert(plan.todo[0][k] == (None, k as usize));
        assert(initial[j] == roots[k]);
    }
    assert(initial =~= roots.reverse());
}

pub(crate) proof fn next(src: Document, plan: Plan, raw: Seq<u8>, i: int)
    requires describes(src, plan, raw), 0 <= i < plan.ids.len(),
    ensures
        stack(src, plan, i).len() > 0,
        stack(src, plan, i).last() == plan.ids[i],
        stack(src, plan, i+1) == stack(src, plan, i).drop_last()
            + src.arena.nodes@[plan.ids[i].0].children@.reverse(),
{
    assert(entry(src, plan, i));
    let before = stack(src, plan, i);
    let after = stack(src, plan, i+1);
    let id = plan.ids[i];
    let node = src.arena.nodes@[id.0];
    let fresh = NodeId(i as u64);
    let added = children(Some(fresh), node.children@.len() as u32);
    let expected = before.drop_last() + node.children@.reverse();
    let remaining = before.len() - 1;
    assert(before.last() == order(src)[node.parent][plan.todo[i][0].1 as int]);
    assert(original(plan.ids, Some(fresh)) == Some(id));
    assert(order(src)[Some(id)] == node.children@);
    assert forall|j: int| 0 <= j < after.len() implies
        #[trigger] after[j] == expected[j] by {
        let k = after.len() - 1 - j;
        if j < remaining {
            assert(plan.todo[i+1][k] == plan.todo[i][before.len() - 1 - j]);
            assert(after[j] == before[j]);
        } else {
            assert(plan.todo[i+1][k] == added[k]);
            assert(added[k] == (Some(fresh), k as usize));
            assert(after[j] == node.children@[k]);
            assert(expected[j] == node.children@.reverse()[j - remaining]);
        }
    }
    assert(after =~= expected);
}
}
