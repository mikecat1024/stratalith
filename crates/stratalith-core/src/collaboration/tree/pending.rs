use super::{OperationId, walk::Site};
#[cfg(verus_keep_ghost)]
use super::walk::keys;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn appended(
    before: Seq<Site>, next: Seq<Site>, children: Seq<OperationId>, parent: Option<OperationId>,
) -> bool {
    &&& next.len() == before.len() + children.len()
    &&& next.take(before.len() as int) == before
    &&& forall|i: int| 0 <= i < before.len() ==> #[trigger] next[i] == before[i]
    &&& forall|i: int| before.len() <= i < next.len() ==>
        #[trigger] next[i] == (children[next.len()-1-i], parent)
}

pub(crate) open spec fn fresh(before: Seq<Site>, children: Seq<OperationId>) -> bool {
    &&& keys(before).no_duplicates() && children.no_duplicates()
    &&& forall|i: int| 0 <= i < children.len() ==> !keys(before).contains(#[trigger] children[i])
}

pub(crate) proof fn unique(
    before: Seq<Site>, next: Seq<Site>, children: Seq<OperationId>, parent: Option<OperationId>,
)
    requires appended(before, next, children, parent), fresh(before, children),
    ensures keys(next).no_duplicates(),
{
    let a = keys(before);
    let b = keys(next);
    assert forall|i: int, j: int| 0 <= i < j < b.len() implies
        #[trigger] b[i] != #[trigger] b[j] by {
        if j < before.len() {
            assert(b[i] == a[i] && b[j] == a[j]);
        } else if i < before.len() {
            assert(b[i] == a[i]);
            assert(a.contains(b[i]));
            assert(b[j] == children[next.len()-1-j]);
        } else {
            assert(children[next.len()-1-j] != children[next.len()-1-i]);
        }
    }
}
}

// Push the last child first so popping visits siblings in document order.
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures appended(old(stack)@, final(stack)@, children@, parent),
        fresh(old(stack)@, children@) ==> keys(final(stack)@).no_duplicates(),
))]
pub(super) fn push_children(
    stack: &mut Vec<Site>,
    children: &[OperationId],
    parent: Option<OperationId>,
) {
    let mut remaining = children.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            remaining <= children.len(),
            stack.len() + remaining == old(stack).len() + children.len(),
            forall|i: int| 0 <= i < old(stack).len() ==> #[trigger] stack@[i] == old(stack)@[i],
            forall|i: int| old(stack).len() <= i < stack.len() ==>
                #[trigger] stack@[i] == (children@[old(stack).len()+children.len()-1-i], parent),
        decreases remaining,
    ))]
    while remaining > 0 {
        remaining -= 1;
        stack.push((children[remaining], parent));
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(stack@.take(old(stack).len() as int) =~= old(stack)@);
        if fresh(old(stack)@, children@) {
            unique(old(stack)@, stack@, children@, parent);
        }
    }
}
