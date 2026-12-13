use super::OperationId;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn ordered(kept: Seq<OperationId>, all: Seq<OperationId>) -> bool {
    forall|i: int, j: int| 0 <= i < j < kept.len() ==> {
        let a = #[trigger] kept[i];
        let b = #[trigger] kept[j];
        &&& all.contains(a) && all.contains(b)
        &&& all.index_of(a) < all.index_of(b)
    }
}

pub(crate) open spec fn position(list: Seq<OperationId>, after: Option<OperationId>) -> int {
    match after {
        Some(anchor) if list.contains(anchor) => list.index_of(anchor) + 1,
        _ => 0,
    }
}

pub(crate) open spec fn attached(
    before: Seq<OperationId>, next: Seq<OperationId>, node: OperationId, after: Option<OperationId>,
) -> bool {
    &&& next.no_duplicates() && next.len() == before.len()+1
    &&& next == before.insert(position(before, after), node)
    &&& next.contains(node) && next.index_of(node) == position(before, after)
    &&& forall|k: OperationId| #[trigger] next.contains(k) == (before.contains(k) || k == node)
    &&& ordered(before, next)
}

pub(crate) open spec fn detached(
    before: Seq<OperationId>, next: Seq<OperationId>, node: OperationId,
) -> bool {
    &&& next.no_duplicates() && next.len()+1 == before.len()
    &&& next == before.remove(before.index_of(node))
    &&& !next.contains(node)
    &&& forall|k: OperationId| #[trigger] next.contains(k) == (before.contains(k) && k != node)
    &&& ordered(next, before)
}

// In either direction, the same gap accounts for the single missing child.
proof fn gap(kept: Seq<OperationId>, all: Seq<OperationId>, node: OperationId, at: int)
    requires 0 <= at <= kept.len(), all == kept.insert(at, node),
        all.no_duplicates() || (kept.no_duplicates() && !kept.contains(node)),
    ensures
        all.no_duplicates(), kept.no_duplicates(), !kept.contains(node),
        all.contains(node), all.index_of(node) == at, ordered(kept, all),
        forall|k: OperationId| #[trigger] all.contains(k) == (kept.contains(k) || k == node),
        forall|k: OperationId| #[trigger] kept.contains(k) == (all.contains(k) && k != node),
{
    assert(all[at] == node);
    assert(all.contains(node));
    if !all.no_duplicates() {
        assert forall|i: int, j: int| 0 <= i < j < all.len() implies
            #[trigger] all[i] != #[trigger] all[j] by {
            if i != at {
                assert(kept[if i < at { i } else { i-1 }] == all[i]);
                assert(kept.contains(all[i]));
            }
            if j != at {
                assert(kept[if j < at { j } else { j-1 }] == all[j]);
                assert(kept.contains(all[j]));
            }
        }
        assert(all.no_duplicates());
    }
    assert forall|i: int| 0 <= i < kept.len() implies {
        let k = #[trigger] kept[i];
        &&& k != node && all.contains(k)
        &&& all.index_of(k) == if i < at { i } else { i+1 }
    } by {
        let j = if i < at { i } else { i+1 };
        assert(all[j] == kept[i]);
        assert(all.contains(kept[i]));
        assert(all[all.index_of(kept[i])] == all[j]);
    }
    assert forall|k: OperationId| #[trigger] all.contains(k) == (kept.contains(k) || k == node) by {
        if all.contains(k) && k != node {
            let i = all.index_of(k);
            assert(kept[if i < at { i } else { i-1 }] == k);
        }
        if kept.contains(k) { assert(kept[kept.index_of(k)] == k); }
    }
    if kept.contains(node) { assert(kept[kept.index_of(node)] == node); }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires list@.no_duplicates(),
    ensures r.is_some() == list@.contains(key),
        r matches Some(i) ==> i < list.len() && i == list@.index_of(key),
))]
fn find(list: &[OperationId], key: OperationId) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= list.len(), list@.no_duplicates(),
            forall|j: int| 0 <= j < i ==> #[trigger] list@[j] != key,
        decreases list.len() - i,
    ))]
    while i < list.len() {
        let current = list[i];
        #[cfg(verus_keep_ghost)]
        proof! { crate::operation_order::pair(current, key); }
        if current == key {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(list@.contains(key));
                assert(list@[list@.index_of(key)] == key);
            }
            return Some(i);
        }
        i += 1;
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires old(list)@.no_duplicates(), old(list)@.contains(node),
    ensures detached(old(list)@, final(list)@, node),
))]
pub(super) fn detach(list: &mut Vec<OperationId>, node: OperationId) {
    if let Some(i) = find(list, node) {
        list.remove(i);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(list@.insert(i as int, node) =~= old(list)@);
            gap(list@, old(list)@, node, i as int);
        }
    }
}

// The anchor may be absent in this revision. Such placements go first.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires old(list)@.no_duplicates(), !old(list)@.contains(node),
    ensures attached(old(list)@, final(list)@, node, after),
))]
pub(super) fn attach(list: &mut Vec<OperationId>, node: OperationId, after: Option<OperationId>) {
    let at = match after {
        Some(anchor) => match find(list, anchor) {
            Some(i) => i + 1,
            None => 0,
        },
        None => 0,
    };
    list.insert(at, node);
    #[cfg(verus_keep_ghost)]
    proof! { gap(old(list)@, list@, node, at as int); }
}
