use crate::{Affinity, NodeId, TextBlockPosition};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn width(nodes: Seq<(NodeId, usize)>) -> int
    decreases nodes.len(),
{
    if nodes.len() == 0 { 0 } else { nodes[0].1 + width(nodes.drop_first()) }
}

pub(crate) open spec fn locate(nodes: Seq<(NodeId, usize)>, id: NodeId) -> Option<int>
    decreases nodes.len(),
{
    if nodes.len() == 0 { None }
    else if nodes[0].0 == id { Some(0) }
    else {
        match locate(nodes.drop_first(), id) {
            Some(n) => Some(nodes[0].1 + n),
            None => None,
        }
    }
}

proof fn nonnegative(nodes: Seq<(NodeId, usize)>)
    ensures width(nodes) >= 0,
    decreases nodes.len(),
{
    if nodes.len() > 0 { nonnegative(nodes.drop_first()); }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        visits.obeys_prophetic_iter_laws(),
        visits.remaining().len() <= limit,
        width(visits.remaining()) <= usize::MAX,
    ensures
        r.is_some() == locate(visits.remaining(), id).is_some(),
        r.is_some() ==> r.unwrap().block == block
            && r.unwrap().affinity == Affinity::Downstream
            && r.unwrap().offset <= width(visits.remaining())
            && r.unwrap().offset == locate(visits.remaining(), id).unwrap(),
))]
pub(super) fn offset_in_walk<I: Iterator<Item = (NodeId, usize)>>(
    block: NodeId,
    id: NodeId,
    visits: I,
    limit: usize,
) -> Option<TextBlockPosition> {
    let mut iter = visits;
    let mut remaining = limit;
    let mut offset = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            iter.obeys_prophetic_iter_laws(),
            iter.remaining().len() <= remaining,
            offset + width(iter.remaining()) <= usize::MAX,
            offset + width(iter.remaining()) == width(visits.remaining()),
            locate(visits.remaining(), id).is_some() == locate(iter.remaining(), id).is_some(),
            locate(visits.remaining(), id).is_some() ==> locate(visits.remaining(), id).unwrap()
                == offset + locate(iter.remaining(), id).unwrap(),
        decreases remaining,
    ))]
    while remaining > 0 {
        let (node, len) = iter.next()?;
        #[cfg(verus_keep_ghost)]
        proof! { nonnegative(iter.remaining()); }
        if node == id {
            return Some(TextBlockPosition {
                block,
                offset,
                affinity: Affinity::Downstream,
            });
        }
        offset += len;
        remaining -= 1;
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        visits.obeys_prophetic_iter_laws(),
        visits.remaining().len() <= usize::MAX,
        width(visits.remaining()) <= usize::MAX,
    ensures r == width(visits.remaining()),
))]
pub(super) fn width_in_walk<I: Iterator<Item = (NodeId, usize)>>(visits: I) -> usize {
    let mut iter = visits;
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost mut remaining = usize::MAX as int; }
    let mut total = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            iter.obeys_prophetic_iter_laws(),
            iter.remaining().len() <= remaining,
            total + width(iter.remaining()) == width(visits.remaining()),
            width(visits.remaining()) <= usize::MAX,
        decreases remaining,
    ))]
    loop {
        let Some((_, len)) = iter.next() else {
            return total;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            nonnegative(iter.remaining());
            remaining = remaining - 1;
        }
        total += len;
    }
}
