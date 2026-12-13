use super::{DocumentError, NodeId, NodeMap, OperationId, ProjectedDocument};
use crate::PositionError;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn parent_result(
    ids: NodeMap, parent: Option<OperationId>,
) -> Result<Option<NodeId>, PositionError> {
    match parent {
        None => Ok(None),
        Some(key) => match ids.back(key) {
            Some(id) => Ok(Some(id)),
            None => Err(PositionError::UnrepresentableDocument),
        },
    }
}

pub(crate) open spec fn expected(
    view: ProjectedDocument<OperationId>, ids: NodeMap, key: OperationId, available: Seq<NodeId>,
) -> Result<NodeId, DocumentError> {
    match view.lookup(key) {
        Some(id) => if ids.can_bind(id, key) { Ok(id) }
            else { Err(DocumentError::NodeUnavailable(id)) },
        None if available.len() == 0 => Err(DocumentError::NodeIdExhausted),
        None => {
            let id = available[0];
            if id.0 < view.document.arena.next_id || !ids.can_bind(id, key) {
                Err(DocumentError::NodeUnavailable(id))
            } else {
                Ok(id)
            }
        },
    }
}
}

// Only a root has no parent. An unresolved key cannot promote a child to a root.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires ids.valid(),
    ensures r == parent_result(*ids, parent),
        r matches Ok(Some(id)) ==> ids.key(id) == parent,
))]
pub(super) fn parent_id(
    ids: &NodeMap,
    parent: Option<OperationId>,
) -> Result<Option<NodeId>, PositionError> {
    match parent {
        None => Ok(None),
        Some(key) => {
            let id = ids.local_id(key).ok_or(PositionError::UnrepresentableDocument)?;
            #[cfg(verus_keep_ghost)]
            proof! { ids.inverse(id, key); }
            Ok(Some(id))
        }
    }
}

// A hidden node keeps its original assignment. Only the projection can
// authorize reuse, even if the old ID is absent from the visible tree.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires view.can_lookup(), old(ids).valid(),
        view.lookup(key).is_none() ==> (*old(fresh)).obeys_prophetic_iter_laws(),
    ensures
        r == expected(*view, *old(ids), key, (*old(fresh)).remaining()),
        final(ids).valid(),
        r.is_err() ==> *final(ids) == *old(ids),
        r matches Ok(id) ==> old(ids).bound(*final(ids), id, key)
            && (view.lookup(key) == Some(id)
                || (view.lookup(key).is_none() && id.0 >= view.document.arena.next_id)),
        view.lookup(key).is_some() ==> *final(fresh) == *old(fresh),
        view.lookup(key).is_none() ==> {
            let xs = (*old(fresh)).remaining();
            let made = (*old(fresh)).produces();
            &&& (*final(fresh)).obeys_prophetic_iter_laws()
            &&& made.len() == xs.len()
            &&& xs.len() > 0 ==> made[0]
            &&& (*final(fresh)).produces() == if xs.len() > 0 { made.skip(1) } else { made }
            &&& (*final(fresh)).remaining() == if xs.len() > 0 { xs.skip(1) } else { seq![] }
        },
))]
pub(super) fn bind_visible<I: Iterator<Item = NodeId>>(
    view: &ProjectedDocument<OperationId>,
    ids: &mut NodeMap,
    key: OperationId,
    fresh: &mut I,
) -> Result<NodeId, DocumentError> {
    let id = match view.assigned(&key) {
        Some(id) => id,
        None => {
            let next = fresh.next().ok_or(DocumentError::NodeIdExhausted)?;
            if view.previously_issued(next) {
                return Err(DocumentError::NodeUnavailable(next));
            }
            next
        }
    };
    if !ids.bind(id, key) {
        return Err(DocumentError::NodeUnavailable(id));
    }
    Ok(id)
}
