use super::{Document, NodeId, NodeMap, OperationId, PositionError, ProjectedDocument};
#[cfg(verus_keep_ghost)]
use crate::{
    assigned_prefix::bound, operation_order, reservations::{mapping, stable},
    reserved_ids, seed_ids::{bindings, distinct}, wrap::sound,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
impl NodeMap {
    pub(crate) open spec fn keys(&self) -> spec_fn(NodeId) -> Option<OperationId> {
        |id: NodeId| self.key(id)
    }

    pub(crate) open spec fn covers(&self, doc: Document) -> bool {
        forall|id: NodeId| #[trigger] doc.arena.nodes@.contains_key(id.0) ==> self.key(id).is_some()
    }

    pub(crate) open spec fn projected(&self, doc: Document, view: ProjectedDocument<OperationId>) -> bool {
        &&& view.document == doc && view.can_stage()
        &&& reserved_ids::valid(doc.arena.next_id, view.known@) && bound(doc, view.known@)
        &&& view.known@.len() == doc.arena.nodes@.dom().len()
        &&& bindings(doc, self.keys(), view.known@)
        &&& forall|k: OperationId| #[trigger] view.lookup(k) == match self.back(k) {
            Some(id) if doc.arena.nodes@.contains_key(id.0) => Some(id),
            _ => None,
        }
    }

    proof fn unique_keys(&self, doc: Document)
        requires self.valid(),
        ensures distinct(doc, self.keys()) == self.covers(doc),
    {
        if self.covers(doc) {
            let live = doc.arena.nodes@;
            assert forall|x: NodeId, y: NodeId| live.contains_key(x.0) && live.contains_key(y.0)
                && #[trigger] self.key(x) == #[trigger] self.key(y) implies x == y by {
                let k = self.key(x).unwrap();
                self.inverse(x, k);
                self.inverse(y, k);
            }
        }
    }
}
}

impl NodeMap {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures stable(r), mapping(r) == self.keys(),
    ))]
    pub(super) fn mapper(&self) -> impl Fn(NodeId) -> Option<OperationId> + '_ {
        let key = {
            #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                requires self.valid(),
                ensures r == self.key(id),
            ))]
            |id: NodeId| -> Option<OperationId> { self.shared_id(id) }
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|id: NodeId| {
                &&& #[trigger] key.requires((id,))
                &&& mapping(key)(id) == self.key(id)
                &&& forall|k: Option<OperationId>| key.ensures((id,), k) ==> mapping(key)(id) == k
            } by {
                assert(key.ensures((id,), self.key(id)));
            }
            assert(stable(key));
            assert(mapping(key) =~= self.keys());
        }
        key
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), sound(document),
        ensures
            r.is_ok() == self.covers(document),
            r matches Ok(view) ==> self.projected(document, view),
            r.is_err() ==> r == Err(PositionError::UnrepresentableDocument),
    ))]
    pub(crate) fn project(
        &self,
        document: Document,
    ) -> Result<ProjectedDocument<OperationId>, PositionError> {
        let key = self.mapper();
        #[cfg(verus_keep_ghost)]
        proof! {
            operation_order::order_laws();
            self.unique_keys(document);
        }
        match ProjectedDocument::new(document, key) {
            Ok(view) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let live = document.arena.nodes@;
                    assert forall|k: OperationId| #[trigger] view.lookup(k) == match self.back(k) {
                        Some(id) if live.contains_key(id.0) => Some(id),
                        _ => None,
                    } by {
                        if view.known@.contains_key(k) {
                            self.inverse(view.known@[k], k);
                        }
                        if let Some(id) = self.back(k) {
                            self.inverse(id, k);
                        }
                    }
                }
                Ok(view)
            }
            Err(_) => Err(PositionError::UnrepresentableDocument),
        }
    }
}
