use super::{NodeId, OperationId, PositionError};
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use stratalith_document::NodeIdMap;
#[cfg(verus_keep_ghost)]
use crate::node_map::NodeIdMap;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::{
    btree_map_wf, lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq,
    lemma_btree_map_insert_ensures_if_obeys_cmp_concrete_eq,
}};

// This map describes one preview or visible tree. The projection retains
// the original local IDs of hidden nodes across changes to visibility.
#[derive(Clone, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) struct NodeMap {
    shared: NodeIdMap<OperationId>,
    local: BTreeMap<OperationId, NodeId>,
}

#[cfg(verus_keep_ghost)]
verus! {
impl NodeMap {
    pub closed spec fn key(&self, id: NodeId) -> Option<OperationId> {
        let a = self.shared.entries();
        if a.contains_key(id.0) { Some(a[id.0]) } else { None }
    }

    pub closed spec fn back(&self, key: OperationId) -> Option<NodeId> {
        if self.local@.contains_key(key) { Some(self.local@[key]) } else { None }
    }

    pub closed spec fn valid(&self) -> bool {
        let a = self.shared.entries();
        let b = self.local@;
        &&& self.shared.valid() && btree_map_wf(&self.local)
        &&& forall|i: u64| #[trigger] a.contains_key(i)
            ==> b.contains_key(a[i]) && b[a[i]] == NodeId(i)
        &&& forall|k: OperationId| #[trigger] b.contains_key(k)
            ==> a.contains_key(b[k].0) && a[b[k].0] == k
    }

    pub(crate) proof fn inverse(&self, local: NodeId, shared: OperationId)
        requires self.valid(),
        ensures (self.key(local) == Some(shared)) == (self.back(shared) == Some(local)),
    {}

    pub(crate) open spec fn can_bind(&self, id: NodeId, shared: OperationId) -> bool {
        self.key(id) == Some(shared) || (self.key(id).is_none() && self.back(shared).is_none())
    }

    pub(crate) open spec fn bound(&self, next: Self, id: NodeId, shared: OperationId) -> bool {
        &&& next.key(id) == Some(shared) && next.back(shared) == Some(id)
        &&& forall|other: NodeId| other != id ==> #[trigger] next.key(other) == self.key(other)
        &&& forall|k: OperationId| k != shared ==> #[trigger] next.back(k) == self.back(k)
    }
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl Default for NodeMap {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.valid(),
            forall|id: NodeId| #[trigger] r.key(id) == None,
            forall|key: OperationId| #[trigger] r.back(key) == None,
    ))]
    fn default() -> Self {
        Self { shared: NodeIdMap::new(), local: BTreeMap::new() }
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl NodeMap {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r == self.key(local),
    ))]
    pub(crate) fn shared_id(&self, local: NodeId) -> Option<OperationId> {
        self.shared.get(local).copied()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r == self.back(shared),
    ))]
    pub(crate) fn local_id(&self, shared: OperationId) -> Option<NodeId> {
        let entry = self.local.get(&shared);
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::operation_order::order_laws();
            lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq(&self.local, &shared, entry);
        }
        entry.copied()
    }

    // Repeating a binding is harmless. Redirecting either ID could turn an
    // old selection or a remote patch into an edit of an unrelated node.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(),
        ensures final(self).valid(), r == old(self).can_bind(id, shared),
            !r || old(self).key(id).is_some() ==> *final(self) == *old(self),
            r ==> old(self).bound(*final(self), id, shared),
    ))]
    #[must_use]
    pub(crate) fn bind(&mut self, id: NodeId, shared: OperationId) -> bool {
        if let Some(current) = self.shared_id(id) {
            #[cfg(verus_keep_ghost)]
            proof! {
                self.inverse(id, current);
                crate::operation_order::pair(current, shared);
            }
            return current == shared;
        }
        if self.local_id(shared).is_some() {
            return false;
        }
        self.shared.insert(id, shared);
        let _prior = self.local.insert(shared, id);
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::operation_order::order_laws();
            lemma_btree_map_insert_ensures_if_obeys_cmp_concrete_eq(
                &old(self).local, &self.local, shared, id, _prior);
            let a = self.shared.entries();
            let b = self.local@;
            assert forall|i: u64| #[trigger] a.contains_key(i) implies
                b.contains_key(a[i]) && b[a[i]] == NodeId(i) by {
                if i != id.0 {
                    assert(old(self).shared.entries().contains_key(i));
                    assert(a[i] != shared);
                }
            }
            assert forall|k: OperationId| #[trigger] b.contains_key(k) implies
                a.contains_key(b[k].0) && a[b[k].0] == k by {
                if k != shared {
                    assert(old(self).local@.contains_key(k));
                    assert(b[k] != id);
                }
            }
        }
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r.is_ok() == self.key(id).is_some(),
            r.is_ok() ==> self.back(r.unwrap()) == Some(id) && self.key(id) == Some(r.unwrap()),
            r.is_err() ==> r == Err(PositionError::UnrepresentableDocument),
    ))]
    pub(super) fn required(&self, id: NodeId) -> Result<OperationId, PositionError> {
        let shared = self.shared_id(id).ok_or(PositionError::UnrepresentableDocument)?;
        #[cfg(verus_keep_ghost)]
        proof! { self.inverse(id, shared); }
        Ok(shared)
    }

    // A resolved position addresses two live nodes in the same preview.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), self.key(block).is_some(), self.key(node).is_some(),
        ensures self.key(block) == Some(r.0), self.key(node) == Some(r.1),
            self.back(r.0) == Some(block), self.back(r.1) == Some(node),
    ))]
    pub(super) fn anchor_keys(&self, block: NodeId, node: NodeId) -> (OperationId, OperationId) {
        let owner = self.required(block).expect("mapped text block");
        let target = self.required(node).expect("mapped cursor node");
        (owner, target)
    }
}
