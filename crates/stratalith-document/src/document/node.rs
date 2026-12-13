use super::{id::NodeId, store::Store};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! { broadcast use vstd::std_specs::hash::group_hash_axioms; }

#[derive(Debug, Clone)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct Node<K> {
    pub(super) id: NodeId,
    pub(super) parent: Option<NodeId>,
    pub(super) kind: K,
    pub(super) children: Vec<NodeId>,
}

#[cfg(verus_keep_ghost)]
verus! {
impl<K> Store<Node<K>> {
    pub(super) open spec fn indexed(&self) -> bool {
        &&& self.valid()
        &&& forall|key: u64| #[trigger] self.nodes@.contains_key(key)
            ==> self.nodes@[key].id.0 == key
    }
}
}

impl<K> Store<Node<K>> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).indexed(),
        ensures
            final(self).indexed(), r.is_some() == (old(self).next_id < u64::MAX),
            r.is_none() ==> *final(self) == *old(self),
            r matches Some(id) ==> {
                let m = old(self).nodes@;
                let n = final(self).nodes@;
                &&& id.0 == old(self).next_id && !m.contains_key(id.0)
                &&& final(self).next_id == old(self).next_id + 1
                &&& n == m.insert(id.0, n[id.0])
                &&& n[id.0].parent == parent && n[id.0].kind == kind
                &&& n[id.0].children@.len() == 0
            },
    ))]
    pub(super) fn allocate_node(&mut self, parent: Option<NodeId>, kind: K) -> Option<NodeId> {
        let id = super::id::issue(&mut self.next_id)?;
        self.nodes.insert(id.0, Node {
            id,
            parent,
            kind,
            children: Vec::new(),
        });
        Some(id)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).indexed(),
        ensures
            final(self).indexed(),
            r == (node.id.0 < u64::MAX && node.id.0 <= old(self).next_id
                && !old(self).nodes@.contains_key(node.id.0)),
            !r ==> *final(self) == *old(self),
            r ==> final(self).nodes@ == old(self).nodes@.insert(node.id.0, node),
            final(self).next_id == if r && node.id.0 == old(self).next_id {
                old(self).next_id + 1
            } else { old(self).next_id as int },
    ))]
    pub(super) fn register_node(&mut self, node: Node<K>) -> bool {
        self.insert_supplied(node.id, node)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).indexed(),
            old(self).nodes@.contains_key(parent.0),
            index <= old(self).nodes@[parent.0].children@.len(),
        ensures
            final(self).indexed(), r.is_some() == (old(self).next_id < u64::MAX),
            r.is_none() ==> *final(self) == *old(self),
            r matches Some(id) ==> {
                let m = old(self).nodes@;
                let n = final(self).nodes@;
                &&& id.0 == old(self).next_id && !m.contains_key(id.0)
                &&& final(self).next_id == old(self).next_id + 1
                &&& n == m.insert(id.0, n[id.0]).insert(parent.0, n[parent.0])
                &&& n[id.0].parent == Some(parent) && n[id.0].kind == kind
                &&& n[id.0].children@.len() == 0
                &&& n[parent.0].kind == m[parent.0].kind
                &&& n[parent.0].parent == m[parent.0].parent
                &&& n[parent.0].children@ == m[parent.0].children@.insert(index as int, id)
            },
    ))]
    pub(super) fn allocate_child(
        &mut self,
        parent: NodeId,
        index: usize,
        kind: K,
    ) -> Option<NodeId> {
        let id = self.allocate_node(Some(parent), kind)?;
        self.get_mut(parent)
            .expect("parent exists")
            .children
            .insert(index, id);
        Some(id)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).indexed(), index <= old(roots)@.len(),
        ensures
            final(self).indexed(), r.is_some() == (old(self).next_id < u64::MAX),
            r.is_none() ==> *final(self) == *old(self) && *final(roots) == *old(roots),
            r matches Some(id) ==> {
                let m = old(self).nodes@;
                let n = final(self).nodes@;
                &&& id.0 == old(self).next_id && !m.contains_key(id.0)
                &&& final(self).next_id == old(self).next_id + 1
                &&& final(roots)@ == old(roots)@.insert(index as int, id)
                &&& n == m.insert(id.0, n[id.0])
                &&& n[id.0].parent == None && n[id.0].kind == kind
                &&& n[id.0].children@.len() == 0
            },
    ))]
    pub(super) fn allocate_root(
        &mut self,
        roots: &mut Vec<NodeId>,
        index: usize,
        kind: K,
    ) -> Option<NodeId> {
        let id = self.allocate_node(None, kind)?;
        roots.insert(index, id);
        Some(id)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).indexed(),
            match parent {
                Some(p) => old(self).nodes@.contains_key(p.0)
                    && index <= old(self).nodes@[p.0].children@.len(),
                None => index <= old(roots)@.len(),
            },
        ensures
            final(self).indexed(),
            r == (id.0 < u64::MAX && id.0 <= old(self).next_id && !old(self).nodes@.contains_key(id.0)),
            final(self).next_id == if r && id.0 == old(self).next_id {
                old(self).next_id + 1
            } else { old(self).next_id as int },
            !r ==> *final(self) == *old(self) && *final(roots) == *old(roots),
            r ==> {
                let m = old(self).nodes@;
                let n = final(self).nodes@;
                let added = m.insert(id.0, n[id.0]);
                &&& n[id.0].parent == parent
                &&& n[id.0].kind == kind
                &&& n[id.0].children@.len() == 0
                &&& match parent {
                    None => n == added && final(roots)@ == old(roots)@.insert(index as int, id),
                    Some(p) => {
                        &&& final(roots)@ == old(roots)@
                        &&& n == added.insert(p.0, n[p.0])
                        &&& n[p.0].parent == m[p.0].parent
                        &&& n[p.0].kind == m[p.0].kind
                        &&& n[p.0].children@ == m[p.0].children@.insert(index as int, id)
                    },
                }
            },
    ))]
    pub(super) fn insert_with_supplied_id(
        &mut self,
        roots: &mut Vec<NodeId>,
        id: NodeId,
        parent: Option<NodeId>,
        index: usize,
        kind: K,
    ) -> bool {
        if !self.register_node(Node {
            id,
            parent,
            kind,
            children: Vec::new(),
        }) {
            return false;
        }
        match parent {
            Some(p) => self.get_mut(p).expect("parent exists").children.insert(index, id),
            None => roots.insert(index, id),
        }
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).indexed(),
            parent.is_some() ==> old(self).nodes@.contains_key(parent.unwrap().0),
        ensures
            final(self).indexed(), r.is_some() == (old(self).next_id < u64::MAX),
            r.is_none() ==> *final(self) == *old(self) && *final(roots) == *old(roots),
            r matches Some(id) ==> {
                let m = old(self).nodes@;
                let n = final(self).nodes@;
                let added = m.insert(id.0, n[id.0]);
                &&& id.0 == old(self).next_id && !m.contains_key(id.0)
                &&& final(self).next_id == old(self).next_id + 1
                &&& n[id.0].parent == parent
                &&& n[id.0].kind == kind
                &&& n[id.0].children@.len() == 0
                &&& match parent {
                    None => n == added && final(roots)@ == old(roots)@.push(id),
                    Some(p) => {
                        &&& final(roots)@ == old(roots)@
                        &&& n == added.insert(p.0, n[p.0])
                        &&& n[p.0].parent == m[p.0].parent
                        &&& n[p.0].kind == m[p.0].kind
                        &&& n[p.0].children@ == m[p.0].children@.push(id)
                    },
                }
            },
    ))]
    pub(super) fn append_copy(
        &mut self,
        roots: &mut Vec<NodeId>,
        parent: Option<NodeId>,
        kind: K,
    ) -> Option<NodeId> {
        let id = self.allocate_node(parent, kind)?;
        match parent {
            Some(p) => self.get_mut(p).unwrap().children.push(id),
            None => roots.push(id),
        }
        Some(id)
    }
}
