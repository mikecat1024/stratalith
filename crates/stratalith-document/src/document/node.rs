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
        requires old(self).indexed(), old(self).next_id < u64::MAX,
        ensures
            final(self).indexed(), r.0 == old(self).next_id,
            final(self).next_id == old(self).next_id + 1,
            !old(self).nodes@.contains_key(r.0),
            final(self).nodes@ == old(self).nodes@.insert(r.0, final(self).nodes@[r.0]),
            final(self).nodes@[r.0].parent == parent,
            final(self).nodes@[r.0].kind == kind,
            final(self).nodes@[r.0].children@.len() == 0,
    ))]
    pub(super) fn allocate_node(&mut self, parent: Option<NodeId>, kind: K) -> NodeId {
        let id = super::id::issue(&mut self.next_id).expect("node IDs exhausted");
        self.nodes.insert(id.0, Node {
            id,
            parent,
            kind,
            children: Vec::new(),
        });
        id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).indexed(), node.id.0 < u64::MAX,
        ensures
            final(self).indexed(),
            r == (node.id.0 <= old(self).next_id && !old(self).nodes@.contains_key(node.id.0)),
            final(self).nodes@ == if r {
                old(self).nodes@.insert(node.id.0, node)
            } else { old(self).nodes@ },
            final(self).next_id == if node.id.0 == old(self).next_id {
                old(self).next_id + 1
            } else { old(self).next_id as int },
    ))]
    pub(super) fn register_node(&mut self, node: Node<K>) -> bool {
        self.insert_supplied(node.id, node)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).indexed(), old(self).next_id < u64::MAX,
            old(self).nodes@.contains_key(parent.0),
            index <= old(self).nodes@[parent.0].children@.len(),
        ensures
            final(self).indexed(), r.0 == old(self).next_id,
            final(self).next_id == old(self).next_id + 1,
            !old(self).nodes@.contains_key(r.0),
            final(self).nodes@ == old(self).nodes@
                .insert(r.0, final(self).nodes@[r.0])
                .insert(parent.0, final(self).nodes@[parent.0]),
            final(self).nodes@[r.0].parent == Some(parent),
            final(self).nodes@[r.0].kind == kind,
            final(self).nodes@[r.0].children@.len() == 0,
            final(self).nodes@[parent.0].kind == old(self).nodes@[parent.0].kind,
            final(self).nodes@[parent.0].parent == old(self).nodes@[parent.0].parent,
            final(self).nodes@[parent.0].children@ ==
                old(self).nodes@[parent.0].children@.insert(index as int, r),
    ))]
    pub(super) fn allocate_child(&mut self, parent: NodeId, index: usize, kind: K) -> NodeId {
        let id = self.allocate_node(Some(parent), kind);
        self.get_mut(parent)
            .expect("parent exists")
            .children
            .insert(index, id);
        id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).indexed(), old(self).next_id < u64::MAX,
            index <= old(roots)@.len(),
        ensures
            final(roots)@ == old(roots)@.insert(index as int, r),
            final(self).indexed(), r.0 == old(self).next_id,
            final(self).next_id == old(self).next_id + 1,
            !old(self).nodes@.contains_key(r.0),
            final(self).nodes@ == old(self).nodes@.insert(r.0, final(self).nodes@[r.0]),
            final(self).nodes@[r.0].parent == None,
            final(self).nodes@[r.0].kind == kind,
            final(self).nodes@[r.0].children@.len() == 0,
    ))]
    pub(super) fn allocate_root(
        &mut self,
        roots: &mut Vec<NodeId>,
        index: usize,
        kind: K,
    ) -> NodeId {
        let id = self.allocate_node(None, kind);
        roots.insert(index, id);
        id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).indexed(), id.0 < u64::MAX,
            match parent {
                Some(p) => old(self).nodes@.contains_key(p.0)
                    && index <= old(self).nodes@[p.0].children@.len(),
                None => index <= old(roots)@.len(),
            },
        ensures
            final(self).indexed(),
            r == (id.0 <= old(self).next_id && !old(self).nodes@.contains_key(id.0)),
            final(self).next_id == if id.0 == old(self).next_id {
                old(self).next_id + 1
            } else { old(self).next_id as int },
            !r ==> final(self).nodes@ == old(self).nodes@ && final(roots)@ == old(roots)@,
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

    #[cfg_attr(verus_keep_ghost, verus_spec(id =>
        requires
            old(self).indexed(), old(self).next_id < u64::MAX,
            parent.is_some() ==> old(self).nodes@.contains_key(parent.unwrap().0),
        ensures
            final(self).indexed(), id.0 == old(self).next_id,
            final(self).next_id == old(self).next_id + 1,
            !old(self).nodes@.contains_key(id.0),
            ({
                let m = old(self).nodes@;
                let n = final(self).nodes@;
                let added = m.insert(id.0, n[id.0]);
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
            }),
    ))]
    pub(super) fn append_copy(
        &mut self,
        roots: &mut Vec<NodeId>,
        parent: Option<NodeId>,
        kind: K,
    ) -> NodeId {
        let id = self.allocate_node(parent, kind);
        match parent {
            Some(p) => self.get_mut(p).unwrap().children.push(id),
            None => roots.push(id),
        }
        id
    }
}
