use super::{id::NodeId, node::Node, store::Store};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn transferred<K>(
    m: Map<u64, Node<K>>, n: Map<u64, Node<K>>, from: NodeId, index: usize, to: NodeId,
) -> bool {
    let tail = m[from.0].children@.skip(index as int);
    &&& n.dom() == m.dom()
    &&& forall|k: u64| m.contains_key(k) ==> {
        &&& #[trigger] n[k].parent == if tail.contains(NodeId(k)) { Some(to) } else { m[k].parent }
        &&& n[k].kind == m[k].kind
        &&& n[k].children@ == if k == from.0 { m[k].children@.take(index as int) }
            else if k == to.0 { m[k].children@ + tail } else { m[k].children@ }
    }
}
}

impl<K> Store<Node<K>> {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).indexed(),
            forall|i: int| 0 <= i < tail.len() ==> old(self).nodes@.contains_key(#[trigger] tail@[i].0),
        ensures
            final(self).indexed(), final(self).next_id == old(self).next_id,
            final(self).nodes@.dom() == old(self).nodes@.dom(),
            forall|k: u64| old(self).nodes@.contains_key(k) ==> {
                &&& #[trigger] final(self).nodes@[k].parent ==
                    if tail@.contains(NodeId(k)) { Some(to) } else { old(self).nodes@[k].parent }
                &&& final(self).nodes@[k].kind == old(self).nodes@[k].kind
                &&& final(self).nodes@[k].children@ == old(self).nodes@[k].children@
            },
    ))]
    fn reparent(&mut self, tail: &[NodeId], to: NodeId) {
        let mut i = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= tail.len(), self.indexed(), self.next_id == old(self).next_id,
                self.nodes@.dom() == old(self).nodes@.dom(),
                forall|j: int| 0 <= j < tail.len() ==> self.nodes@.contains_key(#[trigger] tail@[j].0),
                forall|k: u64| old(self).nodes@.contains_key(k) ==> {
                    &&& #[trigger] self.nodes@[k].parent ==
                        if tail@.take(i as int).contains(NodeId(k)) { Some(to) } else { old(self).nodes@[k].parent }
                    &&& self.nodes@[k].kind == old(self).nodes@[k].kind
                    &&& self.nodes@[k].children@ == old(self).nodes@[k].children@
                },
            decreases tail.len() - i,
        ))]
        while i < tail.len() {
            let id = tail[i];
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost prev = self.nodes@; }
            self.get_mut(id).expect("live child").parent = Some(to);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(tail@.take(i + 1) =~= tail@.take(i as int) + seq![id]);
                assert forall|c: NodeId| #[trigger] tail@.take(i + 1).contains(c) ==
                    (tail@.take(i as int).contains(c) || c == id) by {
                    vstd::seq_lib::lemma_seq_concat_contains_all_elements(tail@.take(i as int), seq![id], c);
                    assert(seq![id][0] == id);
                }
                assert forall|k: u64| old(self).nodes@.contains_key(k) implies {
                    &&& #[trigger] self.nodes@[k].parent ==
                        if tail@.take(i + 1).contains(NodeId(k)) { Some(to) } else { old(self).nodes@[k].parent }
                    &&& self.nodes@[k].kind == old(self).nodes@[k].kind
                    &&& self.nodes@[k].children@ == old(self).nodes@[k].children@
                } by {
                    assert(prev[k].parent == if tail@.take(i as int).contains(NodeId(k)) {
                        Some(to)
                    } else { old(self).nodes@[k].parent });
                }
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(tail@.take(i as int) =~= tail@); }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).indexed(), from != to,
            old(self).nodes@.contains_key(from.0), old(self).nodes@.contains_key(to.0),
            index <= old(self).nodes@[from.0].children@.len(),
            forall|c: NodeId| #[trigger] old(self).nodes@[from.0].children@.contains(c)
                ==> old(self).nodes@.contains_key(c.0),
        ensures
            final(self).indexed(), final(self).next_id == old(self).next_id,
            transferred(old(self).nodes@, final(self).nodes@, from, index, to),
    ))]
    pub(super) fn move_suffix(&mut self, from: NodeId, index: usize, to: NodeId) {
        let mut tail = self.get_mut(from).expect("live source").children.split_off(index);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i: int| 0 <= i < tail.len() implies self.nodes@.contains_key(#[trigger] tail@[i].0) by {
                assert(old(self).nodes@[from.0].children@[index + i] == tail@[i]);
                assert(old(self).nodes@[from.0].children@.contains(tail@[i]));
            }
        }
        self.reparent(&tail, to);
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost updated = self.nodes@; }
        self.get_mut(to).expect("live destination").children.append(&mut tail);

        #[cfg(verus_keep_ghost)]
        proof! {
            let m = old(self).nodes@;
            let n = self.nodes@;
            let moved = m[from.0].children@.skip(index as int);
            assert(n.dom() =~= m.dom());
            assert forall|k: u64| m.contains_key(k) implies {
                &&& #[trigger] n[k].parent == if moved.contains(NodeId(k)) { Some(to) } else { m[k].parent }
                &&& n[k].kind == m[k].kind
                &&& n[k].children@ == if k == from.0 { m[k].children@.take(index as int) }
                    else if k == to.0 { m[k].children@ + moved } else { m[k].children@ }
            } by {
                assert(updated[k].parent == if moved.contains(NodeId(k)) { Some(to) } else { m[k].parent });
            }
        }
    }
}
