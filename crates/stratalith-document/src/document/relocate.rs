use super::{id::NodeId, node::Node, store::Store};
#[cfg(verus_keep_ghost)]
use super::prune::unlinked;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn siblings<K>(
    m: Map<u64, Node<K>>, roots: Seq<NodeId>, p: Option<NodeId>,
) -> Seq<NodeId> {
    match p {
        None => roots,
        Some(x) => if m.contains_key(x.0) { m[x.0].children@ } else { Seq::empty() },
    }
}

pub(super) open spec fn ready<K>(
    m: Map<u64, Node<K>>, roots: Seq<NodeId>, id: NodeId, to: Option<NodeId>, index: usize,
) -> bool {
    let from = m[id.0].parent;
    &&& m.contains_key(id.0)
    &&& from.is_some() ==> m.contains_key(from.unwrap().0)
    &&& to.is_some() ==> m.contains_key(to.unwrap().0)
    &&& to != Some(id)
    &&& siblings(m, roots, from).contains(id)
    &&& siblings(m, roots, from).no_duplicates()
    &&& index + (if from == to { 1int } else { 0int }) <= siblings(m, roots, to).len()
}

pub(super) open spec fn splice(
    before: Seq<NodeId>, mid: Seq<NodeId>, after: Seq<NodeId>,
    p: Option<NodeId>, from: Option<NodeId>, to: Option<NodeId>, id: NodeId, index: usize,
) -> bool {
    &&& if p == from { unlinked(before, mid, id) } else { mid == before }
    &&& after == if p == to { mid.insert(index as int, id) } else { mid }
}

pub(super) open spec fn spliced(
    before: Seq<NodeId>, after: Seq<NodeId>, p: Option<NodeId>, from: Option<NodeId>,
    to: Option<NodeId>, id: NodeId, index: usize,
) -> bool {
    exists|mid: Seq<NodeId>| #[trigger] splice(before, mid, after, p, from, to, id, index)
}

pub(super) open spec fn moved<K>(
    m: Map<u64, Node<K>>, roots: Seq<NodeId>, n: Map<u64, Node<K>>, result: Seq<NodeId>,
    id: NodeId, to: Option<NodeId>, index: usize,
) -> bool {
    &&& n.dom() == m.dom()
    &&& forall|k: u64| m.contains_key(k) ==> {
        &&& #[trigger] n[k].parent == if k == id.0 { to } else { m[k].parent }
        &&& n[k].kind == m[k].kind
    }
    &&& forall|p: Option<NodeId>| #[trigger] spliced(
        siblings(m, roots, p), siblings(n, result, p), p, m[id.0].parent, to, id, index)

}
}

impl<K> Store<Node<K>> {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).indexed(), ready(old(self).nodes@, old(roots)@, id, to, index),
        ensures final(self).indexed(), final(self).next_id == old(self).next_id,
            moved(old(self).nodes@, old(roots)@, final(self).nodes@, final(roots)@, id, to, index),
    ))]
    pub(super) fn relocate(
        &mut self,
        roots: &mut Vec<NodeId>,
        id: NodeId,
        to: Option<NodeId>,
        index: usize,
    ) {
        let from = self.get(id).expect("live node").parent;
        self.detach(roots, id, from);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost a = self.nodes@;
            let ghost prior = roots@;
            let ghost m = old(self).nodes@;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(a.dom() =~= m.dom());
            if from == to {
                let before = siblings(m, old(roots)@, from);
                let mid = siblings(a, prior, from);
                assert(unlinked(before, mid, id));
                let i = choose|i: int| 0 <= i < before.len() && before[i] == id && mid == #[trigger] before.remove(i);
                before.remove_ensures(i);
            }
        }
        self.get_mut(id).expect("live node").parent = to;
        match to {
            Some(p) => self.get_mut(p).expect("live parent").children.insert(index, id),
            None => roots.insert(index, id),
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = self.nodes@;
            assert(n.dom() =~= m.dom());
            assert forall|k: u64| m.contains_key(k) implies {
                &&& #[trigger] n[k].parent == if k == id.0 { to } else { m[k].parent }
                &&& n[k].kind == m[k].kind
            } by {}
            assert forall|p: Option<NodeId>| #[trigger] spliced(
                siblings(m, old(roots)@, p), siblings(n, roots@, p), p, m[id.0].parent, to, id, index) by {
                let mid = siblings(a, prior, p);
                assert(splice(siblings(m, old(roots)@, p), mid, siblings(n, roots@, p),
                    p, from, to, id, index));
            }
            assert(moved(m, old(roots)@, n, roots@, id, to, index));
        }
    }
}

impl<K> Store<Node<K>> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.indexed(), self.nodes@.contains_key(id.0),
            siblings(self.nodes@, roots@, self.nodes@[id.0].parent).contains(id),
        ensures ({
            let list = siblings(self.nodes@, roots@, self.nodes@[id.0].parent);
            &&& r < list.len() <= usize::MAX
            &&& list[r as int] == id
            &&& list.index_of_first(id) == Some(r as int)
        }),
    ))]
    pub(super) fn index_of(&self, roots: &[NodeId], id: NodeId) -> usize {
        let parent = self.get(id).expect("live node").parent;
        let list = match parent {
            None => roots,
            Some(p) => self.get(p).expect("live parent").children.as_slice(),
        };
        #[cfg(verus_keep_ghost)]
        proof! { list@.index_of_first_ensures(id); }
        let mut i = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                list@ == siblings(self.nodes@, roots@, self.nodes@[id.0].parent),
                list@.index_of_first(id).is_some(),
                i <= list@.index_of_first(id).unwrap() < list.len(),
                list@[list@.index_of_first(id).unwrap()] == id,
                forall|j: int| 0 <= j < list@.index_of_first(id).unwrap() ==> #[trigger] list@[j] != id,
            decreases list.len() - i,
        ))]
        while list[i] != id {
            i += 1;
        }
        i
    }
}
