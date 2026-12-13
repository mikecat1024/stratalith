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

#[cfg(verus_keep_ghost)]
use crate::forest::{forest, roots_match, under, edge, stable_under, sibling_membership};

impl crate::Document {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.arena.indexed(), self.arena.nodes@.contains_key(start.0),
            exists|d: Map<u64, nat>| #[trigger] forest(self.arena.nodes@, d),
        ensures forall|d: Map<u64, nat>| #[trigger] forest(self.arena.nodes@, d) ==>
            r == under(self.arena.nodes@, root, start, d[start.0]),
    ))]
    fn below_or_equal(&self, start: NodeId, root: NodeId) -> bool {
        let mut id = start;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost m = self.arena.nodes@;
            let ghost rank = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.arena.indexed(), self.arena.nodes@ == m, forest(m, rank), m.contains_key(id.0),
                forall|d: Map<u64, nat>| #[trigger] forest(m, d) ==>
                    under(m, root, start, d[start.0]) == under(m, root, id, d[id.0]),
            decreases rank[id.0],
        ))]
        while id != root {
            let node = self.arena.get(id).expect("ancestor is live");
            let Some(parent) = node.parent else { return false };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(edge(m, parent.0, id, rank));
                assert forall|d: Map<u64, nat>| #[trigger] forest(m, d) implies
                    under(m, root, start, d[start.0]) == under(m, root, parent, d[parent.0]) by {
                    assert(edge(m, parent.0, id, d));
                    stable_under(m, d, root, parent, (d[id.0] - 1) as nat);
                }
            }
            id = parent;
        }
        true
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug)]
pub(crate) enum MoveError {
    Missing(NodeId),
    NodeIdExhausted,
    Incompatible,
}

impl crate::Document {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).arena.indexed(), roots_match(old(self).arena.nodes@, old(self).blocks@),
            exists|d: Map<u64, nat>| #[trigger] forest(old(self).arena.nodes@, d),
        ensures
            final(self).arena.indexed(), final(self).arena.next_id == old(self).arena.next_id,
            roots_match(final(self).arena.nodes@, final(self).blocks@),
            exists|d: Map<u64, nat>| #[trigger] forest(final(self).arena.nodes@, d),
            crate::placement_invariant::valid(old(self).arena.nodes@)
                ==> crate::placement_invariant::valid(final(self).arena.nodes@),
            forall|d: Map<u64, nat>| #[trigger] forest(old(self).arena.nodes@, d) ==> {
                let m = old(self).arena.nodes@;
                r == if !m.contains_key(block.0) { Err(MoveError::Missing(block)) }
                    else if !m.contains_key(parent.0) { Err(MoveError::Missing(parent)) }
                    else if !crate::kind::block_kind(m[block.0].kind)
                        || !crate::kind::accepts_child(m[parent.0].kind, m[block.0].kind)
                        || under(m, block, parent, d[parent.0]) { Err(MoveError::Incompatible) }
                    else { Ok(()) }
            },
            r.is_err() ==> final(self).arena.nodes@ == old(self).arena.nodes@
                && final(self).blocks@ == old(self).blocks@,
            r.is_ok() ==> {
                let m = old(self).arena.nodes@;
                let n = final(self).arena.nodes@;
                let i = m[parent.0].children@.len() - if m[block.0].parent == Some(parent) { 1int } else { 0int };
                &&& moved(m, old(self).blocks@, n, final(self).blocks@, block, Some(parent), i as usize)
                &&& n[parent.0].children@.len() == i + 1
                &&& n[parent.0].children@.last() == block
            },
    ))]
    pub(super) fn append_block(&mut self, parent: NodeId, block: NodeId) -> Result<(), MoveError> {
        let Some(node) = self.arena.get(block) else { return Err(MoveError::Missing(block)) };
        let Some(container) = self.arena.get(parent) else { return Err(MoveError::Missing(parent)) };
        if !node.kind.is_block()
            || !container.kind.accepts(&node.kind)
            || self.below_or_equal(parent, block)
        {
            return Err(MoveError::Incompatible);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost m = self.arena.nodes@;
            let ghost prior = self.blocks@;
            let ghost d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let from = m[block.0].parent;
            sibling_membership(m, prior, d, from, block);
            if let Some(p) = from { assert(edge(m, p.0, block, d)); }
            assert(!under(m, block, parent, d[parent.0]));
        }
        let index = if node.parent == Some(parent) {
            container.children.len() - 1
        } else {
            container.children.len()
        };
        self.arena.relocate(&mut self.blocks, block, Some(parent), index);
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = self.arena.nodes@;
            let to = Some(parent);
            crate::forest::after_relocation(m, prior, n, self.blocks@, d, block, to, index);
            if crate::placement_invariant::valid(m) {
                assert(crate::placement_invariant::compatible(m, d, block, to));
                crate::placement_invariant::relocated(m, prior, n, self.blocks@, d, block, to, index);
            }
            let before = siblings(m, prior, to);
            let after = siblings(n, self.blocks@, to);
            let from = m[block.0].parent;
            assert(spliced(before, after, to, from, to, block, index));
            let mid = choose|mid: Seq<NodeId>| #[trigger] splice(before, mid, after, to, from, to, block, index);
            assert(mid.len() == index);
            assert(after[index as int] == block);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::MoveError;
    use crate::{builder::{block, document, paragraph}, kind};

    #[test]
    fn append_rejects_cycles_and_moves_an_existing_child_to_the_end() {
        let mut doc = document([block(kind::BlockQuote, [
            paragraph([]),
            block(kind::BlockQuote, [paragraph([])]),
        ])])
        .unwrap();
        let outer = doc.blocks()[0];
        let first = doc.node(outer).unwrap().children()[0];
        let inner = doc.node(outer).unwrap().children()[1];

        assert!(matches!(doc.append_block(inner, outer), Err(MoveError::Incompatible)));
        assert!(matches!(doc.append_block(outer, outer), Err(MoveError::Incompatible)));
        assert_eq!(doc.blocks(), &[outer]);
        assert_eq!(doc.node(outer).unwrap().children(), &[first, inner]);

        assert!(doc.append_block(outer, first).is_ok());
        assert_eq!(doc.node(outer).unwrap().children(), &[inner, first]);
        assert!(doc.append_block(inner, first).is_ok());
        assert_eq!(doc.node(outer).unwrap().children(), &[inner]);
        assert_eq!(doc.node(inner).unwrap().children().last(), Some(&first));
        assert_eq!(doc.node(first).unwrap().parent(), Some(inner));
    }
}
