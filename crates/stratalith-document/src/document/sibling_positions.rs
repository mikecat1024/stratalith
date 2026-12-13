use super::{Document, node_map::NodeIdMap, walk};
use crate::NodeId;
#[cfg(verus_keep_ghost)]
use crate::{
    forest::{edge, forest}, preorder::{complete, preorder}, relocate::siblings, wrap::sound,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
type Positions = Map<u64, usize>;

pub(crate) open spec fn placed(doc: Document, x: NodeId, i: usize) -> bool {
    let nodes = doc.arena.nodes@;
    let list = siblings(nodes, doc.blocks@, nodes[x.0].parent);
    &&& nodes.contains_key(x.0)
    &&& i < list.len() && i < usize::MAX
    &&& list[i as int] == x && list.index_of(x) == i
}

pub open(crate) spec fn indexed(doc: Document, m: Map<u64, usize>) -> bool {
    &&& m.dom() == doc.arena.nodes@.dom()
    &&& forall|x: NodeId| #[trigger] doc.arena.nodes@.contains_key(x.0) ==> placed(doc, x, m[x.0])
}

pub open(crate) spec fn can_index(doc: Document) -> bool { sound(doc) }

spec fn correct(doc: Document, m: Positions) -> bool {
    forall|x: NodeId| #[trigger] m.contains_key(x.0) ==> placed(doc, x, m[x.0])
}

spec fn known(m: Positions, ids: Seq<NodeId>) -> bool {
    forall|i: int| 0 <= i < ids.len() ==> m.contains_key((#[trigger] ids[i]).0)
}

// Each new entry records a position in the already pushed suffix.
spec fn pushed(before: Positions, next: Positions, list: Seq<NodeId>, start: int) -> bool {
    &&& list.len() <= usize::MAX && before.dom().subset_of(next.dom())
    &&& forall|i: int| start <= i < list.len() ==> next.contains_key((#[trigger] list[i]).0)
    &&& forall|k: u64| #[trigger] next.contains_key(k) ==> {
        let i = next[k] as int;
        (before.contains_key(k) && before[k] == next[k]) || (start <= i < list.len() && list[i].0 == k)
    }
}

proof fn group(
    doc: Document, parent: Option<NodeId>, pending: Seq<NodeId>, before: Positions, next: Positions,
)
    requires sound(doc), correct(doc, before), known(before, pending),
        pushed(before, next, siblings(doc.arena.nodes@, doc.blocks@, parent), 0),
    ensures correct(doc, next),
        known(next, pending + siblings(doc.arena.nodes@, doc.blocks@, parent).reverse()),
{
    let m = doc.arena.nodes@;
    let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    let list = siblings(m, doc.blocks@, parent);
    assert forall|x: NodeId| #[trigger] next.contains_key(x.0) implies placed(doc, x, next[x.0]) by {
        if !before.contains_key(x.0) || before[x.0] != next[x.0] {
            let i = next[x.0] as int;
            assert(list[i] == x);
            assert(list.contains(x));
            if let Some(p) = parent { assert(edge(m, p.0, x, d)); }
            assert(m[x.0].parent == parent);
            assert(list.no_duplicates());
            assert(list[list.index_of(x)] == x);
            assert(list.index_of(x) == i);
        }
    }
    let stack = pending + list.reverse();
    assert forall|i: int| 0 <= i < stack.len() implies next.contains_key((#[trigger] stack[i]).0) by {
        if i < pending.len() {
            assert(before.contains_key(pending[i].0));
        } else {
            assert(stack[i] == list[stack.len()-1-i]);
        }
    }
}

proof fn finish(doc: Document, ids: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, m: Positions)
    requires preorder(doc, ids, stacks), correct(doc, m), known(m, ids),
    ensures indexed(doc, m),
{
    let nodes = doc.arena.nodes@;
    assert forall|k: u64| m.contains_key(k) == #[trigger] nodes.contains_key(k) by {
        if nodes.contains_key(k) {
            assert(ids.contains(NodeId(k)));
            assert(ids[ids.index_of(NodeId(k))] == NodeId(k));
        }
    }
    assert(m.dom() =~= nodes.dom());
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires old(positions).valid(),
    ensures final(positions).valid(), pushed(old(positions).entries(), final(positions).entries(), list@, 0),
        final(pending)@ == old(pending)@ + list@.reverse(),
))]
fn descend(list: &[NodeId], positions: &mut NodeIdMap<usize>, pending: &mut Vec<NodeId>) {
    let mut i = list.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= list.len(), positions.valid(),
            pushed(old(positions).entries(), positions.entries(), list@, i as int),
            pending@ == old(pending)@ + list@.reverse().take(list.len()-i),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        let id = list[i];
        positions.insert(id, i);
        pending.push(id);
        #[cfg(verus_keep_ghost)]
        proof! { assert(pending@ =~= old(pending)@ + list@.reverse().take(list.len()-i)); }
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(list@.reverse().take(list.len() as int) =~= list@.reverse()); }
}

impl Document {
    /// Returns each live node's zero-based index among its siblings.
    /// Top-level blocks use their position in [`Self::blocks`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires can_index(*self),
        ensures r.valid(), indexed(*self, r.entries()),
    ))]
    pub fn sibling_indices(&self) -> NodeIdMap<usize> {
        let mut positions = NodeIdMap::new();
        let mut pending = Vec::new();
        descend(&self.blocks, &mut positions, &mut pending);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            complete(*self);
            let ghost (ids, stacks) = choose|ids: Seq<NodeId>, stacks: Seq<Seq<NodeId>>|
                #[trigger] preorder(*self, ids, stacks);
            let ghost mut n = 0int;
            group(*self, None, seq![], Map::empty(), positions.entries());
            assert(pending@ =~= self.blocks@.reverse());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                sound(*self), preorder(*self, ids, stacks), 0 <= n <= ids.len(), pending@ == stacks[n],
                positions.valid(), correct(*self, positions.entries()), known(positions.entries(), pending@),
                forall|i: int| 0 <= i < n ==> positions.entries().contains_key((#[trigger] ids[i]).0),
            decreases ids.len()-n,
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = positions.entries();
                if n == ids.len() {
                    assert(stacks[n] == stacks.last());
                } else {
                    assert(stacks[n].last() == ids[n]);
                    assert(stacks[n][stacks[n].len()-1] == ids[n]);
                    assert(before.contains_key(ids[n].0));
                    assert(self.arena.nodes@.contains_key(ids[n].0));
                }
            }
            let Some(node) = walk::pop_live(&self.arena, &mut pending) else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(n == ids.len());
                    finish(*self, ids, stacks, positions.entries());
                }
                return positions;
            };
            descend(&node.children, &mut positions, &mut pending);
            #[cfg(verus_keep_ghost)]
            proof! {
                let rest = stacks[n].drop_last();
                assert forall|i: int| 0 <= i < rest.len() implies
                    before.contains_key((#[trigger] rest[i]).0) by {
                    assert(stacks[n][i] == rest[i]);
                }
                group(*self, Some(ids[n]), rest, before, positions.entries());
                n = n + 1;
            }
        }
    }
}
