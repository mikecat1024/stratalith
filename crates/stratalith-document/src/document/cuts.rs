use super::{Document, node_map::NodeIdMap, walk};
use crate::Edit;
#[cfg(verus_keep_ghost)]
use crate::{NodeId, preorder::{complete, preorder}, wrap::sound};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn cut(doc: Document, keep: Map<u64, ()>, x: NodeId) -> bool {
    let m = doc.arena.nodes@;
    &&& m.contains_key(x.0) && !keep.contains_key(x.0)
    &&& match m[x.0].parent {
        None => true,
        Some(p) => keep.contains_key(p.0),
    }
}

pub(crate) open spec fn selected(
    doc: Document, keep: Map<u64, ()>, ids: Seq<NodeId>,
) -> Seq<Edit> {
    ids.filter(|x: NodeId| cut(doc, keep, x)).map_values(|x: NodeId| Edit::RemoveNode(x))
}

pub(crate) open spec fn removals(doc: Document, keep: Map<u64, ()>, xs: Seq<Edit>) -> bool {
    &&& xs.no_duplicates()
    &&& forall|i: int| 0 <= i < xs.len() ==>
        (#[trigger] xs[i] matches Edit::RemoveNode(x) && cut(doc, keep, x))
    &&& forall|x: NodeId| #[trigger] xs.contains(Edit::RemoveNode(x)) == cut(doc, keep, x)
    &&& exists|ids: Seq<NodeId>, stacks: Seq<Seq<NodeId>>|
        #[trigger] preorder(doc, ids, stacks) && xs == selected(doc, keep, ids)
}

impl Document {
    pub open(crate) spec fn can_plan_removals(&self) -> bool {
        sound(*self)
    }

    pub open(crate) spec fn planned_removals(&self, retained: &NodeIdMap<()>, xs: Seq<Edit>) -> bool {
        removals(*self, retained.entries(), xs)
    }
}

spec fn collected(doc: Document, keep: Map<u64, ()>, seen: Seq<NodeId>, xs: Seq<Edit>) -> bool {
    &&& xs == selected(doc, keep, seen)
    &&& xs.no_duplicates()
    &&& forall|i: int| 0 <= i < xs.len() ==>
        (#[trigger] xs[i] matches Edit::RemoveNode(x) && cut(doc, keep, x))
    &&& forall|x: NodeId| #[trigger] xs.contains(Edit::RemoveNode(x))
        == (seen.contains(x) && cut(doc, keep, x))
}

proof fn pushed<T>(xs: Seq<T>, x: T)
    ensures forall|y: T| #[trigger] xs.push(x).contains(y) == (xs.contains(y) || x == y),
{
    xs.lemma_push_to_set_commute(x);
    assert forall|y: T| #[trigger] xs.push(x).contains(y) == (xs.contains(y) || x == y) by {
        assert(xs.push(x).to_set().contains(y) == (xs.to_set().contains(y) || x == y));
    }
}

proof fn extend(doc: Document, keep: Map<u64, ()>, seen: Seq<NodeId>, xs: Seq<Edit>, id: NodeId)
    requires collected(doc, keep, seen, xs), !seen.contains(id),
    ensures collected(doc, keep, seen.push(id),
        if cut(doc, keep, id) { xs.push(Edit::RemoveNode(id)) } else { xs }),
{
    let test = |x: NodeId| cut(doc, keep, x);
    seen.lemma_filter_push(id, test);
    pushed(seen, id);
    if cut(doc, keep, id) {
        let next = xs.push(Edit::RemoveNode(id));
        assert(selected(doc, keep, seen.push(id)) =~= next);
        assert(!xs.contains(Edit::RemoveNode(id)));
        pushed(xs, Edit::RemoveNode(id));
        assert forall|i: int| 0 <= i < next.len() implies
            (#[trigger] next[i] matches Edit::RemoveNode(x) && cut(doc, keep, x)) by {
            if i < xs.len() { assert(next[i] == xs[i]); }
        }
    }
}

proof fn finish(
    doc: Document, keep: Map<u64, ()>, ids: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, xs: Seq<Edit>,
)
    requires preorder(doc, ids, stacks), collected(doc, keep, ids, xs),
    ensures removals(doc, keep, xs),
{
    assert forall|x: NodeId| #[trigger] xs.contains(Edit::RemoveNode(x)) == cut(doc, keep, x) by {
        if cut(doc, keep, x) {
            assert(doc.arena.nodes@.contains_key(x.0));
            assert(ids.contains(x));
        }
    }
}
}

impl Document {
    /// Returns subtree removals in document order for each unretained root
    /// or unretained child of a retained node.
    ///
    /// Removing a subtree also removes its retained descendants. Include
    /// every ancestor of a node you want to keep in place.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.can_plan_removals(), retained.valid(),
        ensures self.planned_removals(retained, r@),
    ))]
    pub fn removals_except(&self, retained: &NodeIdMap<()>) -> Vec<Edit> {
        let mut edits = Vec::new();
        let mut pending = Vec::new();
        walk::descend(&mut pending, &self.blocks);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            complete(*self);
            let ghost (ids, stacks) = choose|ids: Seq<NodeId>, stacks: Seq<Seq<NodeId>>|
                #[trigger] preorder(*self, ids, stacks);
            let ghost mut n = 0int;
            assert(pending@ =~= self.blocks@.reverse());
            assert(ids.take(0) =~= seq![]);
            assert(selected(*self, retained.entries(), ids.take(0)) =~= seq![]);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                sound(*self), retained.valid(), preorder(*self, ids, stacks),
                0 <= n <= ids.len(), pending@ == stacks[n],
                collected(*self, retained.entries(), ids.take(n), edits@),
            decreases ids.len() - n,
        ))]
        while !pending.is_empty() {
            #[cfg(verus_keep_ghost)]
            proof! {
                if n == ids.len() { assert(stacks[n] == stacks.last()); }
                assert(stacks[n].last() == ids[n]);
                assert(ids.contains(ids[n]));
                assert(self.arena.nodes@.contains_key(ids[n].0));
            }
            let node = walk::pop_live(&self.arena, &mut pending).expect("linked document node");
            let id = node.id;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(id == ids[n]);
                if ids.take(n).contains(id) {
                    let j = ids.take(n).index_of(id);
                    assert(ids[j] == ids[n]);
                }
                extend(*self, retained.entries(), ids.take(n), edits@, id);
                ids.lemma_take_succ_push(n);
            }
            let remove = retained.get(id).is_none() && match node.parent {
                None => true,
                Some(parent) => retained.get(parent).is_some(),
            };
            if remove {
                edits.push(Edit::RemoveNode(id));
            }
            walk::descend(&mut pending, &node.children);
            #[cfg(verus_keep_ghost)]
            proof! { n = n + 1; }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(n == ids.len());
            assert(ids.take(n) =~= ids);
            finish(*self, retained.entries(), ids, stacks, edits@);
        }
        edits
    }
}
