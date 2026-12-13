//! Plan one structural refresh against the original document. A retained
//! child always has a retained parent, so cutting a subtree cannot remove
//! an entry that the planner intended to leave in place.
use super::{Document, Edit, NodeId, NodeKind, PositionError, sibling_counts::Counts};
#[cfg(verus_keep_ghost)]
use crate::{
    cut_coverage::{closed, extended}, cuts::removals, node_map::NodeIdMap,
    relocate::siblings, sibling_positions::indexed, visible_after::kept, wrap::sound,
};
#[cfg(not(verus_keep_ghost))]
use stratalith_document::NodeIdMap;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::cmp::PartialEqSpec};

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) struct Diff {
    original: NodeIdMap<usize>,
    retained: NodeIdMap<()>,
    positions: Counts,
    insertions: Vec<Edit>,
}

#[cfg(verus_keep_ghost)]
verus! {
impl Diff {
    pub(crate) closed spec fn keep(&self) -> Map<u64, ()> { self.retained.entries() }

    pub(crate) closed spec fn added(&self) -> Seq<Edit> { self.insertions@ }

    pub(crate) closed spec fn at(&self, p: Option<NodeId>) -> (usize, usize) {
        self.positions.at(p)
    }

    pub(crate) closed spec fn valid(&self, doc: Document) -> bool {
        &&& sound(doc) && self.original.valid() && indexed(doc, self.original.entries())
        &&& self.positions.valid() && self.retained.valid() && closed(doc, self.keep())
        &&& forall|i: int| 0 <= i < self.added().len() ==> (#[trigger] self.added()[i] is InsertNode)
    }

    pub(crate) open spec fn empty(&self) -> bool {
        &&& self.keep() == Map::empty() && self.added() == seq![]
        &&& forall|p| #[trigger] self.at(p) == (0, 0)
    }

    pub(crate) open spec fn reusable(
        &self, doc: Document, id: NodeId, parent: Option<NodeId>, kind: NodeKind,
    ) -> bool {
        let m = doc.arena.nodes@;
        &&& parent.is_none() || self.keep().contains_key(parent.unwrap().0)
        &&& m.contains_key(id.0) && m[id.0].parent == parent
        &&& m[id.0].kind.eq_spec(&kind)
        &&& siblings(m, doc.blocks@, parent).index_of(id) >= self.at(parent).1
    }

    pub(crate) open spec fn advanced(
        &self, next: Self, doc: Document, id: NodeId, p: Option<NodeId>, kind: NodeKind,
    ) -> bool {
        let (index, min) = self.at(p);
        &&& next.at(p).0 == index + 1
        &&& forall|q| q != p ==> #[trigger] next.at(q) == self.at(q)
        &&& if self.reusable(doc, id, p, kind) {
            &&& next.keep() == self.keep().insert(id.0, ())
            &&& next.added() == self.added()
            &&& next.at(p).1 == siblings(doc.arena.nodes@, doc.blocks@, p).index_of(id) + 1
        } else {
            &&& next.keep() == self.keep()
            &&& next.added() == self.added().push(Edit::InsertNode { id, parent: p, index, kind })
            &&& next.at(p).1 == min
        }
    }

    pub(crate) open spec fn completed(&self, doc: Document, edits: Seq<Edit>) -> bool {
        &&& closed(doc, self.keep())
        &&& forall|i: int| 0 <= i < self.added().len() ==> (#[trigger] self.added()[i] is InsertNode)
        &&& exists|xs: Seq<Edit>| #[trigger] removals(doc, self.keep(), xs)
            && edits == xs + self.added()
        &&& forall|id: NodeId| #[trigger] kept(doc, edits, id) == self.keep().contains_key(id.0)
    }
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl Diff {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires sound(*doc),
        ensures r.valid(*doc), r.empty(),
    ))]
    pub(super) fn new(doc: &Document) -> Self {
        Self {
            original: doc.sibling_indices(),
            retained: NodeIdMap::new(),
            positions: Counts::new(),
            insertions: Vec::new(),
        }
    }

    // An unchanged sibling can stay if it follows the last one we kept.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(*doc), min == self.at(parent).1,
        ensures r.is_some() == self.reusable(*doc, id, parent, *kind),
            r.is_some() ==> r.unwrap() < usize::MAX &&
                r.unwrap() == siblings(doc.arena.nodes@, doc.blocks@, parent).index_of(id),
    ))]
    fn reusable_index(
        &self,
        doc: &Document,
        id: NodeId,
        parent: Option<NodeId>,
        kind: &NodeKind,
        min: usize,
    ) -> Option<usize> {
        if let Some(p) = parent {
            self.retained.get(p)?;
        }
        let node = doc.node(id)?;
        if node.parent() != parent || node.kind() != kind {
            return None;
        }
        let index = *self.original.get(id)?;
        if index >= min { Some(index) } else { None }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(*doc),
        ensures final(self).valid(*doc),
            r.is_ok() == (old(self).at(parent).0 < usize::MAX),
            r.is_err() ==> *final(self) == *old(self) && r == Err(PositionError::UnrepresentableDocument),
            r.is_ok() ==> old(self).advanced(*final(self), *doc, id, parent, kind),
    ))]
    pub(super) fn visit(
        &mut self,
        doc: &Document,
        id: NodeId,
        parent: Option<NodeId>,
        kind: NodeKind,
    ) -> Result<(), PositionError> {
        let (index, min) = self.positions.read(parent);
        let old = self.reusable_index(doc, id, parent, &kind, min);
        let next_min = match old {
            Some(i) => i + 1,
            None => min,
        };
        self.positions.advance(parent, index, next_min)?;
        if old.is_some() {
            self.retained.insert(id, ());
        } else {
            self.insertions.push(Edit::InsertNode { id, parent, index, kind });
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(*doc),
        ensures self.completed(*doc, r@),
    ))]
    pub(super) fn finish(mut self, doc: &Document) -> Vec<Edit> {
        let mut edits = doc.removals_except(&self.retained);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i: int| 0 <= i < self.added().len() implies
                !(#[trigger] self.added()[i] is RemoveNode) by {
                assert(self.added()[i] is InsertNode);
            }
            extended(*doc, self.keep(), edits@, self.added());
        }
        edits.append(&mut self.insertions);
        edits
    }
}
