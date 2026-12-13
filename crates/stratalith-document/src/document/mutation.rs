use super::{Document, placement::DocumentError, tree::Staged};
use crate::{Edit, remap::Change};
#[cfg(verus_keep_ghost)]
use crate::{
    cut_width::ordered,
    forest::forest,
    offset::{deletion_log, inserted, insertion_log},
    placement::placement,
    removals::{block_root, subtree_saved},
    structural_width::{self as width, cost, fits},
    wrap::sound,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn node_edit(e: Edit) -> bool {
    e is InsertNode || e is RemoveNode
}

pub(crate) open spec fn member(e: Edit) -> bool {
    node_edit(e) || e is ReplaceNodeText
}

pub(crate) open spec fn ready(s: Staged, room: nat) -> bool {
    sound(s.document) && s.removed_blocks.bounded(s.changes@.len()) && fits(s.document, room)
}

pub(crate) open spec fn advance(next: u64, e: Edit) -> nat {
    match e {
        Edit::InsertNode { id, .. } if id.0 == next => (next as nat) + 1,
        _ => next as nat,
    }
}

pub(crate) open spec fn permitted(a: Document, e: Edit) -> bool {
    let m = a.arena.nodes@;
    match e {
        Edit::InsertNode { id, parent, index, kind } => {
            &&& id.0 < u64::MAX && id.0 <= a.arena.next_id && !m.contains_key(id.0)
            &&& forall|d: Map<u64, nat>| #[trigger] forest(m,d) ==>
                placement(a, d, parent, index, kind).is_ok()
        },
        Edit::RemoveNode(id) => m.contains_key(id.0),
        Edit::ReplaceNodeText { node, .. } =>
            m.contains_key(node.0) && crate::text::field(m[node.0].kind).is_some(),
        _ => false,
    }
}

pub(crate) open spec fn effect(a: Document, b: Document, e: Edit, cs: Seq<Change>, out: Seq<Change>) -> bool {
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    &&& sound(b)
    &&& b.arena.next_id == advance(a.arena.next_id, e)
    &&& cs.len() <= out.len() <= cs.len() + if e is ReplaceNodeText { 2int } else { 1int }
    &&& forall|rest: nat| #[trigger] fits(a, cost(e) + rest) ==> fits(b, rest)
    &&& match e {
        Edit::InsertNode { id, parent, index, kind } => {
            &&& inserted(a, b, id, parent, index, kind)
            &&& forall|d: Map<u64, nat>| #[trigger] forest(n, d) ==> out == insertion_log(n, d, id, cs)
        },
        Edit::RemoveNode(id) => {
            &&& ordered(m, n, id)
            &&& b.blocks@ == if m[id.0].parent.is_none() {
                a.blocks@.remove(a.blocks@.index_of(id))
            } else { a.blocks@ }
            &&& forall|d: Map<u64, nat>| #[trigger] forest(m, d) ==> out == deletion_log(m, d, id, cs)
        },
        Edit::ReplaceNodeText { .. } => {
            let delta = out.skip(cs.len() as int);
            &&& out == cs + delta
            &&& crate::trace::write_result(a, b, e, Some(delta))
            &&& crate::mixed::maps(a, b, delta)
        },
        _ => false,
    }
}

pub(crate) open spec fn changed(a: Staged, b: Staged, e: Edit) -> bool {
    &&& permitted(a.document, e)
    &&& effect(a.document, b.document, e, a.changes@, b.changes@)
    &&& forall|rest: nat| #[trigger] ready(a, cost(e)+rest) ==> ready(b, rest)
    &&& match e {
        Edit::RemoveNode(id) if block_root(a.document.arena.nodes@, id) =>
            subtree_saved(a.document.arena.nodes@, id, a.removed_blocks, b.removed_blocks,
                a.changes@.len() as usize),
        _ => b.removed_blocks == a.removed_blocks,
    }
}
}

impl Document {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires sound(*old(self)), node_edit(edit), fits(*old(self), cost(edit)),
        ensures
            r.is_ok() == permitted(*old(self), edit),
            r.is_ok() ==> effect(*old(self), *final(self), edit, old(changes)@, final(changes)@),
    ))]
    pub(super) fn mutate_node(
        &mut self,
        edit: Edit,
        changes: &mut Vec<Change>,
    ) -> Result<(), DocumentError> {
        #[cfg(verus_keep_ghost)]
        proof! { width::usable(*self, edit, cost(edit)); }
        match edit {
            Edit::InsertNode { id, parent, index, kind } => {
                self.insert_with_changes(id, parent, index, kind, changes)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|rest: nat| #[trigger] fits(*old(self), cost(edit) + rest)
                        implies fits(*self, rest) by {
                        width::inserted(*old(self), *self, id, rest);
                    }
                }
            }
            Edit::RemoveNode(id) => {
                if !self.remove_with_changes(id, changes) {
                    return Err(DocumentError::NodeNotFound(id));
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|rest: nat| #[trigger] fits(*old(self), cost(edit) + rest)
                        implies fits(*self, rest) by {
                        width::removed(*old(self), *self, id, rest);
                    }
                }
            }
            _ => unreachable!("only node insertions and removals enter this handler"),
        }
        Ok(())
    }
}

impl Staged {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires node_edit(edit), ready(self, cost(edit)),
        ensures r.is_ok() == permitted(self.document, edit), r.is_ok() ==> changed(self, r.unwrap(), edit),
    ))]
    pub(super) fn apply_node(mut self, edit: Edit) -> Result<Self, DocumentError> {
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost prior = self;
            width::usable(self.document, edit, cost(edit));
        }
        self.removed_blocks.prepare(&self.document, &edit, &mut self.changes);
        self.document.mutate_node(edit, &mut self.changes)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.removed_blocks.bounded(self.changes@.len()));
            assert forall|rest: nat| #[trigger] ready(prior, cost(edit)+rest)
                implies ready(self, rest) by {
                assert(fits(prior.document, cost(edit)+rest));
            }
        }
        Ok(self)
    }
}
