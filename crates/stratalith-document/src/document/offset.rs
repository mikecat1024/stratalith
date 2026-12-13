use super::{cursor, node::Node, store::Store};
use crate::{Affinity, NodeId, NodeKind, TextBlockPosition};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn hit(
    m: Map<u64, Node<NodeKind>>, block: NodeId, id: NodeId, offset: usize,
) -> bool {
    exists|seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>|
        #[trigger] cursor::before_target(m, block, id, offset, seen, stacks, choices)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        arena.indexed(), arena.nodes@.contains_key(block.0),
        exists|d: Map<u64, nat>| #[trigger] crate::forest::forest(arena.nodes@, d),
        cursor::subtree_width(arena.nodes@, block) <= usize::MAX,
    ensures
        r.is_some() == cursor::lookup(arena.nodes@, block, Some(id)).is_some(),
        r.is_some() ==> hit(arena.nodes@, block, id, r.unwrap().offset),
        r.is_none() ==> exists|seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>|
            #[trigger] cursor::finished(arena.nodes@, block,
                cursor::subtree_width(arena.nodes@, block) as usize, seen, stacks, choices)
            && !seen.contains(id),
        r.is_some() ==> arena.nodes@.contains_key(id.0) && r.unwrap().block == block
            && r.unwrap().affinity == Affinity::Downstream
            && r.unwrap().offset == cursor::lookup(arena.nodes@, block, Some(id)).unwrap()
            && r.unwrap().offset + cursor::node_width(arena.nodes@[id.0].kind)
                <= cursor::subtree_width(arena.nodes@, block)
            && r.unwrap().offset + cursor::subtree_width(arena.nodes@, id)
                <= cursor::subtree_width(arena.nodes@, block),
))]
pub(super) fn position(
    arena: &Store<Node<NodeKind>>,
    block: NodeId,
    id: NodeId,
) -> Option<TextBlockPosition> {
    let (offset, found) = cursor::scan(arena, block, Some(id));
    if found {
        #[cfg(verus_keep_ghost)]
        proof! {
            let m = arena.nodes@;
            let (seen, stacks, choices) = choose|seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>|
                #[trigger] cursor::before_target(m, block, Some(id).unwrap(), offset, seen, stacks, choices);
            assert(cursor::before_target(m, block, id, offset, seen, stacks, choices));
            assert(hit(m, block, id, offset));
        }
        Some(TextBlockPosition { block, offset, affinity: Affinity::Downstream })
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            let m = arena.nodes@;
            let (seen, stacks, choices) = choose|seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>|
                #[trigger] cursor::finished(m, block, offset, seen, stacks, choices)
                && (Some(id).is_some() ==> !seen.contains(Some(id).unwrap()));
            assert(cursor::finished(m, block, cursor::subtree_width(m, block) as usize, seen, stacks, choices));
            assert(!seen.contains(id));
        }
        None
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn measurable(
    m: Map<u64, Node<NodeKind>>, d: Map<u64, nat>, id: NodeId,
) -> bool {
    &&& crate::forest::forest(m, d)
    &&& m.contains_key(id.0) ==> match crate::ancestor::nearest(m, d, id) {
        Some(block) => cursor::subtree_width(m, block) <= usize::MAX,
        None => true,
    }
}

pub(super) open spec fn location(
    m: Map<u64, Node<NodeKind>>, d: Map<u64, nat>, id: NodeId,
) -> Option<TextBlockPosition> {
    if !m.contains_key(id.0) { None } else {
        match crate::ancestor::nearest(m, d, id) {
            None => None,
            Some(block) => match cursor::lookup(m, block, Some(id)) {
                None => None,
                Some(offset) => Some(TextBlockPosition {
                    block, offset: offset as usize, affinity: Affinity::Downstream,
                }),
            },
        }
    }
}
}

// A missing node is an error. A live node outside the cursor walk still
// has editable content in cases such as an image description.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        arena.indexed(),
        exists|d: Map<u64, nat>| #[trigger] measurable(arena.nodes@, d, id),
    ensures
        r.is_ok() == arena.nodes@.contains_key(id.0),
        r.is_err() ==> r.unwrap_err() == id,
        r.is_ok() ==> forall|d: Map<u64, nat>| #[trigger] crate::forest::forest(arena.nodes@, d)
            ==> r.unwrap() == location(arena.nodes@, d, id),
        r.is_ok() && r.unwrap().is_some() ==> r.unwrap().unwrap().offset
            + cursor::node_width(arena.nodes@[id.0].kind) <= usize::MAX,
        r.is_ok() && r.unwrap().is_some() ==> r.unwrap().unwrap().offset
            + cursor::subtree_width(arena.nodes@, id)
                <= cursor::subtree_width(arena.nodes@, r.unwrap().unwrap().block) <= usize::MAX,
))]
pub(super) fn locate(
    arena: &Store<Node<NodeKind>>,
    id: NodeId,
) -> Result<Option<TextBlockPosition>, NodeId> {
    #[cfg(verus_keep_ghost)]
    proof! {
        let d = choose|d: Map<u64, nat>| #[trigger] measurable(arena.nodes@, d, id);
        assert(crate::forest::forest(arena.nodes@, d));
    }
    let Some(node) = arena.get(id) else {
        return Err(id);
    };
    let Some(block) = super::ancestor::nearest_block(arena, node) else {
        return Ok(None);
    };
    Ok(position(arena, block, id))
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn insertion_log(
    m: Map<u64, Node<NodeKind>>, d: Map<u64, nat>, id: NodeId, prior: Seq<crate::remap::Change>,
) -> Seq<crate::remap::Change> {
    let len = cursor::node_width(m[id.0].kind);
    match location(m, d, id) {
        Some(at) if at.block != id && len > 0 => prior.push(crate::remap::Change::Insert {
            block: at.block, offset: at.offset, len: len as usize,
        }),
        _ => prior,
    }
}

pub(super) open spec fn deletion_log(
    m: Map<u64, Node<NodeKind>>, d: Map<u64, nat>, id: NodeId, prior: Seq<crate::remap::Change>,
) -> Seq<crate::remap::Change> {
    let len = cursor::subtree_width(m, id);
    match location(m, d, id) {
        Some(at) if at.block != id && len > 0 => prior.push(crate::remap::Change::Delete {
            block: at.block, start: at.offset, end: (at.offset + len) as usize,
        }),
        _ => prior,
    }
}

}

use crate::{Document, remap::Change};

impl Document {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            self.arena.indexed(), self.arena.nodes@.contains_key(id.0),
            exists|d: Map<u64, nat>| #[trigger] measurable(self.arena.nodes@, d, id),
        ensures
            final(changes)@.take(old(changes)@.len() as int) == old(changes)@,
            old(changes)@.len() <= final(changes)@.len() <= old(changes)@.len() + 1,
            forall|d: Map<u64, nat>| #[trigger] crate::forest::forest(self.arena.nodes@, d)
                ==> final(changes)@ == insertion_log(self.arena.nodes@, d, id, old(changes)@)
                    && match location(self.arena.nodes@, d, id) {
                        Some(at) => at.offset + cursor::node_width(self.arena.nodes@[id.0].kind)
                            <= cursor::subtree_width(self.arena.nodes@, at.block),
                        None => true,
                    },
    ))]
    fn record_inserted_node(&self, id: NodeId, changes: &mut Vec<Change>) {
        if let Ok(Some(at)) = locate(&self.arena, id) {
            if at.block != id {
                let node = self.arena.get(id).expect("located node is live");
                if let Some(leaf) = cursor::from_node(node) {
                    let len = crate::kind::measure(&leaf.kind);
                    if len > 0 {
                        changes.push(Change::Insert { block: at.block, offset: at.offset, len });
                    }
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(changes@.take(old(changes)@.len() as int) =~= old(changes)@); }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).arena.indexed(), crate::forest::roots_match(old(self).arena.nodes@, old(self).blocks@),
            exists|d: Map<u64, nat>| #[trigger] measurable(old(self).arena.nodes@, d, id),
        ensures
            r == old(self).arena.nodes@.contains_key(id.0),
            crate::placement_invariant::valid(old(self).arena.nodes@)
                ==> crate::placement_invariant::valid(final(self).arena.nodes@),
            final(self).arena.indexed(), final(self).arena.next_id == old(self).arena.next_id,
            crate::forest::roots_match(final(self).arena.nodes@, final(self).blocks@),
            exists|d: Map<u64, nat>| #[trigger] crate::forest::forest(final(self).arena.nodes@, d),
            r ==> crate::forest::subtree_cut(old(self).arena.nodes@, final(self).arena.nodes@, id),
            r ==> crate::cut_width::ordered(old(self).arena.nodes@, final(self).arena.nodes@, id),
            r ==> if old(self).arena.nodes@[id.0].parent.is_none() {
                super::prune::unlinked(old(self).blocks@, final(self).blocks@, id)
                    && final(self).blocks@ == old(self).blocks@.remove(old(self).blocks@.index_of(id))
            } else { final(self).blocks@ == old(self).blocks@ },
            r ==> forall|block: NodeId| #[trigger] final(self).arena.nodes@.contains_key(block.0) ==>
                cursor::subtree_width(old(self).arena.nodes@, block)
                    == cursor::subtree_width(final(self).arena.nodes@, block)
                        + if cursor::lookup(old(self).arena.nodes@, block, Some(id)).is_some() {
                            cursor::subtree_width(old(self).arena.nodes@, id)
                        } else { 0nat },
            !r ==> final(self).arena.nodes@ == old(self).arena.nodes@
                && final(self).blocks@ == old(self).blocks@ && final(changes)@ == old(changes)@,
            final(changes)@.take(old(changes)@.len() as int) == old(changes)@,
            old(changes)@.len() <= final(changes)@.len() <= old(changes)@.len() + 1,
            forall|d: Map<u64, nat>| #[trigger] crate::forest::forest(old(self).arena.nodes@, d)
                ==> final(changes)@ == deletion_log(old(self).arena.nodes@, d, id, old(changes)@)
                    && match location(old(self).arena.nodes@, d, id) {
                        Some(at) => at.offset + cursor::subtree_width(old(self).arena.nodes@, id)
                            <= cursor::subtree_width(old(self).arena.nodes@, at.block) <= usize::MAX,
                        None => true,
                    },
    ))]
    pub(super) fn remove_with_changes(&mut self, id: NodeId, changes: &mut Vec<Change>) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! {
            let d = choose|d: Map<u64, nat>| #[trigger] measurable(self.arena.nodes@, d, id);
            assert(measurable(self.arena.nodes@, d, id));
            assert(crate::forest::forest(self.arena.nodes@, d));
        }
        if let Ok(Some(at)) = locate(&self.arena, id) {
            if at.block != id {
                let len = cursor::length(&self.arena, id);
                if len > 0 {
                    changes.push(Change::Delete {
                        block: at.block,
                        start: at.offset,
                        end: at.offset + len,
                    });
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(changes@.take(old(changes)@.len() as int) =~= old(changes)@); }
        let removed = super::prune::remove_subtree(&mut self.arena, &mut self.blocks, id);
        #[cfg(verus_keep_ghost)]
        proof! {
            if removed {
                let m = old(self).arena.nodes@;
                let n = self.arena.nodes@;
                let d = choose|d: Map<u64, nat>| #[trigger] measurable(m, d, id);
                let e = choose|e: Map<u64, nat>| #[trigger] crate::forest::forest(n, e);
                if m[id.0].parent.is_none() {
                    let roots = old(self).blocks@;
                    let i = choose|i: int| 0 <= i < roots.len() && roots[i] == id
                        && self.blocks@ == #[trigger] roots.remove(i);
                    assert(roots.index_of(id) == i);
                }
                if crate::placement_invariant::valid(m) {
                    assert(crate::placement_invariant::retained(n, m));
                    crate::placement_invariant::after_removal(m, n, d);
                }
                assert(crate::cut_width::ordered(m, n, id));
                assert forall|block: NodeId| #[trigger] n.contains_key(block.0) implies
                    cursor::subtree_width(m, block) == cursor::subtree_width(n, block)
                        + if cursor::lookup(m, block, Some(id)).is_some() {
                            cursor::subtree_width(m, id)
                        } else { 0nat } by {
                    crate::cut_width::after_cut(m, n, d, e, block, id);
                }
            }
        }
        removed
    }
}

#[cfg(verus_keep_ghost)]
use crate::forest::{forest, roots_match, preserve_child, preserve_root};

use super::placement::DocumentError;

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn inserted(
    a: Document, b: Document, id: NodeId, parent: Option<NodeId>, index: usize, kind: NodeKind,
) -> bool {
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    let added = m.insert(id.0, n[id.0]);
    &&& id.0 < u64::MAX && id.0 <= a.arena.next_id && !m.contains_key(id.0)
    &&& b.arena.next_id == if id.0 == a.arena.next_id {
        a.arena.next_id + 1
    } else { a.arena.next_id as int }
    &&& n.dom() == m.dom().insert(id.0)
    &&& n[id.0].id == id && n[id.0].parent == parent && n[id.0].kind == kind
    &&& n[id.0].children@.len() == 0
    &&& cursor::subtree_width(n, id) == cursor::node_width(kind)
    &&& crate::cut_width::ordered(n, m, id)
    &&& crate::placement_invariant::retained(m, n)
    &&& forall|k: u64| #[trigger] m.contains_key(k) && parent != Some(NodeId(k)) ==> n[k] == m[k]
    &&& crate::order::order(b) == crate::order::insert(crate::order::order(a), parent, index as int, id)
    &&& match parent {
        None => {
            &&& index <= a.blocks@.len()
            &&& n == added && b.blocks@ == a.blocks@.insert(index as int, id)
        },
        Some(p) => {
            &&& m.contains_key(p.0) && index <= m[p.0].children@.len()
            &&& n == added.insert(p.0, n[p.0]) && b.blocks@ == a.blocks@
            &&& n[p.0].id == m[p.0].id
            &&& n[p.0].children@ == m[p.0].children@.insert(index as int, id)
        },
    }
}
}

impl Document {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            old(self).arena.indexed(),
            roots_match(old(self).arena.nodes@, old(self).blocks@),
            exists|d: Map<u64, nat>| #[trigger] forest(old(self).arena.nodes@, d),
            cursor::node_width(kind) <= usize::MAX,
            forall|d: Map<u64, nat>| #[trigger] forest(old(self).arena.nodes@, d) ==>
                match parent {
                    Some(p) => old(self).arena.nodes@.contains_key(p.0) ==>
                        match crate::ancestor::nearest(old(self).arena.nodes@, d, p) {
                            Some(b) => cursor::subtree_width(old(self).arena.nodes@, b)
                                + cursor::node_width(kind) <= usize::MAX,
                            None => true,
                        },
                    None => true,
                },
        ensures
            forall|d: Map<u64, nat>| #[trigger] forest(old(self).arena.nodes@, d) ==>
                r == match super::placement::placement(*old(self), d, parent, index, kind) {
                    Err(err) => Err(err),
                    Ok(()) => if id.0 < u64::MAX && id.0 <= old(self).arena.next_id
                        && !old(self).arena.nodes@.contains_key(id.0) {
                        Ok(())
                    } else { Err(DocumentError::NodeUnavailable(id)) },
                },
            crate::placement_invariant::valid(old(self).arena.nodes@)
                ==> crate::placement_invariant::valid(final(self).arena.nodes@),
            final(self).arena.indexed(), roots_match(final(self).arena.nodes@, final(self).blocks@),
            exists|d: Map<u64, nat>| #[trigger] forest(final(self).arena.nodes@, d),
            r.is_err() ==> final(self).arena.nodes@ == old(self).arena.nodes@
                && final(self).arena.next_id == old(self).arena.next_id
                && final(self).blocks@ == old(self).blocks@
                && crate::order::order(*final(self)) == crate::order::order(*old(self))
                && *final(changes) == *old(changes),
            r.is_ok() ==> inserted(*old(self), *final(self), id, parent, index, kind),
            final(changes)@.len() > old(changes)@.len() ==> match final(changes)@.last() {
                Change::Insert { block, offset, len } =>
                    old(self).arena.nodes@.contains_key(block.0) && len > 0
                    && offset <= cursor::subtree_width(old(self).arena.nodes@, block)
                    && cursor::subtree_width(final(self).arena.nodes@, block)
                        == cursor::subtree_width(old(self).arena.nodes@, block) + len,
                _ => false,
            },
            r.is_ok() ==> final(self).arena.nodes@.contains_key(id.0)
                && final(self).arena.nodes@[id.0].kind == kind
                && final(self).arena.nodes@[id.0].parent == parent
                && final(self).arena.nodes@[id.0].children@.len() == 0,
            r.is_ok() ==> forall|b: NodeId| #[trigger] old(self).arena.nodes@.contains_key(b.0) ==>
                cursor::subtree_width(final(self).arena.nodes@, b)
                    == cursor::subtree_width(old(self).arena.nodes@, b)
                        + if cursor::lookup(final(self).arena.nodes@, b, Some(id)).is_some() {
                            cursor::node_width(kind)
                        } else { 0nat },
            final(changes)@.take(old(changes)@.len() as int) == old(changes)@,
            old(changes)@.len() <= final(changes)@.len() <= old(changes)@.len() + 1,
            r.is_ok() ==> forall|d: Map<u64, nat>| #[trigger] forest(final(self).arena.nodes@, d)
                ==> final(changes)@ == insertion_log(final(self).arena.nodes@, d, id, old(changes)@),
    ))]
    pub(super) fn insert_with_changes(
        &mut self,
        id: NodeId,
        parent: Option<NodeId>,
        index: usize,
        kind: NodeKind,
        changes: &mut Vec<Change>,
    ) -> Result<(), DocumentError> {
        #[cfg(verus_keep_ghost)]
        proof! { assert(changes@.take(changes@.len() as int) =~= changes@); }
        self.validate_node_placement(parent, index, &kind)?;
        if id.0 == u64::MAX {
            return Err(DocumentError::NodeUnavailable(id));
        }
        if !self.arena.insert_with_supplied_id(&mut self.blocks, id, parent, index, kind) {
            #[cfg(verus_keep_ghost)]
            proof! { assert(crate::order::order(*self) =~= crate::order::order(*old(self))); }
            return Err(DocumentError::NodeUnavailable(id));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let m = old(self).arena.nodes@;
            let n = self.arena.nodes@;
            let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
            let e = d.insert(id.0, match parent { None => 0, Some(p) => d[p.0] + 1 });
            match parent {
                None => preserve_root(m, n, d, old(self).blocks@, index as int, id),
                Some(p) => preserve_child(m, n, d, old(self).blocks@, p, index as int, id),
            }
            assert(n.dom() =~= m.dom().insert(id.0));
            let expected = crate::order::insert(crate::order::order(*old(self)), parent, index as int, id);
            assert forall|p: Option<NodeId>| #[trigger] crate::order::order(*self)[p] == expected[p] by {
                if let Some(x) = p {
                    if x == id { assert(n[x.0].children@ =~= Seq::<NodeId>::empty()); }
                }
            }
            assert(crate::order::order(*self) =~= expected);
            assert(crate::placement_invariant::retained(m, n));
            if crate::placement_invariant::valid(m) {
                crate::placement_invariant::after_insertion(*old(self), n, d, id, index);
            }
            crate::cut_width::reverse_insert(m, n, d, e, id, index as int);
            assert(inserted(*old(self), *self, id, parent, index, kind));
            if let Some(b) = crate::ancestor::nearest(n, e, id) {
                crate::cut_width::ancestor_rank(n, e, id, b);
                if b != id {
                    let p = parent.unwrap();
                    assert(m.contains_key(b.0));
                    assert(crate::ancestor::nearest(n, e, p) == Some(b));
                    assert forall|k: u64| #[trigger] m.contains_key(k) implies n[k].parent == m[k].parent by {}
                    crate::cut_width::same_ancestor(m, n, d, e, id, p);
                }
                assert(cursor::subtree_width(n, b) <= usize::MAX);
            }
            assert(measurable(n, e, id));
        }
        self.record_inserted_node(id, changes);
        #[cfg(verus_keep_ghost)]
        proof! {
            let n = self.arena.nodes@;
            let e = choose|e: Map<u64, nat>| #[trigger] forest(n, e);
            assert(changes@ == insertion_log(n, e, id, old(changes)@));
            if let Some(b) = crate::ancestor::nearest(n, e, id) {
                crate::cut_width::ancestor_rank(n, e, id, b);
                if b != id { assert(old(self).arena.nodes@.contains_key(b.0)); }
            }
        }
        Ok(())
    }
}
