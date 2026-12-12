use super::arena::{Document, NodeArena, NodeId};
use super::insert::DocumentError;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
// Consume pending subtrees from the back. None indicates a dangling edge,
// a repeat visit, or more visits than live nodes.
spec fn pending(a: NodeArena, stack: Seq<NodeId>, fuel: int) -> Option<Set<NodeId>>
    decreases fuel
{
    if stack.len() == 0 { Some(Set::empty()) }
    else if fuel <= 0 { None }
    else {
        let id = stack.last();
        match a.lookup(id) {
            None => None,
            Some(n) => match pending(a, stack.drop_last() + n.children@, fuel - 1) {
                Some(tail) if !tail.contains(id) => Some(tail.insert(id)),
                _ => None,
            },
        }
    }
}

spec fn plan(a: NodeArena, id: NodeId) -> Option<Set<NodeId>> {
    pending(a, seq![id], a.count() as int)
}

spec fn remaining(a: NodeArena, stack: Seq<NodeId>, fuel: int, k: NodeId) -> bool {
    pending(a, stack, fuel).unwrap().contains(k)
}

spec fn live_after(a: NodeArena, b: NodeArena, id: NodeId) -> bool {
    &&& a.free_valid() ==> b.free_valid()
    &&& forall|k: NodeId| #[trigger] b.lookup(k) ==
        if plan(a,id).unwrap().contains(k) { None } else { a.lookup(k) }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires plan(*old(a), id).is_some(),
    ensures live_after(*old(a), *final(a), id),
))]
fn erase(a: &mut NodeArena, id: NodeId) {
    let mut stack = vec![id];
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            old(a).free_valid() ==> a.free_valid(),
            plan(*old(a), id).is_some(),
            pending(*old(a), stack@, a.count() as int).is_some(),
            forall|k: NodeId| #[trigger] remaining(*old(a), stack@, a.count() as int, k) ==>
                plan(*old(a), id).unwrap().contains(k),
            forall|k: NodeId| #[trigger] a.lookup(k) ==
                if plan(*old(a),id).unwrap().contains(k) && !remaining(*old(a), stack@, a.count() as int, k)
                { None } else { old(a).lookup(k) },
        decreases a.count(),
    ))]
    while !stack.is_empty() {
        #[cfg(verus_keep_ghost)]
        #[verifier::spec]
        let prior: (Seq<NodeId>, int);
        #[cfg(verus_keep_ghost)]
        proof! { prior = (stack@, a.count() as int); }
        let next = stack.pop().unwrap();
        let mut node = a.remove(next).expect("linked nodes exist in the arena");
        stack.append(&mut node.children);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k: NodeId| #[trigger] remaining(*old(a), stack@, a.count() as int, k) implies
                plan(*old(a), id).unwrap().contains(k) by {
                assert(remaining(*old(a), prior.0, prior.1, k));
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires old(ids)@.contains(id),
    ensures exists|i: int| 0 <= i < old(ids).len() && #[trigger] old(ids)@[i] == id && final(ids)@ == old(ids)@.remove(i),
))]
fn unlink(ids: &mut Vec<NodeId>, id: NodeId) {
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ids@ == old(ids)@, ids@.contains(id),
            i <= ids.len(),
            forall|j: int| 0 <= j < i ==> ids@[j] != id,
        decreases ids.len() - i,
    ))]
    while i < ids.len() {
        if ids[i] == id {
            ids.remove(i);
            return;
        }
        i += 1;
    }
    unreachable!("node belongs to its sibling list")
}

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn removable(d: Document, id: NodeId) -> bool {
    let a = d.arena;
    a.lookup(id).is_some() ==> {
        &&& plan(a, id).is_some()
        &&& match a.lookup(id).unwrap().parent {
            None => d.blocks@.contains(id),
            Some(p) => a.lookup(p).is_some() && !plan(a,id).unwrap().contains(p)
                && a.lookup(p).unwrap().children@.contains(id),
        }
    }
}

spec fn without(xs: Seq<NodeId>, ys: Seq<NodeId>, id: NodeId) -> bool {
    exists|i: int| 0 <= i < xs.len() && #[trigger] xs[i] == id && ys == xs.remove(i)
}

pub closed spec fn result(d: Document, t: Document, id: NodeId, r: Result<(), DocumentError>) -> bool {
    let a = d.arena;
    let b = t.arena;
    match a.lookup(id) {
        None => t == d && r == Err(DocumentError::NodeNotFound(id)),
        Some(node) => {
            &&& r.is_ok()
            &&& b.lookup(id).is_none()
            &&& a.free_valid() ==> b.free_valid()
            &&& forall|k: NodeId| Some(k) != node.parent ==>
                #[trigger] b.lookup(k) == if plan(a,id).unwrap().contains(k) { None } else { a.lookup(k) }
            &&& match node.parent {
                None => without(d.blocks@, t.blocks@, id),
                Some(p) => {
                    let orig = a.lookup(p).unwrap();
                    let new = b.lookup(p).unwrap();
                    &&& t.blocks@ == d.blocks@
                    &&& b.lookup(p).is_some()
                    &&& orig.id == new.id && orig.kind == new.kind && orig.parent == new.parent
                    &&& without(orig.children@, new.children@, id)
                }
            }
        },
    }
}
}

impl Document {
    /// Removes a node and all its descendants, without reusing their IDs.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires removable(*old(self), id),
        ensures result(*old(self), *final(self), id, r),
    ))]
    pub fn remove_node(&mut self, id: NodeId) -> Result<(), DocumentError> {
        let parent = self
            .arena
            .get(id)
            .ok_or(DocumentError::NodeNotFound(id))?
            .parent;
        erase(&mut self.arena, id);
        match parent {
            Some(parent) => {
                #[cfg(verus_keep_ghost)]
                #[verifier::spec]
                let erased: NodeArena;
                #[cfg(verus_keep_ghost)]
                proof! { erased = self.arena; }
                let node = self.arena.get_mut(parent).expect("parent exists");
                unlink(&mut node.children, id);
                #[cfg(verus_keep_ghost)]
                proof! { if erased.free_valid() { erased.same_chain(self.arena); } }
            }
            None => unlink(&mut self.blocks, id),
        }
        Ok(())
    }
}
