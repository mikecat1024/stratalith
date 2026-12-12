use super::{NodeArena, NodeId};

/// The block and inline tree shared by editor commands, renderers, and serializers.
///
/// For nested output such as HTML, follow [`Self::blocks()`] and `Node::children()`
/// to preserve containment. For a search such as collecting every heading,
/// [`Self::walk`] visits the entire tree in reading order, parent before child.
///
/// ```
/// use stratalith_document::builder::{document, paragraph, strong, text};
///
/// let (mut bold, mut content) = (None, None);
///
/// let doc = document([paragraph([
///     strong([text("Hello").capture(&mut content)]).capture(&mut bold),
/// ])]).unwrap();
///
/// assert_eq!(doc.node(bold.unwrap()).unwrap().children(), &[content.unwrap()]);
/// assert_eq!(doc.walk().count(), 3);
/// ```
///
/// Parent-child relationships cannot be changed through a borrowed node:
///
/// ```compile_fail
/// use stratalith_document::builder::{document, paragraph};
/// let doc = document([paragraph([])]).unwrap();
/// let id = doc.blocks()[0];
/// doc.node(id).unwrap().children.push(id);
/// ```
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Clone)]
pub struct Document {
    pub(super) blocks: Vec<NodeId>,
    pub(super) arena: NodeArena,
}

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.blocks@.len() == 0, r.arena.indexed(), r.arena.next_id == 0,
        r.arena.nodes@ == Map::empty(),
        crate::forest::forest(r.arena.nodes@, Map::empty()),
        crate::forest::roots_match(r.arena.nodes@, r.blocks@),
        crate::placement_invariant::valid(r.arena.nodes@),
))]
pub(super) fn empty() -> Document {
    Document {
        blocks: Vec::new(),
        arena: super::store::empty(),
    }
}

#[cfg(verus_keep_ghost)]
use crate::{forest::{children, edge, forest, roots_match}, wrap::sound, wrapping};

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn same_nodes(a: Document, b: Document) -> bool {
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    &&& m.dom() == n.dom()
    &&& forall|k: u64| #[trigger] n.contains_key(k) ==> {
        &&& n[k].id == m[k].id
        &&& n[k].parent == m[k].parent
        &&& n[k].kind == m[k].kind
        &&& n[k].children@ == m[k].children@
    }
}

proof fn copy_structure(a: Document, b: Document)
    requires sound(a), b.arena.indexed(), same_nodes(a, b), a.blocks@ == b.blocks@,
    ensures sound(b), wrapping::unchanged(a.arena.nodes@, b.arena.nodes@),
{
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    assert forall|p: u64| #[trigger] children(n, p) == children(m, p) by {
        if m.contains_key(p) { assert(n.contains_key(p)); }
    }
    assert forall|p: u64, c: NodeId| #[trigger] edge(n, p, c, d) by {
        assert(edge(m, p, c, d));
        if m.contains_key(c.0) { assert(n.contains_key(c.0)); }
    }
    assert(forest(n, d));
    assert forall|id: NodeId| #[trigger] b.blocks@.contains(id) ==
        (n.contains_key(id.0) && n[id.0].parent.is_none()) by {
        assert(a.blocks@.contains(id) == (m.contains_key(id.0) && m[id.0].parent.is_none()));
    }
    assert(roots_match(n, b.blocks@));
    crate::placement_invariant::after_removal(m, n, d);
    assert forall|k: u64| #[trigger] m.contains_key(k) && wrapping::content(m[k].kind) implies
        n.contains_key(k) && n[k].kind == m[k].kind && n[k].children@ == m[k].children@ by {
        assert(n.contains_key(k));
    }
}
}

impl Document {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires sound(*self),
        ensures sound(r), r.blocks@ == self.blocks@, same_nodes(*self, r),
            r.arena.next_id == self.arena.next_id,
            forall|p: crate::TextBlockPosition| #[trigger] wrapping::in_bounds(*self, p)
                ==> wrapping::in_bounds(r, p),
    ))]
    fn staged_copy(&self) -> Self {
        let copy = self.clone();
        #[cfg(verus_keep_ghost)]
        proof! {
            let m = self.arena.nodes@;
            let n = copy.arena.nodes@;
            assert(vstd::pervasive::obeys_clone_eq::<u64>());
            assert(n.dom() == m.dom());
            assert forall|k: u64| #[trigger] n.contains_key(k) implies {
                &&& n[k].id == m[k].id
                &&& n[k].parent == m[k].parent
                &&& n[k].kind == m[k].kind
                &&& n[k].children@ == m[k].children@
            } by {
                assert(cloned(m[k], n[k]));
            }
            copy_structure(*self, copy);
            wrapping::preserve_positions(*self, copy);
        }
        copy
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) struct Staged {
    pub(crate) document: Document,
    pub(crate) changes: Vec<crate::remap::Change>,
    pub(crate) removed_blocks: super::removals::Pending,
}

impl Document {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires sound(*self),
        ensures
            sound(r.document), same_nodes(*self, r.document),
            r.document.blocks@ == self.blocks@, r.document.arena.next_id == self.arena.next_id,
            r.changes@.len() == 0, r.removed_blocks.bounded(0),
            r.removed_blocks.snapshots@.len() == 0,
            forall|p: crate::TextBlockPosition| #[trigger] wrapping::in_bounds(*self, p)
                ==> wrapping::in_bounds(r.document, p),
    ))]
    pub(crate) fn begin_stage(&self) -> Staged {
        Staged {
            document: self.staged_copy(),
            changes: Vec::new(),
            removed_blocks: super::removals::empty(),
        }
    }
}

impl Staged {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.removed_blocks.valid(), roots_match(self.document.arena.nodes@, self.document.blocks@),
            self.removed_blocks.snapshots@.len() > 0 ==> super::removals::readable(self.document.arena),
        ensures r.0 == self.document,
            super::removals::finalized(self.document, self.removed_blocks, self.changes@, r.1@),
    ))]
    pub(crate) fn finish(mut self) -> (Document, Vec<crate::remap::Change>) {
        self.removed_blocks.finalize(&mut self.changes, &self.document);
        (self.document, self.changes)
    }
}
