use super::arena::{Document, NodeId};
use crate::{BlockKind, InlineKind, NodeKind};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DocumentError {
    InvalidIndex { index: usize, len: usize },
    NodeNotFound(NodeId),
    CannotHaveChildren(NodeId),
    InvalidChild { parent: NodeId },
    ListItemNeedsList,
}

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn space(d: Document) -> bool {
    d.arena.can_insert()
}

spec fn fresh(d: Document, t: Document, id: NodeId, parent: Option<NodeId>, kind: NodeKind) -> bool {
    &&& d.arena.free_valid() ==> t.arena.free_valid()
    &&& d.arena.lookup(id).is_none()
    &&& t.arena.lookup(id).is_some()
    &&& t.arena.lookup(id).unwrap().id == id
    &&& t.arena.lookup(id).unwrap().kind == kind
    &&& t.arena.lookup(id).unwrap().parent == parent
    &&& t.arena.lookup(id).unwrap().children@.len() == 0
    &&& t.arena.count() == d.arena.count() + 1
    &&& forall|k: NodeId| k != id && Some(k) != parent ==>
        #[trigger] t.arena.lookup(k) == d.arena.lookup(k)
}

pub closed spec fn root_result(d: Document, t: Document, index: usize, kind: BlockKind, r: Result<NodeId, DocumentError>) -> bool {
    if index > d.blocks.len() {
        t == d && r == Err(DocumentError::InvalidIndex { index, len: d.blocks.len() })
    } else if kind is ListItem {
        t == d && r == Err(DocumentError::ListItemNeedsList)
    } else {
        &&& r.is_ok()
        &&& fresh(d, t, r.unwrap(), None, NodeKind::Block(kind))
        &&& t.blocks@ == d.blocks@.insert(index as int, r.unwrap())
    }
}

spec fn allows_link(d: Document, parent: Option<NodeId>, fuel: int) -> Option<bool>
    decreases fuel
{
    if parent.is_none() { Some(true) }
    else if fuel <= 0 || d.arena.lookup(parent.unwrap()).is_none() { None }
    else {
        let n = d.arena.lookup(parent.unwrap()).unwrap();
        match n.kind {
            NodeKind::Inline(InlineKind::Link { .. }) => Some(false),
            NodeKind::Inline(InlineKind::Image { .. }) | NodeKind::Block(_) => Some(true),
            _ => allows_link(d, n.parent, fuel - 1),
        }
    }
}

pub closed spec fn ready(d: Document, parent: NodeId, kind: NodeKind) -> bool {
    &&& space(d)
    &&& d.arena.lookup(parent).is_some() && matches!(kind, NodeKind::Inline(InlineKind::Link { .. }))
        ==> allows_link(d, Some(parent), d.arena.count() as int).is_some()
}

pub closed spec fn child_result(d: Document, t: Document, parent: NodeId, index: usize,
                                 kind: NodeKind, r: Result<NodeId, DocumentError>) -> bool {
    let original = d.arena.lookup(parent);
    let allowed = original.is_some()
        && crate::kind::permits(original.unwrap().kind, kind)
        && index <= original.unwrap().children.len()
        && (!matches!(kind, NodeKind::Inline(InlineKind::Link { .. }))
            || allows_link(d, Some(parent), d.arena.count() as int) == Some(true));
    if !allowed { r.is_err() && d == t }
    else {
        let updated = t.arena.lookup(parent);
        &&& r.is_ok()
        &&& t.blocks@ == d.blocks@
        &&& fresh(d, t, r.unwrap(), Some(parent), kind)
        &&& updated.is_some()
        &&& updated.unwrap().id == original.unwrap().id
        &&& updated.unwrap().kind == original.unwrap().kind
        &&& updated.unwrap().parent == original.unwrap().parent
        &&& updated.unwrap().children@ == original.unwrap().children@.insert(index as int, r.unwrap())
    }
}
}

impl Document {
    /// Inserts a new top-level block with a fresh ID.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires space(*old(self)),
        ensures root_result(*old(self), *final(self), index, kind, r),
    ))]
    pub fn insert_block(&mut self, index: usize, kind: BlockKind) -> Result<NodeId, DocumentError> {
        check_index(index, self.blocks.len())?;
        if matches!(kind, BlockKind::ListItem) {
            return Err(DocumentError::ListItemNeedsList);
        }
        let id = self.arena.insert(None, NodeKind::Block(kind));
        self.blocks.insert(index, id);
        Ok(id)
    }

    /// Inserts a block into a quote or list item, or a list item into a list.
    /// On error, neither the document nor its ID allocation state is changed.
    ///
    /// ```
    /// use stratalith_core::builder::{block, document};
    /// use stratalith_core::{BlockKind, ListKind};
    ///
    /// let kind = BlockKind::List { kind: ListKind::Ordered { start: 3 }, tight: true };
    /// let mut doc = document([block(kind, [])]).unwrap();
    /// let list = doc.blocks()[0];
    ///
    /// let item = doc.insert_child_block(list, 0, BlockKind::ListItem).unwrap();
    /// let paragraph = doc.insert_child_block(item, 0, BlockKind::Paragraph).unwrap();
    ///
    /// assert_eq!(doc.node(item).unwrap().parent(), Some(list));
    /// assert_eq!(doc.node(paragraph).unwrap().parent(), Some(item));
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires ready(*old(self), parent, NodeKind::Block(kind)),
        ensures child_result(*old(self), *final(self), parent, index, NodeKind::Block(kind), r),
    ))]
    pub fn insert_child_block(
        &mut self,
        parent: NodeId,
        index: usize,
        kind: BlockKind,
    ) -> Result<NodeId, DocumentError> {
        self.insert_child(parent, index, NodeKind::Block(kind))
    }

    /// Inserts a new inline child into a paragraph, heading, or inline container.
    /// Links cannot contain other links, except within image descriptions.
    /// On error, neither the document nor its ID allocation state is changed.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires ready(*old(self), parent, NodeKind::Inline(kind)),
        ensures child_result(*old(self), *final(self), parent, index, NodeKind::Inline(kind), r),
    ))]
    pub fn insert_inline(
        &mut self,
        parent: NodeId,
        index: usize,
        kind: InlineKind,
    ) -> Result<NodeId, DocumentError> {
        self.insert_child(parent, index, NodeKind::Inline(kind))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires ready(*old(self), parent, kind),
        ensures child_result(*old(self), *final(self), parent, index, kind, r),
    ))]
    pub(super) fn insert_child(
        &mut self,
        parent: NodeId,
        index: usize,
        kind: NodeKind,
    ) -> Result<NodeId, DocumentError> {
        let node = self
            .arena
            .get(parent)
            .ok_or(DocumentError::NodeNotFound(parent))?;
        if !node.kind.can_have_children() {
            return Err(DocumentError::CannotHaveChildren(parent));
        }
        if !node.kind.accepts(&kind) {
            return Err(DocumentError::InvalidChild { parent });
        }
        if matches!(kind, NodeKind::Inline(InlineKind::Link { .. })) {
            self.ensure_no_enclosing_link(parent)?;
        }
        check_index(index, node.children.len())?;
        let id = self.arena.insert(Some(parent), kind);
        #[cfg(verus_keep_ghost)]
        #[verifier::spec]
        let allocated: super::arena::NodeArena;
        #[cfg(verus_keep_ghost)]
        proof! { allocated = self.arena; }
        self.arena
            .get_mut(parent)
            .expect("parent exists")
            .children
            .insert(index, id);
        #[cfg(verus_keep_ghost)]
        proof! { if allocated.free_valid() { allocated.same_chain(self.arena); } }
        Ok(id)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires allows_link(*self, Some(parent), self.arena.count() as int).is_some(),
        ensures allows_link(*self, Some(parent), self.arena.count() as int) == Some(r.is_ok()),
            r.is_err() ==> r == Err(DocumentError::InvalidChild { parent }),
    ))]
    fn ensure_no_enclosing_link(&self, parent: NodeId) -> Result<(), DocumentError> {
        let mut ancestor = Some(parent);
        #[cfg(verus_keep_ghost)]
        #[verifier::spec]
        let mut fuel: int;
        #[cfg(verus_keep_ghost)]
        proof! { fuel = self.arena.count() as int; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= fuel,
                allows_link(*self, ancestor, fuel).is_some(),
                allows_link(*self, ancestor, fuel) == allows_link(*self, Some(parent), self.arena.count() as int),
            decreases fuel,
        ))]
        while ancestor.is_some() {
            let id = ancestor.unwrap();
            #[cfg(verus_keep_ghost)]
            proof! { fuel = fuel - 1; }
            let node = self
                .arena
                .get(id)
                .expect("linked ancestors exist in the arena");
            match &node.kind {
                NodeKind::Inline(InlineKind::Link { .. }) => {
                    return Err(DocumentError::InvalidChild { parent });
                }
                // Image descriptions allow links even when the image is inside a link.
                NodeKind::Inline(InlineKind::Image { .. }) => return Ok(()),
                NodeKind::Block(_) => return Ok(()),
                NodeKind::Inline(
                    InlineKind::Text(_)
                    | InlineKind::Code(_)
                    | InlineKind::SoftBreak
                    | InlineKind::HardBreak
                    | InlineKind::Html(_)
                    | InlineKind::Strong
                    | InlineKind::Emphasis,
                ) => ancestor = node.parent,
            }
        }
        Ok(())
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() == (index <= len), r.is_err() ==> r == Err(DocumentError::InvalidIndex { index, len }),
))]
fn check_index(index: usize, len: usize) -> Result<(), DocumentError> {
    if index > len {
        return Err(DocumentError::InvalidIndex { index, len });
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
#[path = "integrity.rs"]
mod integrity;
