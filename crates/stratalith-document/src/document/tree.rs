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
