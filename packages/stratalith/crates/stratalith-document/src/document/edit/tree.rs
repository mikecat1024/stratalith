use super::{BlockKind, Document, DocumentError, EditError, NodeId, PositionError, kind};

impl Document {
    pub(super) fn lift(&mut self, child: NodeId) -> Result<(), DocumentError> {
        let parent = self.live(child).parent.unwrap();
        let end = self.index_of(child) + 1;
        if end < self.live(parent).children.len() {
            let kind =
                BlockKind::try_from(self.live(parent).kind.clone()).expect("block container");
            let right = self.sibling_block(parent, true, kind)?;
            self.move_suffix(parent, end, right);
        }
        self.relocate(child, self.live(parent).parent, self.index_of(parent) + 1);
        if self.live(parent).children.is_empty() {
            self.remove_node(parent)?;
        }
        Ok(())
    }

    pub(super) fn append_existing_block(
        &mut self,
        parent: NodeId,
        block: NodeId,
    ) -> Result<(), EditError> {
        let node = self.node(block).ok_or(PositionError::NodeNotFound(block))?;
        let container = self
            .node(parent)
            .ok_or(PositionError::NodeNotFound(parent))?;
        if !node.kind.is_block()
            || !container.kind.accepts(&node.kind)
            || self
                .find_ancestor_or_self(parent, |node| node.id() == block)
                .is_ok()
        {
            return Err(EditError::IncompatibleBlockContents);
        }
        let index = container.children.len() - usize::from(node.parent == Some(parent));
        self.relocate(block, Some(parent), index);
        Ok(())
    }

    pub(super) fn sibling_block(
        &mut self,
        anchor: NodeId,
        after: bool,
        kind: BlockKind,
    ) -> Result<NodeId, DocumentError> {
        let index = self.index_of(anchor) + usize::from(after);
        match self.live(anchor).parent {
            Some(parent) => self.insert_child(parent, index, kind.into()),
            None => self.insert_top_level_block(
                index,
                kind::TopLevelBlockKind::try_from(kind).expect("valid top-level sibling"),
            ),
        }
    }

    /// Moves a suffix intact, retaining all descendant IDs.
    pub(super) fn move_suffix(&mut self, from: NodeId, index: usize, to: NodeId) {
        let suffix = self.live_mut(from).children.split_off(index);
        for &id in &suffix {
            self.live_mut(id).parent = Some(to);
        }
        self.live_mut(to).children.extend(suffix);
    }

    pub(super) fn relocate(&mut self, id: NodeId, parent: Option<NodeId>, index: usize) {
        let old = self.live(id).parent;
        let from = self.index_of(id);
        self.siblings_mut(old).remove(from);
        self.live_mut(id).parent = parent;
        self.siblings_mut(parent).insert(index, id);
    }

    pub(super) fn siblings(&self, parent: Option<NodeId>) -> &[NodeId] {
        parent.map_or(self.blocks(), |id| self.live(id).children())
    }

    pub(super) fn siblings_mut(&mut self, parent: Option<NodeId>) -> &mut Vec<NodeId> {
        match parent {
            None => &mut self.blocks,
            Some(id) => &mut self.live_mut(id).children,
        }
    }

    pub(super) fn index_of(&self, id: NodeId) -> usize {
        self.siblings(self.live(id).parent)
            .iter()
            .position(|&child| child == id)
            .unwrap()
    }

    pub(super) fn surrounding_siblings(&self, id: NodeId) -> (&[NodeId], &[NodeId]) {
        let (before, rest) = self
            .siblings(self.live(id).parent)
            .split_at(self.index_of(id));
        (before, &rest[1..])
    }
}
