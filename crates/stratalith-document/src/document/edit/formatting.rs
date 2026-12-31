use super::{
    Affinity, CursorKind, Document, EditError, InlineFormat, NodeId, NodeKind, TextBlock,
    TextBlockPosition, kind,
};
use std::collections::HashSet;

impl InlineFormat {
    fn matches(&self, kind: &NodeKind) -> bool {
        matches!(
            (self, kind),
            (Self::Strong, NodeKind::Strong(_))
                | (Self::Emphasis, NodeKind::Emphasis(_))
                | (Self::Code, NodeKind::Code(_))
        )
    }
}

impl Document {
    pub(super) fn set_link(
        &mut self,
        mut start: TextBlockPosition,
        mut end: TextBlockPosition,
        url: Option<String>,
    ) -> Result<(), EditError> {
        if start.block != end.block || start.offset >= end.offset {
            return Err(EditError::IncompatibleBlockContents);
        }
        // Look inside the selection even when two links touch at a boundary.
        start.affinity = Affinity::Downstream;
        end.affinity = Affinity::Upstream;
        let first = self.enclosing_link(start)?;
        if first != self.enclosing_link(end)? {
            return Err(EditError::IncompatibleBlockContents);
        }
        match (first, url) {
            // link_range also rejects links wholly enclosed by the selection.
            (None, Some(url)) => self.link_range(start, end, &url),
            (None, None) => Err(EditError::IncompatibleBlockContents),
            (Some(id), Some(url)) => {
                let NodeKind::Link(link) = &mut self.live_mut(id).kind else {
                    unreachable!("expected enclosing link")
                };
                link.url = url;
                Ok(())
            }
            (Some(id), None) => {
                self.unwrap_inline(id)?;
                self.join_adjacent_marks(start.block)?;
                self.normalize(start.block);
                Ok(())
            }
        }
    }

    fn enclosing_link(&self, position: TextBlockPosition) -> Result<Option<NodeId>, EditError> {
        let leaf = position.to_node_position(self)?.node();
        Ok(
            std::iter::successors(Some(leaf), |&id| self.live(id).parent)
                .take_while(|&id| !self.live(id).kind.is_block())
                .find(|&id| matches!(self.live(id).kind, NodeKind::Link(_))),
        )
    }

    pub(super) fn toggle_format(
        &mut self,
        mut start: TextBlockPosition,
        mut end: TextBlockPosition,
        style: InlineFormat,
    ) -> Result<(), EditError> {
        if start.block != end.block || start.offset >= end.offset {
            return Err(EditError::IncompatibleBlockContents);
        }
        let block = TextBlock::new(self, start.block)?;
        if !matches!(
            block.node().kind(),
            NodeKind::Paragraph(_) | NodeKind::Heading(_)
        ) {
            return Err(EditError::IncompatibleBlockContents);
        }
        let mut remove = true;
        let mut offset = 0;
        for node in block.cursor_walk() {
            let length = usize::from(node.cursor_len());
            offset += length;
            if offset <= start.offset || length == 0 {
                continue;
            }
            if !matches!(node.kind(), CursorKind::Text(_) | CursorKind::Code(_)) {
                return Err(EditError::IncompatibleBlockContents);
            }
            remove &= self.marked_ancestors(node.id(), &style).next().is_some();
            if offset >= end.offset {
                break;
            }
        }

        // Keep links and unrelated styles intact. Only removing a wrapper
        // requires lifting a cut through the ancestors up to that wrapper.
        start.affinity = Affinity::Downstream;
        end.affinity = Affinity::Upstream;
        for boundary in [start, end] {
            let point = boundary.to_node_position(self)?;
            let outer = self.marked_ancestors(point.node(), &style).last();
            if remove && let Some(mark) = outer {
                let parent = self.live(mark).parent.expect("inline parent");
                self.split_inlines_at(parent, point)?;
            } else if outer.is_none() {
                self.split_inline_leaf(start.block, point)?;
            }
        }
        let mut leaves = Vec::new();
        let mut offset = 0;
        for node in TextBlock::new(self, start.block)?.cursor_walk() {
            let length = usize::from(node.cursor_len());
            if offset >= start.offset && length > 0 {
                leaves.push(node.id());
            }
            offset += length;
            if offset >= end.offset {
                break;
            }
        }
        self.apply_style(leaves, &style, remove)?;
        self.join_adjacent_marks(start.block)?;
        self.normalize(start.block);
        Ok(())
    }

    fn apply_style(
        &mut self,
        leaves: Vec<NodeId>,
        style: &InlineFormat,
        remove: bool,
    ) -> Result<(), EditError> {
        if remove && !matches!(style, InlineFormat::Code) {
            let mut seen = HashSet::new();
            let marks: Vec<_> = leaves
                .into_iter()
                .flat_map(|id| self.marked_ancestors(id, style))
                .filter(|id| seen.insert(*id))
                .collect();
            for mark in marks {
                self.unwrap_inline(mark)?;
            }
        } else {
            for id in leaves {
                if !remove && self.marked_ancestors(id, style).next().is_some() {
                    continue;
                }
                let parent = self.live(id).parent.expect("inline parent");
                if matches!(style, InlineFormat::Code) {
                    let text = std::mem::take(self.text_mut(id).expect("selected text"));
                    self.live_mut(id).kind = if remove {
                        kind::Text(text).into()
                    } else {
                        kind::Code(text).into()
                    };
                } else {
                    let kind = match style {
                        InlineFormat::Strong => kind::Strong.into(),
                        InlineFormat::Emphasis => kind::Emphasis.into(),
                        InlineFormat::Code => unreachable!(),
                    };
                    let mark = self.insert_child(parent, self.index_of(id), kind)?;
                    self.relocate(id, Some(mark), 0);
                }
            }
        }
        Ok(())
    }

    fn marked_ancestors<'a>(
        &'a self,
        leaf: NodeId,
        style: &'a InlineFormat,
    ) -> impl Iterator<Item = NodeId> + 'a {
        std::iter::successors(Some(leaf), |&id| self.live(id).parent)
            .take_while(|&id| !self.live(id).kind.is_block())
            .filter(|&id| style.matches(&self.live(id).kind))
    }

    fn unwrap_inline(&mut self, mark: NodeId) -> Result<(), EditError> {
        let parent = self.live(mark).parent.expect("inline parent");
        let from = self.index_of(mark);
        let children = std::mem::take(&mut self.live_mut(mark).children);
        for &id in &children {
            self.live_mut(id).parent = Some(parent);
        }
        self.remove_node(mark)?;
        self.live_mut(parent).children.splice(from..from, children);
        Ok(())
    }

    // Rejoin siblings after cutting through a mark. In particular, adjacent
    // code fences would otherwise be read back as one delimiter.
    fn join_adjacent_marks(&mut self, block: NodeId) -> Result<(), EditError> {
        let mut parents = vec![block];
        while let Some(parent) = parents.pop() {
            let mut previous = None;
            for child in self.live(parent).children.clone() {
                if let Some(left) = previous {
                    match (&self.live(left).kind, &self.live(child).kind) {
                        (NodeKind::Code(_), NodeKind::Code(_)) => {
                            let right = std::mem::take(self.text_mut(child).expect("code"));
                            self.text_mut(left).expect("code").push_str(&right);
                            self.remove_node(child)?;
                            continue;
                        }
                        (NodeKind::Strong(_), NodeKind::Strong(_))
                        | (NodeKind::Emphasis(_), NodeKind::Emphasis(_)) => {
                            self.move_suffix(child, 0, left);
                            self.remove_node(child)?;
                            continue;
                        }
                        _ => {}
                    }
                }
                if matches!(
                    self.live(child).kind,
                    NodeKind::Strong(_) | NodeKind::Emphasis(_) | NodeKind::Link(_)
                ) {
                    parents.push(child);
                }
                previous = Some(child);
            }
        }
        Ok(())
    }
}
