use super::{
    Affinity, CursorKind, Document, DocumentError, EditError, InlineFormat, InlineKind, NodeId,
    NodeKind, TextBlock, TextBlockPosition, byte_offset, kind,
};

impl Document {
    pub(super) fn text_mut(&mut self, id: NodeId) -> Option<&mut String> {
        match &mut self.arena.get_mut(id)?.kind {
            NodeKind::Text(kind::Text(text))
            | NodeKind::Code(kind::Code(text))
            | NodeKind::CodeBlock(kind::CodeBlock { code: text, .. }) => Some(text),
            _ => None,
        }
    }

    // At block end, the position resolver falls back to the last inline leaf.
    // A downstream caret there types outside its enclosing marks.
    pub(super) fn trailing_mark(
        &self,
        at: crate::TextBlockPosition,
        point: &crate::NodePosition,
    ) -> Option<NodeId> {
        if at.affinity != crate::Affinity::Downstream {
            return None;
        }
        let leaf = self.live(point.node());
        let kind = kind::CursorKind::try_from(leaf.kind()).ok()?;
        if leaf.kind.is_block() || point.node_offset() != usize::from(kind.cursor_len()) {
            return None;
        }
        let mut outer = None;
        let mut current = leaf;
        loop {
            if matches!(
                current.kind,
                NodeKind::Link(_) | NodeKind::Emphasis(_) | NodeKind::Strong(_) | NodeKind::Code(_)
            ) {
                outer = Some(current.id);
            }
            let Some(parent) = current.parent else { break };
            if self.live(parent).children.last() != Some(&current.id) {
                break;
            }
            current = self.live(parent);
            if current.kind.is_block() {
                break;
            }
        }
        outer
    }

    pub(super) fn format_inline_range(
        &mut self,
        block: NodeId,
        range: std::ops::Range<usize>,
        format: InlineFormat,
    ) -> Result<(), EditError> {
        let start = TextBlockPosition {
            block,
            offset: range.start,
            affinity: Affinity::Downstream,
        };
        let end = TextBlockPosition {
            offset: range.end,
            ..start
        };
        let start_node = start.to_node_position(self)?;
        end.to_node_position(self)?;
        let text_block = TextBlock::new(self, block)?;
        if range.is_empty()
            || !matches!(
                text_block.node().kind(),
                NodeKind::Paragraph(_) | NodeKind::Heading(_)
            )
        {
            return Err(EditError::IncompatibleBlockContents);
        }
        let kind = match format {
            InlineFormat::Emphasis => kind::Emphasis.into(),
            InlineFormat::Strong => kind::Strong.into(),
            InlineFormat::Code => {
                let mut code = String::new();
                let mut offset = 0;
                for node in text_block.cursor_walk() {
                    let length = usize::from(node.cursor_len());
                    let from = range.start.saturating_sub(offset).min(length);
                    let to = range.end.saturating_sub(offset).min(length);
                    if from < to {
                        match node.kind() {
                            CursorKind::Text(kind::Text(s)) | CursorKind::Code(kind::Code(s)) => {
                                code.extend(s.chars().skip(from).take(to - from))
                            }
                            CursorKind::SoftBreak(_) | CursorKind::HardBreak(_) => code.push('\n'),
                            _ => return Err(EditError::IncompatibleBlockContents),
                        }
                    }
                    offset += length;
                    if offset >= range.end {
                        break;
                    }
                }
                kind::Code(code).into()
            }
        };
        let first = self.split_inlines_at(block, start_node)?;
        let end_node = end.to_node_position(self)?;
        let last = self.split_inlines_at(block, end_node)?;
        let children = self.live(block).children[first..last].to_vec();
        let literal = matches!(kind, InlineKind::Code(_));
        let mark = self.insert_child(block, first, kind.into())?;
        for child in children {
            if literal {
                self.remove_node(child).unwrap();
            } else {
                self.relocate(child, Some(mark), self.live(mark).children.len());
            }
        }
        self.normalize(block);
        Ok(())
    }

    pub(super) fn link_range(
        &mut self,
        start: TextBlockPosition,
        end: TextBlockPosition,
        url: &str,
    ) -> Result<(), EditError> {
        let block = start.block;
        if block != end.block
            || start.offset == end.offset
            || !matches!(
                self.live(block).kind,
                NodeKind::Paragraph(_) | NodeKind::Heading(_)
            )
        {
            return Err(EditError::IncompatibleBlockContents);
        }
        let first = self.split_inlines_at(block, start.to_node_position(self)?)?;
        let last = self.split_inlines_at(block, end.to_node_position(self)?)?;
        let mut pending = self.live(block).children[first..last].to_vec();
        while let Some(id) = pending.pop() {
            let node = self.live(id);
            match node.kind {
                NodeKind::Link(_) => return Err(EditError::IncompatibleBlockContents),
                NodeKind::Strong(_) | NodeKind::Emphasis(_) => pending.extend(node.children()),
                _ => {}
            }
        }
        let children: Vec<_> = self.live_mut(block).children.drain(first..last).collect();
        let link = self.insert_child(
            block,
            first,
            kind::Link {
                url: url.into(),
                title: None,
            }
            .into(),
        )?;
        for &child in &children {
            self.live_mut(child).parent = Some(link);
        }
        self.live_mut(link).children = children;
        Ok(())
    }

    pub(super) fn split_inlines_at(
        &mut self,
        block: NodeId,
        point: crate::NodePosition,
    ) -> Result<usize, DocumentError> {
        let (mut parent, mut cut) = self.split_inline_leaf(block, point)?;
        // Lift the cut to the paragraph, duplicating only containers that
        // actually span it. Whole containers move with their existing IDs.
        while parent != block {
            let outer = self.live(parent).parent.unwrap();
            let index = self.index_of(parent);
            if cut > 0 && cut < self.live(parent).children.len() {
                let kind = self.live(parent).kind.clone();
                let copy = self.insert_child(outer, index + 1, kind)?;
                self.move_suffix(parent, cut, copy);
            }
            cut = index + usize::from(cut > 0);
            parent = outer;
        }
        Ok(cut)
    }

    pub(super) fn split_inline_leaf(
        &mut self,
        block: NodeId,
        point: crate::NodePosition,
    ) -> Result<(NodeId, usize), DocumentError> {
        let leaf = point.node();
        if leaf == block {
            return Ok((block, 0));
        }
        let parent = self.live(leaf).parent.unwrap();
        let mut cut = self.index_of(leaf);
        let offset = point.node_offset();
        if offset > 0 {
            cut += 1;
            if let Some(text) = self.text_mut(leaf) {
                let byte = byte_offset(text, offset);
                if byte < text.len() {
                    let suffix = text.split_off(byte);
                    let kind = match self.live(leaf).kind {
                        NodeKind::Text(_) => kind::Text(suffix).into(),
                        NodeKind::Code(_) => kind::Code(suffix).into(),
                        _ => unreachable!(),
                    };
                    self.insert_child(parent, cut, kind)?;
                }
            }
        }

        Ok((parent, cut))
    }

    pub(super) fn rejoin_inlines(
        &mut self,
        mut left: NodeId,
        mut right: NodeId,
        depth: usize,
    ) -> Result<(), EditError> {
        let mut pairs = Vec::new();
        for _ in 0..depth {
            left = *self
                .live(left)
                .children
                .last()
                .ok_or(EditError::IncompatibleBlockContents)?;
            right = *self
                .live(right)
                .children
                .first()
                .ok_or(EditError::IncompatibleBlockContents)?;
            match (&self.live(left).kind, &self.live(right).kind) {
                (NodeKind::Text(_), NodeKind::Text(_)) | (NodeKind::Code(_), NodeKind::Code(_)) => {
                }
                (a @ (NodeKind::Strong(_) | NodeKind::Emphasis(_) | NodeKind::Link(_)), b)
                    if a == b => {}
                _ => return Err(EditError::IncompatibleBlockContents),
            }
            pairs.push((left, right));
        }
        for (left, right) in pairs.into_iter().rev() {
            self.join_contents(left, right);
        }
        Ok(())
    }

    /// Normalize the edited inline tree bottom-up, leaving opaque image
    /// descriptions untouched. The left text keeps its ID when merging.
    pub(super) fn normalize(&mut self, block: NodeId) {
        let mut parents = vec![block];
        let mut index = 0;
        while index < parents.len() {
            for &id in &self.live(parents[index]).children {
                if matches!(
                    self.live(id).kind,
                    NodeKind::Strong(_) | NodeKind::Emphasis(_) | NodeKind::Link(_)
                ) {
                    parents.push(id);
                }
            }
            index += 1;
        }
        for parent in parents.into_iter().rev() {
            let mut previous = None;
            for id in self.live(parent).children.clone() {
                match &self.live(id).kind {
                    NodeKind::Text(kind::Text(s)) | NodeKind::Code(kind::Code(s))
                        if s.is_empty() =>
                    {
                        self.remove_node(id).unwrap();
                    }
                    NodeKind::Strong(_) | NodeKind::Emphasis(_) | NodeKind::Link(_)
                        if self.live(id).children.is_empty() =>
                    {
                        self.remove_node(id).unwrap();
                    }
                    NodeKind::Text(_) => {
                        if let Some(left) = previous {
                            let text = std::mem::take(self.text_mut(id).unwrap());
                            self.text_mut(left).unwrap().push_str(&text);
                            self.remove_node(id).unwrap();
                        } else {
                            previous = Some(id);
                        }
                    }
                    _ => previous = None,
                }
            }
        }
    }
}
