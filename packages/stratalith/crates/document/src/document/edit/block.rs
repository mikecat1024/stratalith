use super::{
    BlockKind, Document, DocumentError, EditError, NodeId, NodeKind, PositionError,
    TextBlockPosition, byte_offset, kind,
};

impl Document {
    pub(super) fn split_inline_block(
        &mut self,
        at: crate::TextBlockPosition,
    ) -> Result<NodeId, EditError> {
        let point = at.to_node_position(self)?;
        if !matches!(
            self.live(at.block).kind,
            NodeKind::Paragraph(_) | NodeKind::Heading(_)
        ) {
            return Err(EditError::IncompatibleBlockContents);
        }
        Ok(self.split_paragraph(at.block, point)?)
    }

    pub(super) fn split_paragraph(
        &mut self,
        block: NodeId,
        point: crate::NodePosition,
    ) -> Result<NodeId, DocumentError> {
        let right = self.insert_paragraph_after(block)?;
        let cut = self.split_inlines_at(block, point)?;
        self.move_suffix(block, cut, right);
        Ok(right)
    }

    fn insert_paragraph_after(&mut self, block: NodeId) -> Result<NodeId, DocumentError> {
        self.sibling_block(block, true, kind::Paragraph.into())
    }

    pub(super) fn join_contents(&mut self, left: NodeId, right: NodeId) {
        if let Some(text) = self.text_mut(right) {
            let suffix = std::mem::take(text);
            self.text_mut(left).unwrap().push_str(&suffix);
        } else {
            self.move_suffix(right, 0, left);
        }
        self.remove_node(right).unwrap();
    }

    pub(super) fn exit_code_block(
        &mut self,
        start: TextBlockPosition,
        end: TextBlockPosition,
    ) -> Result<NodeId, EditError> {
        if start.block != end.block
            || !matches!(
                self.node(start.block).map(|n| n.kind()),
                Some(NodeKind::CodeBlock(_))
            )
        {
            return Err(EditError::IncompatibleBlockContents);
        }
        start.to_node_position(self)?;
        end.to_node_position(self)?;
        let code = self.text_mut(start.block).expect("validated code block");
        let suffix = code.split_off(byte_offset(code, end.offset));
        code.truncate(byte_offset(code, start.offset));
        let paragraph = self.insert_paragraph_after(start.block)?;
        for (index, line) in suffix.split('\n').enumerate() {
            if index > 0 {
                self.append_copy(Some(paragraph), NodeKind::from(kind::HardBreak))?;
            }
            if !line.is_empty() {
                self.append_copy(Some(paragraph), NodeKind::from(kind::Text(line.into())))?;
            }
        }
        Ok(paragraph)
    }

    pub(super) fn convert_to_code_block(&mut self, block: NodeId) -> Result<(), EditError> {
        self.require_inline_block(block)?;
        let mut code = String::new();
        for child in &self.live(block).children {
            match &self.live(*child).kind {
                NodeKind::Text(kind::Text(s)) => code.push_str(s),
                NodeKind::HardBreak(_) | NodeKind::SoftBreak(_) => code.push('\n'),
                _ => return Err(EditError::IncompatibleBlockContents),
            }
        }
        for child in self.live(block).children.clone() {
            self.remove_node(child).unwrap();
        }
        self.set_block_kind(
            block,
            kind::CodeBlock {
                language: None,
                code,
            }
            .into(),
        )?;
        Ok(())
    }

    pub(super) fn set_block_kind(
        &mut self,
        block: NodeId,
        kind: BlockKind,
    ) -> Result<(), EditError> {
        let node = self.node(block).ok_or(PositionError::NodeNotFound(block))?;
        let kind = NodeKind::from(kind);
        let valid_parent = match node.parent {
            None => kind.is_top_level(),
            Some(id) => self.live(id).kind.accepts(&kind),
        };
        if !node.kind.is_block()
            || !valid_parent
            || !node
                .children
                .iter()
                .all(|id| kind.accepts(&self.live(*id).kind))
        {
            return Err(EditError::IncompatibleBlockContents);
        }
        self.live_mut(block).kind = kind;
        Ok(())
    }

    pub(super) fn require_inline_block(&self, id: NodeId) -> Result<(), EditError> {
        match self.node(id).ok_or(PositionError::NodeNotFound(id))?.kind() {
            NodeKind::Paragraph(_) | NodeKind::Heading(_) => Ok(()),
            _ => Err(EditError::IncompatibleBlockContents),
        }
    }

    pub(super) fn require_paragraph(&self, id: NodeId) -> Result<(), EditError> {
        match self.node(id).ok_or(PositionError::NodeNotFound(id))?.kind() {
            NodeKind::Paragraph(_) => Ok(()),
            _ => Err(EditError::ExpectedParagraph(id)),
        }
    }

    pub(super) fn lift_from_quote(&mut self, block: NodeId) -> Result<(), EditError> {
        let parent = self
            .node(block)
            .and_then(|n| n.parent())
            .and_then(|p| self.node(p));
        if !matches!(parent.map(|n| n.kind()), Some(NodeKind::BlockQuote(_))) {
            return Err(EditError::IncompatibleBlockContents);
        }
        self.lift(block)?;
        Ok(())
    }

    // Split the container around a child and promote it, retaining both
    // surrounding subtrees and their document order.
}
