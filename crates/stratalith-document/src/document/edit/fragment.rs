use super::{
    BlockKind, BlockSpan, Change, Document, EditError, HashMap, HashSet, NodeId, NodeKind,
    TextBlock, byte_offset, kind,
};

impl Document {
    pub(super) fn delete_selection(
        &mut self,
        selection: BlockSpan,
        cursor_position_changes: &mut Vec<Change>,
    ) -> Result<(), EditError> {
        let [start, end] = selection.ordered_endpoints(self)?;
        if start.block == end.block {
            if start.offset != end.offset {
                self.delete_units(
                    start.block,
                    start.offset,
                    end.offset,
                    cursor_position_changes,
                )?;
                self.normalize(start.block);
            }
            return Ok(());
        }
        let is_code_block = |id| matches!(self.live(id).kind, NodeKind::CodeBlock(_));
        let can_join = is_code_block(start.block) == is_code_block(end.block);

        // Keep the ancestor path to the end block until its suffix has moved.
        let mut ancestors = Vec::new();
        let mut parent = self.live(end.block).parent;
        while let Some(id) = parent {
            ancestors.push(id);
            parent = self.live(id).parent;
        }
        let kept: HashSet<_> = ancestors.iter().copied().collect();
        let between: Vec<_> = self
            .walk()
            .skip_while(|n| n.id != start.block)
            .skip(1)
            .take_while(|n| n.id != end.block)
            .filter(|n| n.kind.is_block() && !kept.contains(&n.id))
            .map(|n| n.id)
            .collect();

        self.delete_units(
            start.block,
            start.offset,
            TextBlock::new(self, start.block)?.cursor_len(),
            cursor_position_changes,
        )?;
        self.delete_units(end.block, 0, end.offset, cursor_position_changes)?;
        for block in between {
            // A removed container may already have removed this descendant.
            if self.node(block).is_some() {
                self.remove_node(block).unwrap();
            }
            cursor_position_changes.push(Change::RemoveBlock {
                block,
                into: Some(start),
            });
        }
        // Joining a code block with rich text would discard the format of one side.
        if !can_join {
            self.normalize(start.block);
            self.normalize(end.block);
            return Ok(());
        }
        self.join_contents(start.block, end.block);
        cursor_position_changes.push(Change::Join {
            left: start.block,
            right: end.block,
            offset: start.offset,
        });
        for id in ancestors {
            let children = &self.live(id).children;
            if children.is_empty() {
                self.remove_node(id).unwrap();
            } else if let [item] = children.as_slice()
                && self.live(*item).children.len() <= 1
                && let NodeKind::List(kind::List { tight, .. }) = &mut self.live_mut(id).kind
            {
                // A single item with at most one block has no boundary to render loose.
                *tight = true;
            }
        }
        self.normalize(start.block);
        Ok(())
    }

    fn delete_units(
        &mut self,
        block: NodeId,
        start: usize,
        end: usize,
        cursor_position_changes: &mut Vec<Change>,
    ) -> Result<(), EditError> {
        if start != end {
            self.remove_units(block, start, end)?;
            cursor_position_changes.push(Change::Delete { block, start, end });
        }
        Ok(())
    }

    fn remove_units(&mut self, block: NodeId, start: usize, end: usize) -> Result<(), EditError> {
        if start == end {
            return Ok(());
        }
        if let Some(text) = self.text_mut(block) {
            text.replace_range(byte_offset(text, start)..byte_offset(text, end), "");
            return Ok(());
        }

        let mut affected = Vec::new();
        let mut offset = 0;
        for node in TextBlock::new(self, block)?.cursor_walk() {
            let len = usize::from(node.cursor_len());
            let from = start.saturating_sub(offset).min(len);
            let to = end.saturating_sub(offset).min(len);
            if from < to {
                affected.push((node.id(), from..to, len));
            }
            offset += len;
            if offset >= end {
                break;
            }
        }

        for (id, range, len) in affected {
            if range == (0..len) {
                self.remove_node(id).unwrap();
            } else {
                let text = self.text_mut(id).expect("only text spans multiple units");
                let bytes = byte_offset(text, range.start)..byte_offset(text, range.end);
                text.replace_range(bytes, "");
            }
        }
        Ok(())
    }

    pub(super) fn insert_fragment(
        &mut self,
        target: BlockSpan,
        fragment: &Document,
        changes: &mut Vec<Change>,
    ) -> Result<(), EditError> {
        let [start, end] = target.ordered_endpoints(self)?;
        if fragment.blocks().is_empty() {
            return Ok(());
        }
        let left = start.block;
        if !matches!(
            self.live(left).kind,
            NodeKind::Paragraph(_) | NodeKind::Heading(_)
        ) {
            return Err(EditError::IncompatibleBlockContents);
        }
        self.delete_selection(target, changes)?;
        // A cut can leave a list with just an empty paragraph. Replace that
        // list when pasting another list, so a cut and paste restores its depth.
        if let [pasted] = fragment.blocks()
            && matches!(fragment.live(*pasted).kind, NodeKind::List(_))
            && self.live(left).is_kind(kind::Paragraph)
            && self.live(left).children.is_empty()
            && let Some(item) = self.live(left).parent
            && self.live(item).is_kind(kind::ListItem)
            && self.live(item).children == [left]
            && self.live(self.item_list(item)?).children == [item]
        {
            self.unwrap_list_item(item)?;
        }
        let right = self.split_paragraph(left, start.to_node_position(self)?)?;
        let mut ids = HashMap::new();
        let mut first_text_block = None;
        let mut last_block = left;
        for node in fragment.walk() {
            let id = if let Some(parent) = node.parent() {
                self.append_copy(Some(ids[&parent]), node.kind().clone())?
            } else {
                let kind =
                    BlockKind::try_from(node.kind().clone()).expect("document roots are blocks");
                self.sibling_block(right, false, kind)?
            };
            if first_text_block.is_none() && node.kind().is_text_block() {
                first_text_block = Some(id);
            }
            ids.insert(node.id(), id);
            if node.kind().is_block() {
                last_block = id;
            }
        }
        let first = ids[&fragment.blocks()[0]];
        let last = ids[fragment.blocks().last().unwrap()];
        let paragraph = |doc: &Self, id| doc.live(id).is_kind(kind::Paragraph);
        let merge_suffix = paragraph(self, last);
        if paragraph(self, first) {
            self.join_contents(left, first);
            if last_block == first {
                last_block = left;
            }
        } else if start.offset == 0 {
            self.remove_node(left).unwrap();
        }
        let text_len = TextBlock::new(self, last_block)
            .ok()
            .map(|block| block.cursor_len());
        if merge_suffix {
            self.join_contents(last_block, right);
            self.normalize(last_block);
        } else if text_len.is_some() && self.live(right).children.is_empty() {
            self.remove_node(right).unwrap();
        } else if text_len.is_none() {
            last_block = right;
        }
        let caret = crate::TextBlockPosition {
            block: last_block,
            offset: text_len.unwrap_or(0),
            affinity: crate::Affinity::Upstream,
        };
        let suffix_start = if end.block != left && self.node(end.block).is_some() {
            crate::TextBlockPosition { offset: 0, ..end }
        } else if self.node(right).is_some() {
            crate::TextBlockPosition {
                block: right,
                offset: 0,
                ..caret
            }
        } else {
            caret
        };
        changes.push(Change::InsertFragment {
            at: start,
            prefix: if self.node(left).is_some() {
                left
            } else {
                first_text_block.unwrap_or(caret.block)
            },
            caret,
            suffix: suffix_start,
        });
        Ok(())
    }
}
