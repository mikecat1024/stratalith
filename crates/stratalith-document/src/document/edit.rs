use super::{Document, DocumentError, NodeId, TextBlock};
use crate::kind;
use crate::{
    Affinity, BlockKind, BlockSpan, Change, CursorKind, Edit, EditError, InlineFormat, InlineKind,
    NodeKind, PositionError, TextBlockPosition,
};
use std::collections::{HashMap, HashSet};

fn byte_offset(text: &str, scalar: usize) -> usize {
    text.char_indices()
        .nth(scalar)
        .map_or(text.len(), |(byte, _)| byte)
}

fn record_position_changes_for_text_replacement(
    location: crate::TextBlockPosition,
    old: &str,
    text: &str,
    cursor_position_changes: &mut Vec<Change>,
) {
    let prefix = old
        .chars()
        .zip(text.chars())
        .take_while(|(a, b)| a == b)
        .count();
    let removed = old.chars().count() - prefix;
    let inserted = text.chars().count() - prefix;
    let suffix = old
        .chars()
        .rev()
        .zip(text.chars().rev())
        .take(removed.min(inserted))
        .take_while(|(a, b)| a == b)
        .count();
    let start = location.offset + prefix;
    if removed > suffix {
        cursor_position_changes.push(Change::Delete {
            block: location.block,
            start,
            end: start + removed - suffix,
        });
    }
    if inserted > suffix {
        cursor_position_changes.push(Change::Insert {
            block: location.block,
            offset: start,
            len: inserted - suffix,
        });
    }
}

impl Document {
    /// Appends the records used to remap cursor positions to a buffer shared by
    /// all edits in the transaction, avoiding a temporary vector for each edit.
    pub(crate) fn apply(
        &mut self,
        edit: Edit,
        cursor_position_changes: &mut Vec<Change>,
    ) -> Result<(), EditError> {
        match edit {
            Edit::InsertNode {
                id,
                parent,
                index,
                kind,
            } => {
                self.validate_node_placement(parent, index, &kind)?;
                self.arena.insert_with_supplied_id(super::Node {
                    id,
                    parent,
                    kind,
                    children: Vec::new(),
                })?;
                self.siblings_mut(parent).insert(index, id);
                if let Ok(at) = self.offset_in_text_block(id)
                    && at.block != id
                    && let Ok(leaf) = CursorKind::try_from(self.live(id).kind())
                {
                    let len = usize::from(leaf.cursor_len());
                    if len > 0 {
                        cursor_position_changes.push(Change::Insert {
                            block: at.block,
                            offset: at.offset,
                            len,
                        });
                    }
                }
            }
            Edit::MoveBlocks { first, count, gap } => {
                let node = self.node(first).ok_or(DocumentError::NodeNotFound(first))?;
                if !node.kind().is_block() {
                    return Err(EditError::IncompatibleBlockContents);
                }
                let parent = node.parent();
                let start = self.index_of(first);
                let siblings = self.siblings_mut(parent);
                let end = start.saturating_add(count);
                let len = siblings.len();
                if end.max(gap) > len {
                    return Err(DocumentError::InvalidIndex {
                        index: end.max(gap),
                        len,
                    }
                    .into());
                }
                if gap < start {
                    siblings[gap..end].rotate_right(count);
                } else if gap > end {
                    siblings[start..gap].rotate_left(count);
                }
            }
            Edit::SetExtensionData { block, data } => {
                self.node(block).ok_or(DocumentError::NodeNotFound(block))?;
                let NodeKind::ExtensionBlock(extension) = &mut self.live_mut(block).kind else {
                    return Err(EditError::IncompatibleBlockContents);
                };
                extension.data = data;
            }
            Edit::RemoveNode(id) => {
                if let Ok(at) = self.offset_in_text_block(id)
                    && at.block != id
                {
                    let len = self.subtree_cursor_len(id);
                    if len > 0 {
                        cursor_position_changes.push(Change::Delete {
                            block: at.block,
                            start: at.offset,
                            end: at.offset + len,
                        });
                    }
                }
                self.remove_node(id)?;
            }
            Edit::InsertText { at, text } => {
                let point = at.to_node_position(self)?;
                if text.is_empty() {
                    return Ok(());
                }
                let len = text.chars().count();
                let id = point.node();
                if let Some(mark) = self.trailing_mark(at, &point) {
                    let parent = self.live(mark).parent.unwrap();
                    self.insert_child(parent, self.index_of(mark) + 1, kind::Text(text).into())?;
                } else if let Some(target) = self.text_mut(id) {
                    target.insert_str(byte_offset(target, point.node_offset()), &text);
                } else {
                    let (parent, index) = if self.live(id).kind.is_block() {
                        (id, 0)
                    } else {
                        (
                            self.live(id).parent.unwrap(),
                            self.index_of(id) + point.node_offset(),
                        )
                    };
                    self.insert_child(parent, index, kind::Text(text).into())?;
                }
                self.normalize(at.block);
                cursor_position_changes.push(Change::Insert {
                    block: at.block,
                    offset: at.offset,
                    len,
                });
            }
            Edit::ReplaceNodeText { node, text } => {
                self.replace_node_text(node, text, cursor_position_changes)?
            }
            Edit::InsertHardBreak(at) => {
                let point = at.to_node_position(self)?;
                if matches!(self.live(at.block).kind, NodeKind::CodeBlock(_)) {
                    let text = self.text_mut(at.block).unwrap();
                    text.insert(byte_offset(text, at.offset), '\n');
                } else {
                    let (parent, index) = self.split_inline_leaf(at.block, point)?;
                    self.insert_child(parent, index, kind::HardBreak.into())?;
                }
                cursor_position_changes.push(Change::Insert {
                    block: at.block,
                    offset: at.offset,
                    len: 1,
                });
            }
            Edit::IndentListItem(item) => self.indent_item(item)?,
            Edit::OutdentListItem(item) => self.outdent_item(item)?,
            Edit::Delete(selection) => self.delete_selection(selection, cursor_position_changes)?,
            Edit::SplitParagraph(at) => {
                self.require_paragraph(at.block)?;
                let point = at.to_node_position(self)?;
                let right = self.split_paragraph(at.block, point)?;
                self.normalize(at.block);
                self.normalize(right);
                cursor_position_changes.push(Change::Split {
                    left: at.block,
                    right,
                    offset: at.offset,
                });
            }
            Edit::SplitBlock { at, placement } => {
                let right = self.split_inline_block(at)?;
                match placement {
                    crate::SplitPlacement::Sibling => {}
                    crate::SplitPlacement::NewListItem => {
                        self.split_list_item_before(right)?;
                    }
                    crate::SplitPlacement::OutsideQuote => self.lift_from_quote(right)?,
                }
                cursor_position_changes.push(Change::Split {
                    left: at.block,
                    right,
                    offset: at.offset,
                });
            }
            Edit::LiftFromQuote(block) => self.lift_from_quote(block)?,
            Edit::UnwrapListItem(item) => self.unwrap_list_item(item)?,
            Edit::SetHeading { block, level } => {
                self.require_inline_block(block)?;
                self.set_block_kind(block, kind::Heading { level }.into())?;
            }
            Edit::SetParagraph(block) => {
                self.require_inline_block(block)?;
                self.set_block_kind(block, kind::Paragraph.into())?;
            }
            Edit::SetCodeLanguage { block, language } => {
                self.node(block).ok_or(DocumentError::NodeNotFound(block))?;
                let NodeKind::CodeBlock(code) = &mut self.live_mut(block).kind else {
                    return Err(EditError::IncompatibleBlockContents);
                };
                if language
                    .as_ref()
                    .is_some_and(|s| s.contains(['\n', '\r', '\0']))
                {
                    return Err(EditError::IncompatibleBlockContents);
                }
                code.language = language;
            }
            Edit::ConvertToCodeBlock(block) => self.convert_to_code_block(block)?,
            Edit::WrapInQuote(block) => {
                self.require_inline_block(block)?;
                let quote = self.sibling_block(block, false, kind::BlockQuote.into())?;
                self.append_existing_block(quote, block)?;
            }
            Edit::WrapInList { block, list } => {
                self.require_inline_block(block)?;
                let list = match list {
                    crate::ListTarget::New(kind) => {
                        self.sibling_block(block, false, kind::List { kind, tight: true }.into())?
                    }
                    crate::ListTarget::Existing(id) => id,
                };
                let node = self.node(list).ok_or(PositionError::NodeNotFound(list))?;
                let item = self
                    .insert_child(list, node.children.len(), kind::ListItem.into())
                    .map_err(|error| match error {
                        DocumentError::NodeIdExhausted => EditError::Document(error),
                        _ => EditError::IncompatibleBlockContents,
                    })?;
                self.append_existing_block(item, block)?;
            }
            Edit::InsertParagraphBefore {
                block,
                outside_quote,
            } => {
                self.require_inline_block(block)?;
                let new = self.sibling_block(block, false, kind::Paragraph.into())?;
                if outside_quote {
                    self.lift_from_quote(new)?;
                }
            }
            Edit::InsertThematicBreakBefore(block) => {
                self.require_inline_block(block)?;
                self.sibling_block(block, false, kind::ThematicBreak.into())?;
            }
            Edit::ReplaceEmptyBlockWithParagraph(block) => {
                if TextBlock::new(self, block)?.cursor_len() != 0 {
                    return Err(EditError::IncompatibleBlockContents);
                }
                let new = self.sibling_block(block, false, kind::Paragraph.into())?;
                self.remove_node(block).unwrap();
                cursor_position_changes.push(Change::RemoveBlock {
                    block,
                    into: Some(crate::TextBlockPosition {
                        block: new,
                        offset: 0,
                        affinity: crate::Affinity::Downstream,
                    }),
                });
            }
            Edit::Format {
                block,
                range,
                style,
            } => self.format_inline_range(block, range, style)?,
            Edit::Link { target, url } => {
                let [start, end] = target.ordered_endpoints(self)?;
                self.link_range(start, end, &url)?;
            }
            Edit::InsertFragment { target, fragment } => {
                self.insert_fragment(target, &fragment, cursor_position_changes)?
            }
            Edit::SplitCodeBlock(target) => {
                let [start, end] = target.ordered_endpoints(self)?;
                let right = self.exit_code_block(start, end)?;
                cursor_position_changes.push(Change::Delete {
                    block: start.block,
                    start: start.offset,
                    end: end.offset,
                });
                cursor_position_changes.push(Change::Split {
                    left: start.block,
                    right,
                    offset: start.offset,
                });
            }
            Edit::JoinParagraphs { left, right } => {
                self.require_paragraph(left)?;
                self.require_paragraph(right)?;
                if self.live(left).parent != self.live(right).parent
                    || self.index_of(right) != self.index_of(left) + 1
                {
                    return Err(EditError::NotAdjacentParagraphs);
                }
                let offset = TextBlock::new(self, left)?.cursor_len();
                self.join_contents(left, right);
                self.normalize(left);
                cursor_position_changes.push(Change::Join {
                    left,
                    right,
                    offset,
                });
            }
        }
        Ok(())
    }

    fn replace_node_text(
        &mut self,
        node: NodeId,
        text: String,
        cursor_position_changes: &mut Vec<Change>,
    ) -> Result<(), EditError> {
        let location = match self.offset_in_text_block(node) {
            Ok(location) => Some(location),
            Err(PositionError::NoCursorPosition(_)) => None,
            Err(error) => return Err(error.into()),
        };
        let old = self
            .text_mut(node)
            .ok_or(EditError::IncompatibleBlockContents)?;
        if let Some(location) = location {
            record_position_changes_for_text_replacement(
                location,
                old,
                &text,
                cursor_position_changes,
            );
        }
        *old = text;
        Ok(())
    }

    pub(crate) fn capture_text_before_subtree_removal(
        &self,
        root: NodeId,
        change_index_at_removal: usize,
        removed: &mut HashMap<NodeId, (usize, String)>,
    ) {
        if !self.node(root).is_some_and(|n| n.kind().is_block()) {
            return;
        }
        for n in self.walk_with(vec![root], super::WalkStep::Descend) {
            if let Ok(block) = TextBlock::new(self, n.id()) {
                removed
                    .entry(n.id())
                    .or_insert_with(|| (change_index_at_removal, block.text_in_cursor_units()));
            }
        }
    }

    pub(crate) fn finalize_position_changes_for_removed_blocks(
        &self,
        removed: &mut HashMap<NodeId, (usize, String)>,
        changes: &mut Vec<Change>,
    ) {
        if removed.is_empty() {
            return;
        }
        // Inserts that repopulate a restored block would move its old caret
        // twice. Compare that block's contents across the move instead.
        let mut index = 0;
        changes.retain(|change| {
            let keep = match change {
                Change::Insert { block, .. } | Change::Delete { block, .. } => removed
                    .get(block)
                    .is_none_or(|(change_index_at_removal, _)| index < *change_index_at_removal),
                _ => true,
            };
            index += 1;
            keep
        });
        let start = |block| crate::TextBlockPosition {
            block,
            offset: 0,
            affinity: Affinity::Downstream,
        };
        let fallback = self
            .walk()
            .find(|n| n.kind().is_text_block())
            .map(|n| start(n.id()));
        let mut deleted_block_changes = Vec::new();
        for (block, (_, text_before_removal)) in removed.drain() {
            if let Ok(restored) = TextBlock::new(self, block) {
                record_position_changes_for_text_replacement(
                    start(block),
                    &text_before_removal,
                    &restored.text_in_cursor_units(),
                    changes,
                );
            } else {
                deleted_block_changes.push(Change::RemoveBlock {
                    block,
                    into: fallback,
                });
            }
        }
        changes.extend(deleted_block_changes);
    }

    fn text_mut(&mut self, id: NodeId) -> Option<&mut String> {
        match &mut self.arena.get_mut(id)?.kind {
            NodeKind::Text(kind::Text(text))
            | NodeKind::Code(kind::Code(text))
            | NodeKind::CodeBlock(kind::CodeBlock { code: text, .. }) => Some(text),
            _ => None,
        }
    }

    // At block end, the position resolver falls back to the last inline leaf.
    // A downstream caret there types outside its enclosing marks.
    fn trailing_mark(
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

    fn format_inline_range(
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

    fn link_range(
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

    fn split_inlines_at(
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

    fn split_inline_leaf(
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

    /// Normalize the edited inline tree bottom-up, leaving opaque image
    /// descriptions untouched. The left text keeps its ID when merging.
    fn normalize(&mut self, block: NodeId) {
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

    fn split_inline_block(&mut self, at: crate::TextBlockPosition) -> Result<NodeId, EditError> {
        let point = at.to_node_position(self)?;
        if !matches!(
            self.live(at.block).kind,
            NodeKind::Paragraph(_) | NodeKind::Heading(_)
        ) {
            return Err(EditError::IncompatibleBlockContents);
        }
        Ok(self.split_paragraph(at.block, point)?)
    }

    fn split_paragraph(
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

    fn join_contents(&mut self, left: NodeId, right: NodeId) {
        if let Some(text) = self.text_mut(right) {
            let suffix = std::mem::take(text);
            self.text_mut(left).unwrap().push_str(&suffix);
        } else {
            self.move_suffix(right, 0, left);
        }
        self.remove_node(right).unwrap();
    }

    fn exit_code_block(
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

    fn convert_to_code_block(&mut self, block: NodeId) -> Result<(), EditError> {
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

    fn set_block_kind(&mut self, block: NodeId, kind: BlockKind) -> Result<(), EditError> {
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

    fn require_inline_block(&self, id: NodeId) -> Result<(), EditError> {
        match self.node(id).ok_or(PositionError::NodeNotFound(id))?.kind() {
            NodeKind::Paragraph(_) | NodeKind::Heading(_) => Ok(()),
            _ => Err(EditError::IncompatibleBlockContents),
        }
    }

    fn require_paragraph(&self, id: NodeId) -> Result<(), EditError> {
        match self.node(id).ok_or(PositionError::NodeNotFound(id))?.kind() {
            NodeKind::Paragraph(_) => Ok(()),
            _ => Err(EditError::ExpectedParagraph(id)),
        }
    }

    /// Joins consecutive sibling bullet lists, retaining item IDs and order.
    /// Maps removed list IDs to the surviving list for whole-block selections.
    pub fn merge_adjacent_bullet_lists(&mut self) -> HashMap<NodeId, NodeId> {
        let bullet = |id| {
            matches!(
                self.live(id).kind,
                NodeKind::List(kind::List {
                    kind: crate::ListKind::Bullet,
                    ..
                })
            )
        };
        let parents: Vec<_> = std::iter::once(None)
            .chain(self.walk().map(|node| Some(node.id())))
            .filter(|&parent| {
                self.siblings(parent)
                    .windows(2)
                    .any(|pair| bullet(pair[0]) && bullet(pair[1]))
            })
            .collect();

        let mut merged = HashMap::new();
        for parent in parents {
            let mut first = None;
            for id in self.siblings(parent).to_vec() {
                let NodeKind::List(kind::List {
                    kind: crate::ListKind::Bullet,
                    tight,
                }) = self.live(id).kind
                else {
                    first = None;
                    continue;
                };
                let Some(target) = first else {
                    first = Some(id);
                    continue;
                };
                // Preserve paragraph spacing if any of the lists was loose.
                if let NodeKind::List(list) = &mut self.live_mut(target).kind {
                    list.tight &= tight;
                }
                self.move_suffix(id, 0, target);
                self.arena.remove(id).expect("sibling list is live");
                merged.insert(id, target);
            }
            self.siblings_mut(parent)
                .retain(|id| !merged.contains_key(id));
        }
        merged
    }

    fn indent_item(&mut self, item: NodeId) -> Result<(), EditError> {
        let list = self.item_list(item)?;
        let previous = self
            .surrounding_siblings(item)
            .0
            .last()
            .copied()
            .ok_or(EditError::CannotMoveListItem(item))?;
        let nested = self.nested_list(previous, list)?;
        self.move_item(item, list, nested, self.live(nested).children.len());
        if let Some(index) = self
            .live(item)
            .children
            .iter()
            .position(|&child| matches!(self.live(child).kind, NodeKind::List(_)))
        {
            let child_list = self.live(item).children[index];
            // Keep the child list and everything after it at their original depth.
            self.move_suffix(item, index, previous);
            if self.live(child_list).kind == self.live(nested).kind {
                self.move_suffix(child_list, 0, nested);
                self.remove_node(child_list)
                    .expect("the empty list is live");
            }
        }
        Ok(())
    }

    fn outdent_item(&mut self, item: NodeId) -> Result<(), EditError> {
        let list = self.item_list(item)?;
        let parent_item = self
            .live(list)
            .parent
            .ok_or(EditError::CannotMoveListItem(item))?;
        let outer = self.item_list(parent_item)?;
        // Keep content after the lifted item after it in document order.
        let tail = self.index_of(item) + 1;
        if tail < self.live(list).children.len() {
            let nested = self.nested_list(item, list)?;
            self.move_suffix(list, tail, nested);
        }
        self.move_suffix(parent_item, self.index_of(list) + 1, item);
        self.move_item(item, list, outer, self.index_of(parent_item) + 1);
        if self.live(list).children.is_empty() {
            self.remove_node(list).expect("the empty list is live");
        }
        Ok(())
    }

    fn split_list_item_before(&mut self, child: NodeId) -> Result<NodeId, EditError> {
        let item = self
            .node(child)
            .and_then(|n| n.parent())
            .ok_or(EditError::CannotMoveListItem(child))?;
        self.item_list(item)?;
        let next = self.sibling_block(item, true, kind::ListItem.into())?;
        self.move_suffix(item, self.index_of(child), next);
        Ok(next)
    }

    fn unwrap_list_item(&mut self, item: NodeId) -> Result<(), EditError> {
        self.item_list(item)?;
        self.lift(item)?;
        // The item is now between the two halves of its former list. Unwrap
        // its blocks in order, including any nested list following the caret.
        let parent = self.live(item).parent;
        let index = self.index_of(item);
        for child in self.live(item).children.clone().into_iter().rev() {
            self.relocate(child, parent, index);
        }
        self.remove_node(item).unwrap();
        Ok(())
    }

    fn item_list(&self, item: NodeId) -> Result<NodeId, EditError> {
        let node = self.node(item).ok_or(PositionError::NodeNotFound(item))?;
        if !node.is_kind(kind::ListItem) {
            return Err(EditError::CannotMoveListItem(item));
        }
        Ok(node.parent.expect("list items have a list parent"))
    }

    fn nested_list(&mut self, item: NodeId, list: NodeId) -> Result<NodeId, DocumentError> {
        use crate::ListKind;
        let NodeKind::List(kind::List { kind, tight }) = self.live(list).kind else {
            unreachable!("list items have a list parent")
        };
        if let Some(&last) = self.live(item).children.last()
            && let NodeKind::List(kind::List { kind: existing, .. }) = self.live(last).kind
            && std::mem::discriminant(&existing) == std::mem::discriminant(&kind)
        {
            return Ok(last);
        }
        let kind = match kind {
            ListKind::Bullet => ListKind::Bullet,
            ListKind::Ordered { .. } => ListKind::Ordered { start: 1 },
        };
        self.insert_child(
            item,
            self.live(item).children.len(),
            kind::List { kind, tight }.into(),
        )
    }

    fn move_item(&mut self, item: NodeId, from: NodeId, to: NodeId, index: usize) {
        let old_index = self.index_of(item);
        self.live_mut(from).children.remove(old_index);
        self.live_mut(item).parent = Some(to);
        self.live_mut(to).children.insert(index, item);
    }

    fn lift_from_quote(&mut self, block: NodeId) -> Result<(), EditError> {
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
    fn lift(&mut self, child: NodeId) -> Result<(), DocumentError> {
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

    fn delete_selection(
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

    fn insert_fragment(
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

    fn append_existing_block(&mut self, parent: NodeId, block: NodeId) -> Result<(), EditError> {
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

    fn sibling_block(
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
    fn move_suffix(&mut self, from: NodeId, index: usize, to: NodeId) {
        let suffix = self.live_mut(from).children.split_off(index);
        for &id in &suffix {
            self.live_mut(id).parent = Some(to);
        }
        self.live_mut(to).children.extend(suffix);
    }

    fn relocate(&mut self, id: NodeId, parent: Option<NodeId>, index: usize) {
        let old = self.live(id).parent;
        let from = self.index_of(id);
        self.siblings_mut(old).remove(from);
        self.live_mut(id).parent = parent;
        self.siblings_mut(parent).insert(index, id);
    }

    fn siblings(&self, parent: Option<NodeId>) -> &[NodeId] {
        parent.map_or(self.blocks(), |id| self.live(id).children())
    }

    fn siblings_mut(&mut self, parent: Option<NodeId>) -> &mut Vec<NodeId> {
        match parent {
            None => &mut self.blocks,
            Some(id) => &mut self.live_mut(id).children,
        }
    }

    fn index_of(&self, id: NodeId) -> usize {
        self.siblings(self.live(id).parent)
            .iter()
            .position(|&child| child == id)
            .unwrap()
    }

    fn surrounding_siblings(&self, id: NodeId) -> (&[NodeId], &[NodeId]) {
        let (before, rest) = self
            .siblings(self.live(id).parent)
            .split_at(self.index_of(id));
        (before, &rest[1..])
    }
}

#[cfg(test)]
mod tests {
    use crate::builder::{document, inline, paragraph, text};
    use crate::kind;
    use crate::{Affinity, Change, Edit, EditError, PositionError, TextBlockPosition};

    #[test]
    fn replacing_image_description_preserves_cursor_positions() {
        let mut description = None;
        let image = kind::Image {
            url: "cat.png".into(),
            title: None,
        };
        let mut doc = document([paragraph([inline(
            image,
            [text("cat").capture(&mut description)],
        )])])
        .unwrap();
        let node = description.unwrap();
        let edit = Edit::ReplaceNodeText {
            node,
            text: "sleeping cat".into(),
        };
        let mut changes = Vec::new();

        doc.apply(edit, &mut changes).unwrap();

        assert_eq!(doc.text_content(node).as_deref(), Some("sleeping cat"));
        assert!(changes.is_empty());
    }

    #[test]
    fn replacing_text_of_removed_node_reports_missing_node() {
        let mut doc = document([paragraph([text("old")])]).unwrap();
        let node = doc.node(doc.blocks()[0]).unwrap().children()[0];
        doc.remove_node(node).unwrap();
        let edit = Edit::ReplaceNodeText {
            node,
            text: "new".into(),
        };

        let result = doc.apply(edit, &mut Vec::new());

        assert!(
            matches!(result, Err(EditError::Position(PositionError::NodeNotFound(id))) if id == node)
        );
    }

    #[test]
    fn document_clone_preserves_node_ids_and_isolates_mutations() {
        let doc = document([paragraph([text("a")])]).unwrap();
        let block = doc.blocks()[0];
        let original_text = doc.node(block).unwrap().children()[0];

        let mut copy = doc.clone();
        let inserted = copy
            .insert_child(block, 1, kind::Text("b".into()).into())
            .unwrap();

        assert_eq!(copy.blocks(), &[block]);
        assert_eq!(
            copy.node(block).unwrap().children(),
            &[original_text, inserted],
        );
        assert_eq!(copy.node(original_text).unwrap().parent(), Some(block));
        assert_eq!(doc.node(block).unwrap().children(), &[original_text]);
        assert!(doc.node(inserted).is_none());
    }

    #[test]
    fn apply_records_split_with_resulting_block_ids() {
        let mut doc = document([paragraph([text("€😀")])]).unwrap();
        let block = doc.blocks()[0];
        let at = TextBlockPosition {
            block,
            offset: 1,
            affinity: Affinity::Downstream,
        };
        let mut cursor_position_changes = Vec::new();

        doc.apply(Edit::SplitParagraph(at), &mut cursor_position_changes)
            .unwrap();

        let [left, right] = doc.blocks() else {
            panic!("split should leave two blocks");
        };
        assert_eq!(*left, block);
        assert!(matches!(
            cursor_position_changes.as_slice(),
            [Change::Split {
                left: recorded_left,
                right: recorded_right,
                offset: 1,
            }] if recorded_left == left && recorded_right == right
        ));
    }
}
