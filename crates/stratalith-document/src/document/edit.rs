use super::{Document, DocumentError, NodeId, TextBlock};
use crate::kind;
use crate::{
    Affinity, BlockKind, BlockSpan, Change, CursorKind, Edit, EditError, InlineFormat, InlineKind,
    NodeKind, PositionError, TextBlockPosition,
};
use std::collections::{HashMap, HashSet};

mod block;
mod formatting;
mod fragment;
mod inline;
mod list;
mod tree;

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
                match &mut self.live_mut(block).kind {
                    NodeKind::ExtensionBlock(extension) => extension.data = data,
                    NodeKind::ExtensionInline(extension) => extension.data = data,
                    _ => return Err(EditError::IncompatibleBlockContents),
                }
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
            Edit::MoveListItem { item, list, gap } => self.move_list_item(item, list, gap)?,
            Edit::MoveListItemToRoot { item, gap } => self.move_list_item_to_root(item, gap)?,
            Edit::NestListItem { item, parent } => self.nest_list_item(item, parent)?,
            Edit::IndentListItem(item) => self.indent_item(item)?,
            Edit::OutdentListItem(item) => self.outdent_item(item)?,
            Edit::JoinListItem { item, depth } => {
                cursor_position_changes.push(self.join_list_item(item, depth)?);
            }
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
            Edit::ToggleFormat { target, style } => {
                let [start, end] = target.ordered_endpoints(self)?;
                self.toggle_format(start, end, style)?;
            }
            Edit::Link { target, url } => {
                let [start, end] = target.ordered_endpoints(self)?;
                self.link_range(start, end, &url)?;
            }
            Edit::SetLink { target, url } => {
                let [start, end] = target.ordered_endpoints(self)?;
                self.set_link(start, end, url)?;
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
