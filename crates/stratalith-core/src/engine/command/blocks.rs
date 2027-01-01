use super::{Direction, selected_endpoints};
use crate::collaboration::MappedDocument;
use crate::engine::{EditStep, issue_operation_id, view::caret_in};
use crate::{
    Affinity, BlockSpan, Document, Edit, EditError, EditorEngine, EditorError, NodeId, NodeKind,
    Selection, TextBlockPosition, Transaction,
};
use stratalith_document::{SplitPlacement, TextBlock, kind};

impl EditorEngine {
    /// Return the top-level blocks covered by either kind of selection, in document order.
    ///
    /// ```
    /// use stratalith_core::{builder::*, Affinity, BlockSpan, EditorEngine, TextBlockPosition};
    /// let doc = document([paragraph([]), paragraph([]), paragraph([])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    /// let [a, b] = [doc.blocks()[1], doc.blocks()[2]];
    /// let editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
    /// let selection = editor.view().track_blocks(b, a)?;
    ///
    /// let range = editor.selected_block_range(selection)?;
    ///
    /// assert_eq!(range, 1..3);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn selected_block_range(
        &self,
        selection: Selection,
    ) -> Result<std::ops::Range<usize>, EditorError> {
        let doc = &self.document;
        let [a, b] = match selection {
            Selection::Block(range) => self.view().resolve_blocks(range)?,
            Selection::Text(_) => {
                let span = self.view().resolve_selection(selection)?;
                let root = |at: TextBlockPosition| {
                    doc.find_ancestor_or_self(at.block, |n| n.parent().is_none())
                        .map(|n| n.id())
                        .map_err(EditError::from)
                };
                [root(span.anchor())?, root(span.focus())?]
            }
        };
        let a = siblings_and_index(doc, a).1;
        let b = siblings_and_index(doc, b).1;
        Ok(a.min(b)..a.max(b) + 1)
    }

    pub(super) fn move_blocks(
        &mut self,
        gap: usize,
        selection: Selection,
        accepts: &impl Fn(&Document, &mut Document) -> bool,
    ) -> Result<(), EditorError> {
        let doc = &self.document;
        let std::ops::Range { start, end } = self.selected_block_range(selection)?;
        if (start..=end).contains(&gap) {
            return Ok(());
        }
        let (mut after, _) = Transaction::new([Edit::MoveBlocks {
            first: doc.blocks()[start],
            count: end - start,
            gap,
        }])
        .stage(doc)?;
        let merged = after.merge_adjacent_bullet_lists();
        if !accepts(doc, &mut after) {
            return Ok(());
        }
        let next_selection = if let Selection::Block(range) = selection {
            let [anchor, focus] = self
                .view()
                .resolve_blocks(range)?
                .map(|id| merged.get(&id).copied().unwrap_or(id));
            self.view().track_blocks(anchor, focus)?
        } else {
            selection
        };
        let id = issue_operation_id(self.writer, &mut self.clock)?;
        let before = MappedDocument::new(doc, &self.replica.ids);
        let (operation, _) = self
            .replica
            .prepare_local_patch(id, before, &after, None, None)?;
        let before = self.capture_selection(selection);
        self.replica.apply(&mut self.document, &operation)?;
        self.record_edit(id, before, self.capture_selection(next_selection), None);
        Ok(())
    }
}

pub(super) fn replace_blocks(
    doc: &Document,
    anchor: NodeId,
    focus: NodeId,
    fragment: Option<Document>,
) -> Result<Vec<EditStep>, EditError> {
    let roots = doc.blocks();
    let a = siblings_and_index(doc, anchor).1;
    let b = siblings_and_index(doc, focus).1;
    let (start, end) = (a.min(b), a.max(b));
    let mut edits: Vec<_> = roots[start..=end]
        .iter()
        .copied()
        .map(Edit::RemoveNode)
        .collect();
    if fragment.is_none() {
        let next = roots.get(end + 1).and_then(|&id| caret_in(doc, id));
        let previous = roots[..start]
            .last()
            .and_then(|&id| caret_in(doc, id))
            .map(|mut at| {
                at.offset = TextBlock::new(doc, at.block).unwrap().cursor_len();
                at.affinity = Affinity::Upstream;
                at
            });
        if let Some(at) = next.or(previous) {
            let (document, _) = Transaction::new(edits).stage(doc)?;
            return Ok(vec![EditStep::standalone(document, BlockSpan::caret(at))]);
        }
    }
    let id = roots[start];
    edits.push(Edit::InsertNode {
        id,
        parent: None,
        index: start,
        kind: kind::Paragraph.into(),
    });
    let target = BlockSpan::caret(TextBlockPosition {
        block: id,
        offset: 0,
        affinity: Affinity::Downstream,
    });
    if let Some(fragment) = fragment {
        edits.push(Edit::InsertFragment { target, fragment });
    }
    let (document, changes) = Transaction::new(edits).stage(doc)?;
    let after = match changes.changes().last() {
        Some(stratalith_document::Change::InsertFragment { caret, .. }) => BlockSpan::caret(*caret),
        _ => target,
    };
    Ok(vec![EditStep::standalone(document, after)])
}

// Copy complete subtrees with fresh IDs. A paste can join a boundary paragraph
// or append a trailing blank line after a rule, changing the restored version.
pub(super) fn replace_range(
    doc: &Document,
    range: std::ops::Range<usize>,
    fragment: &Document,
) -> Result<Vec<EditStep>, EditError> {
    use stratalith_document::{DocumentError, PositionError};
    let removed = doc
        .blocks()
        .get(range.clone())
        .ok_or(PositionError::InvalidBlockSelection)?;
    if removed.is_empty() && fragment.blocks().is_empty() {
        return Ok(Vec::new());
    }
    let mut edits: Vec<_> = removed
        .iter()
        .rev()
        .copied()
        .map(Edit::RemoveNode)
        .collect();
    let mut fresh = doc.unissued_node_ids();
    let mut stack: Vec<_> = fragment
        .blocks()
        .iter()
        .enumerate()
        .rev()
        .map(|(index, &id)| (id, None, range.start + index))
        .collect();
    while let Some((source, parent, index)) = stack.pop() {
        let node = fragment.node(source).unwrap();
        let id = fresh.next().ok_or(DocumentError::NodeIdExhausted)?;
        edits.push(Edit::InsertNode {
            id,
            parent,
            index,
            kind: node.kind().clone(),
        });
        stack.extend(
            node.children()
                .iter()
                .enumerate()
                .rev()
                .map(|(index, &child)| (child, Some(id), index)),
        );
    }
    let (mut document, _) = Transaction::new(edits).stage(doc)?;
    let roots = document.blocks();
    let mut caret = None;
    let mut reached_start = false;
    for node in document.walk() {
        reached_start |= roots.get(range.start) == Some(&node.id());
        if node.kind().is_text_block() {
            caret = Some(TextBlockPosition {
                block: node.id(),
                offset: 0,
                affinity: Affinity::Downstream,
            });
            if reached_start {
                break;
            }
        }
    }
    let at = if let Some(at) = caret {
        at
    } else {
        // Removing the last editable subtree still needs a place to type.
        let block = fresh.next().ok_or(DocumentError::NodeIdExhausted)?;
        let insert = Edit::InsertNode {
            id: block,
            parent: None,
            index: roots.len(),
            kind: kind::Paragraph.into(),
        };
        Transaction::new([insert]).apply(&mut document, None)?;
        TextBlockPosition {
            block,
            offset: 0,
            affinity: Affinity::Downstream,
        }
    };
    Ok(vec![EditStep::standalone(document, BlockSpan::caret(at))])
}

pub(super) fn clear_document(document: &Document) -> Result<Vec<EditStep>, EditError> {
    let Some(&first) = document.blocks().first() else {
        return Ok(Vec::new());
    };
    if document.blocks() == [first]
        && document
            .node(first)
            .is_some_and(|node| node.is_kind(kind::Paragraph) && node.children().is_empty())
    {
        return Ok(Vec::new());
    }
    let remove = document.blocks().iter().copied().map(Edit::RemoveNode);
    let insert = Edit::InsertNode {
        id: first,
        parent: None,
        index: 0,
        kind: kind::Paragraph.into(),
    };
    let (document, _) = Transaction::new(remove.chain([insert])).stage(document)?;
    let caret = BlockSpan::caret(TextBlockPosition {
        block: first,
        offset: 0,
        affinity: Affinity::Downstream,
    });
    Ok(vec![EditStep::standalone(document, caret)])
}

pub(super) fn stage_paragraph_break(
    document: &Document,
    selection: BlockSpan,
) -> Result<(Document, TextBlockPosition), EditError> {
    let [at, end] = selected_endpoints(document, selection)?;
    // The deletion can remove a container, changing which split is appropriate.
    let deleted = if at != end {
        Some(
            Transaction::new([Edit::Delete(selection)])
                .stage(document)?
                .0,
        )
    } else {
        None
    };
    let base = deleted.as_ref().unwrap_or(document);
    let block = at.block;
    let text_block = TextBlock::new(base, block)?;
    let empty = text_block.cursor_len() == 0;
    let parent = text_block.node().parent();
    let edit = if let Some(item) = parent_list_item(base, block) {
        let list = base.node(item).unwrap().parent().unwrap();
        if empty && base.node(item).unwrap().children() == [block] {
            if parent_list_item(base, list).is_some() {
                Edit::OutdentListItem(item)
            } else {
                Edit::UnwrapListItem(item)
            }
        } else {
            Edit::SplitBlock {
                at,
                placement: SplitPlacement::NewListItem,
            }
        }
    } else if matches!(
        parent.map(|id| base.node(id).unwrap().kind()),
        Some(NodeKind::BlockQuote(_))
    ) {
        if empty {
            Edit::LiftFromQuote(block)
        } else if at.offset == 0 {
            Edit::InsertParagraphBefore {
                block,
                outside_quote: true,
            }
        } else {
            Edit::SplitBlock {
                at,
                placement: SplitPlacement::OutsideQuote,
            }
        }
    } else if at.offset == 0 && matches!(text_block.node().kind(), NodeKind::Heading(_)) {
        if empty {
            Edit::SetParagraph(block)
        } else {
            Edit::InsertParagraphBefore {
                block,
                outside_quote: false,
            }
        }
    } else {
        Edit::SplitBlock {
            at,
            placement: SplitPlacement::Sibling,
        }
    };
    stage_edits_and_map_caret(base, [edit], at)
}

pub(super) fn list_split_depth(before: &Document, step: &EditStep) -> Option<usize> {
    let block = step.after.focus().block;
    parent_list_item(&step.document, block)?;
    if before.node(block).is_some() {
        return None;
    }
    // Only nodes spanning the cut were duplicated. Existing siblings, even
    // identical links or adjacent code spans, keep their IDs.
    let mut node = step.document.node(block)?;
    let mut depth = 0;
    while let Some(&child) = node.children().first() {
        if before.node(child).is_some() {
            break;
        }
        depth += 1;
        node = step.document.node(child)?;
    }
    Some(depth)
}

pub(super) fn rejoin_list_item(
    document: &Document,
    at: TextBlockPosition,
    depth: usize,
) -> Result<Vec<EditStep>, EditError> {
    let item =
        parent_list_item(document, at.block).ok_or(EditError::CannotMoveListItem(at.block))?;
    let (after, caret) =
        stage_edits_and_map_caret(document, [Edit::JoinListItem { item, depth }], at)?;
    let mut step = EditStep::standalone(after, BlockSpan::caret(caret));
    step.track_suffix(at, at);
    Ok(vec![step])
}

fn stage_edits_and_map_caret(
    document: &Document,
    edits: impl IntoIterator<Item = Edit>,
    at: TextBlockPosition,
) -> Result<(Document, TextBlockPosition), EditError> {
    let (doc, changes) = Transaction::new(edits).stage(document)?;
    let caret = TextBlockPosition {
        affinity: Affinity::Downstream,
        ..at
    };
    let mapped: TextBlockPosition = changes.get_position_after_edits(caret.into())?.into();
    Ok((doc, mapped))
}

// A block boundary need not be a text join. In particular, joining into a
// code block would change its source, and joining through a table can drop cells.
pub(super) fn remove_empty_neighbor(
    doc: &Document,
    at: TextBlockPosition,
    direction: &Direction,
) -> Option<(Document, TextBlockPosition)> {
    let current = doc.node(at.block)?;
    let empty = |id| {
        doc.node(id).is_some_and(|n| n.is_kind(kind::Paragraph))
            && TextBlock::new(doc, id).is_ok_and(|block| block.cursor_len() == 0)
    };
    let remove = |id, caret| {
        let (after, _) = Transaction::new([Edit::RemoveNode(id)]).stage(doc).ok()?;
        Some((after, caret))
    };
    if !empty(at.block) {
        if matches!(current.kind(), NodeKind::CodeBlock(_))
            && let Some(next) = adjacent_block(doc, at.block, direction)
            && empty(next)
        {
            return remove(next, at);
        }
        return None;
    }
    // Only remove the current paragraph if its container retains a child.
    let (siblings, index) = siblings_and_index(doc, at.block);
    let forward = matches!(direction, Direction::Forward) && index + 1 < siblings.len();
    let mut target = if forward {
        *siblings.get(index + 1)?
    } else {
        *siblings[..index].last()?
    };
    if doc.node(target)?.is_kind(kind::Paragraph) {
        return None;
    }
    while !doc.node(target)?.kind().is_text_block() {
        let children = doc.node(target)?.children();
        target = if forward {
            *children.first()?
        } else {
            *children.last()?
        };
    }
    let caret = if forward {
        TextBlockPosition {
            block: target,
            offset: 0,
            affinity: Affinity::Downstream,
        }
    } else {
        TextBlockPosition {
            block: target,
            offset: TextBlock::new(doc, target).ok()?.cursor_len(),
            affinity: Affinity::Upstream,
        }
    };
    remove(at.block, caret)
}

pub(super) fn stage_block_exit_on_delete(
    document: &Document,
    at: TextBlockPosition,
    direction: &Direction,
) -> Option<(Document, TextBlockPosition)> {
    let block = at.block;
    let node = document.node(block)?;
    if let NodeKind::CodeBlock(kind::CodeBlock { code, .. }) = node.kind()
        && code.is_empty()
    {
        return stage_edits_and_map_caret(
            document,
            [Edit::ReplaceEmptyBlockWithParagraph(block)],
            at,
        )
        .ok();
    }
    if at.offset != 0 || matches!(direction, Direction::Forward) {
        return None;
    }
    // A bare Markdown bullet has no paragraph for the usual block join.
    let (siblings, index) = siblings_and_index(document, block);
    if node.is_kind(kind::Paragraph)
        && let Some(&previous) = siblings[..index].last()
        && let Some(list) = document.node(previous)
        && matches!(
            list.kind(),
            NodeKind::List(kind::List {
                kind: crate::ListKind::Bullet,
                ..
            })
        )
        && let Some(&last) = list.children().last()
        && document.node(last)?.children().is_empty()
    {
        let target = if list.children().len() == 1 {
            previous
        } else {
            last
        };
        let (doc, _) = Transaction::new([Edit::RemoveNode(target)])
            .stage(document)
            .ok()?;
        return Some((doc, at));
    }
    if document.blocks() == [block]
        && matches!(node.kind(), NodeKind::Heading(_))
        && TextBlock::new(document, block).ok()?.cursor_len() == 0
    {
        return stage_edits_and_map_caret(
            document,
            [Edit::ReplaceEmptyBlockWithParagraph(block)],
            at,
        )
        .ok();
    }
    let item = parent_list_item(document, block)?;
    let item_node = document.node(item)?;
    let list = item_node.parent()?;
    if !node.is_kind(kind::Paragraph) || item_node.children().first() != Some(&block) {
        return None;
    }
    let items = document.node(list)?.children();
    if parent_list_item(document, list).is_some()
        && items.len() > 1
        && items.first() == Some(&item)
        && TextBlock::new(document, block).ok()?.cursor_len() == 0
    {
        return None;
    }
    let (doc, _) = Transaction::new([Edit::UnwrapListItem(item)])
        .stage(document)
        .ok()?;
    Some((doc, at))
}

pub(super) fn range_to_join_adjacent_blocks(
    document: &Document,
    at: TextBlockPosition,
    direction: &Direction,
) -> Option<BlockSpan> {
    let inline_block = |id| {
        matches!(
            document.node(id).unwrap().kind(),
            NodeKind::Paragraph(_) | NodeKind::Heading(_)
        )
    };
    if !inline_block(at.block) {
        return None;
    }
    let mut target = adjacent_block(document, at.block, direction)?;
    while !inline_block(target) {
        let children = document.node(target)?.children();
        target = *match direction {
            Direction::Backward => children.last(),
            Direction::Forward => children.first(),
        }?;
    }
    let offset = match direction {
        Direction::Backward => TextBlock::new(document, target).ok()?.cursor_len(),
        Direction::Forward => 0,
    };
    Some(BlockSpan::new(
        at,
        TextBlockPosition {
            block: target,
            offset,
            ..at
        },
    ))
}

pub(super) fn adjacent_block(
    document: &Document,
    mut outer: NodeId,
    direction: &Direction,
) -> Option<NodeId> {
    loop {
        let (siblings, index) = siblings_and_index(document, outer);
        let neighbor = match direction {
            Direction::Backward => siblings[..index].last(),
            Direction::Forward => siblings.get(index + 1),
        };
        if let Some(id) = neighbor {
            return Some(*id);
        }
        outer = document.node(outer)?.parent()?;
    }
}

pub(super) fn parent_list_item(doc: &Document, block: NodeId) -> Option<NodeId> {
    let parent = doc.node(doc.node(block)?.parent()?)?;
    parent.is_kind(kind::ListItem).then_some(parent.id())
}

pub(super) fn siblings_and_index(doc: &Document, block: NodeId) -> (&[NodeId], usize) {
    let siblings = doc
        .node(block)
        .unwrap()
        .parent()
        .map_or(doc.blocks(), |p| doc.node(p).unwrap().children());
    (
        siblings,
        siblings.iter().position(|&id| id == block).unwrap(),
    )
}
