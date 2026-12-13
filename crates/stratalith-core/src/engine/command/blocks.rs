use super::*;
use crate::{NodeId, NodeKind};
use stratalith_document::SplitPlacement;
use stratalith_document::kind;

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
    stage_edit_and_map_caret(base, edit, at)
}

fn stage_edit_and_map_caret(
    document: &Document,
    edit: Edit,
    at: TextBlockPosition,
) -> Result<(Document, TextBlockPosition), EditError> {
    let (doc, changes) = Transaction::new([edit]).stage(document)?;
    let caret = TextBlockPosition {
        affinity: Affinity::Downstream,
        ..at
    };
    let mapped: TextBlockPosition = changes.get_position_after_edits(caret.into())?.into();
    Ok((doc, mapped))
}

pub(super) fn stage_block_exit_on_backspace(
    document: &Document,
    at: TextBlockPosition,
) -> Result<Option<(Document, TextBlockPosition)>, EditError> {
    if at.offset != 0 {
        return Ok(None);
    }
    let block = at.block;
    let Ok(text_block) = TextBlock::new(document, block) else {
        return Ok(None);
    };
    let node = text_block.node();
    if document.blocks() == [block]
        && matches!(node.kind(), NodeKind::Heading(_))
        && text_block.cursor_len() == 0
    {
        return optional_edit(stage_edit_and_map_caret(
            document,
            Edit::ReplaceEmptyBlockWithParagraph(block),
            at,
        ));
    }
    let Some(item) = item_to_unwrap(document, &text_block) else {
        return Ok(None);
    };
    let transaction = Transaction::new([Edit::UnwrapListItem(item)]);
    optional_edit(transaction.stage(document).map(|(doc, _)| (doc, at)))
}

fn item_to_unwrap(document: &Document, text_block: &TextBlock<'_>) -> Option<NodeId> {
    let node = text_block.node();
    let block = node.id();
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
        && text_block.cursor_len() == 0
    {
        return None;
    }
    Some(item)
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
