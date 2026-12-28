use stratalith_core::Command;
use stratalith_document::{
    Affinity, BlockSpan, Document, Edit, ListKind, ListTarget, Node, NodeId, NodeKind,
    SplitPlacement, TextBlock, TextBlockPosition, Transaction, kind,
};
use stratalith_markdown_core::{
    BlockAction, InlineExtension, InlineInput, InlineMatch, InlinePlacement, InlineValue,
    MarkdownError,
};

pub(super) struct Task;

enum Marker {
    Unchecked,
    Checked,
}

impl Marker {
    fn parse(data: &str) -> Option<Self> {
        match data {
            "[ ]" => Some(Self::Unchecked),
            "[x]" | "[X]" => Some(Self::Checked),
            _ => None,
        }
    }

    fn canonical(self) -> &'static str {
        match self {
            Self::Unchecked => "[ ]",
            Self::Checked => "[x]",
        }
    }
}

impl InlineExtension for Task {
    fn id(&self) -> &'static str {
        "gfm.task"
    }
    fn marker(&self) -> char {
        '['
    }

    fn placement(&self, doc: &Document, node: &Node) -> InlinePlacement {
        if let NodeKind::ExtensionInline(value) = node.kind()
            && Marker::parse(&value.data).is_some()
            && let Some(paragraph) = node.parent().and_then(|id| doc.node(id))
            && paragraph.is_kind(kind::Paragraph)
            && paragraph.children().first() == Some(&node.id())
            && let Some(item) = paragraph.parent().and_then(|id| doc.node(id))
            && item.is_kind(kind::ListItem)
            && item.children().first() == Some(&paragraph.id())
        {
            InlinePlacement::Prefix
        } else {
            InlinePlacement::Invalid
        }
    }

    fn activate(&self, data: &str) -> Option<String> {
        let toggled = match Marker::parse(data)? {
            Marker::Unchecked => Marker::Checked,
            Marker::Checked => Marker::Unchecked,
        };
        Some(toggled.canonical().into())
    }

    fn command(&self, doc: &Document, span: BlockSpan, action: BlockAction<'_>) -> Option<Command> {
        let at = span.focus();
        if span.anchor().block != at.block || span.anchor().offset != at.offset {
            return None;
        }
        let paragraph = doc.node(at.block)?;
        if !paragraph.is_kind(kind::Paragraph) {
            return None;
        }
        let parent = paragraph.parent().and_then(|id| doc.node(id));
        let item = parent.filter(|node| node.is_kind(kind::ListItem));
        if item.is_some_and(|node| node.children().first() != Some(&at.block)) {
            return None;
        }
        if let BlockAction::Input(text) = action {
            if parent.is_some_and(|node| {
                !node.is_kind(kind::ListItem) && !node.is_kind(kind::BlockQuote)
            }) {
                return None;
            }
            return shortcut(doc, paragraph, at, text, item.is_none());
        }
        let item = item?;
        let marker = doc.node(*paragraph.children().first()?)?;
        if !matches!(marker.kind(), NodeKind::ExtensionInline(value) if value.id == self.id()) {
            return None;
        }
        match action {
            BlockAction::Enter => {
                let len = TextBlock::new(doc, at.block).ok()?.cursor_len();
                if len == 1 && item.children().len() == 1 {
                    exit(doc, item, marker, at)
                } else if at.offset == len {
                    append(doc, item)
                } else if at.offset > 0 {
                    split(doc, at)
                } else {
                    None
                }
            }
            BlockAction::Backspace if at.offset == 1 => exit(doc, item, marker, at),
            _ => None,
        }
    }

    fn scan(&self, input: &mut InlineInput<'_>) -> Option<InlineMatch> {
        if !input.list_item_start {
            return None;
        }
        let marker = input.source.get(..3)?;
        let rest = &input.source[3..];
        Marker::parse(marker)?;
        if !(rest.is_empty() || rest.starts_with(char::is_whitespace)) {
            return None;
        }
        Some(InlineMatch {
            // The separator belongs to the marker, so deleting the label or
            // typing into a freshly inserted task cannot remove it.
            bytes: marker.len() + usize::from(rest.starts_with(' ')),
            value: InlineValue::Atom(marker.into()),
        })
    }

    fn write(&self, data: &str) -> Result<String, MarkdownError> {
        Marker::parse(data).ok_or(MarkdownError::Unrepresentable("Invalid task marker"))?;
        Ok(format!("{data} "))
    }
}

fn insert_marker(id: NodeId, block: NodeId, marker: Marker) -> Edit {
    Edit::InsertNode {
        id,
        parent: Some(block),
        index: 0,
        kind: kind::ExtensionInline {
            id: Task.id().into(),
            data: marker.canonical().into(),
        }
        .into(),
    }
}

fn after_marker(block: NodeId) -> TextBlockPosition {
    TextBlockPosition {
        block,
        offset: 1,
        affinity: Affinity::Downstream,
    }
}

fn shortcut(
    doc: &Document,
    paragraph: &Node,
    at: TextBlockPosition,
    typed: &str,
    wrap: bool,
) -> Option<Command> {
    let tail = typed.strip_suffix(' ')?;
    if at.offset > 3 || tail.len() > 3 {
        return None;
    }
    let mut prefix = String::new();
    if at.offset > 0 {
        let NodeKind::Text(kind::Text(text)) = doc.node(*paragraph.children().first()?)?.kind()
        else {
            return None;
        };
        prefix.extend(text.chars().take(at.offset));
        if prefix.chars().count() != at.offset {
            return None;
        }
    }
    prefix.push_str(tail);
    let marker = match prefix.as_str() {
        "[]" => Marker::Unchecked,
        value => Marker::parse(value)?,
    };
    let mut edits = Vec::new();
    if at.offset > 0 {
        edits.push(Edit::Delete(BlockSpan::new(
            TextBlockPosition { offset: 0, ..at },
            at,
        )));
    }
    edits.push(insert_marker(
        doc.unissued_node_ids().next()?,
        at.block,
        marker,
    ));
    if wrap {
        edits.push(Edit::WrapInList {
            block: at.block,
            list: ListTarget::New(ListKind::Bullet),
        });
    }
    Some(Command::ApplyTransaction {
        transaction: Transaction::new(edits),
        caret: after_marker(at.block),
    })
}

fn exit(doc: &Document, item: &Node, marker: &Node, at: TextBlockPosition) -> Option<Command> {
    let list = doc.node(item.parent()?)?;
    if list
        .parent()
        .and_then(|id| doc.node(id))
        .is_some_and(|node| node.is_kind(kind::ListItem))
    {
        return Some(Command::OutdentListItem);
    }
    Some(Command::ApplyTransaction {
        transaction: Transaction::new([
            Edit::RemoveNode(marker.id()),
            Edit::UnwrapListItem(item.id()),
        ]),
        caret: TextBlockPosition {
            offset: 0,
            affinity: Affinity::Downstream,
            ..at
        },
    })
}

// Keep existing children under their parent when continuing a task list.
fn append(doc: &Document, item: &Node) -> Option<Command> {
    let list = doc.node(item.parent()?)?;
    let index = list.children().iter().position(|id| *id == item.id())? + 1;
    let mut ids = doc.unissued_node_ids();
    let new_item = ids.next()?;
    let block = ids.next()?;
    Some(Command::ApplyTransaction {
        transaction: Transaction::new([
            Edit::InsertNode {
                parent: Some(list.id()),
                index,
                id: new_item,
                kind: kind::ListItem.into(),
            },
            Edit::InsertNode {
                parent: Some(new_item),
                index: 0,
                id: block,
                kind: kind::Paragraph.into(),
            },
            insert_marker(ids.next()?, block, Marker::Unchecked),
        ]),
        caret: after_marker(block),
    })
}

fn split(doc: &Document, mut at: TextBlockPosition) -> Option<Command> {
    at.affinity = Affinity::Downstream;
    let split = || Edit::SplitBlock {
        at,
        placement: SplitPlacement::NewListItem,
    };
    // Splitting nested formatting may allocate multiple nodes before the new item.
    let (preview, changes) = Transaction::new([split()]).stage(doc).ok()?;
    let next = changes
        .map_selection(BlockSpan::caret(at))
        .ok()?
        .focus()
        .block;
    let marker = insert_marker(preview.unissued_node_ids().next()?, next, Marker::Unchecked);
    Some(Command::ApplyTransaction {
        transaction: Transaction::new([split(), marker]),
        caret: after_marker(next),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Gfm;
    use stratalith_core::EditorEngine;
    use stratalith_markdown_core::Markdown;

    #[test]
    fn leaving_the_last_empty_task_allows_immediate_export() {
        let md = Markdown::builder().plugin(Gfm).build().unwrap();
        let doc = md.parse("- [x] done\n- [ ] ").unwrap();
        let block = doc
            .walk()
            .filter(|node| node.is_kind(kind::Paragraph))
            .last()
            .unwrap()
            .id();
        let mut editor = EditorEngine::new(doc, BlockSpan::caret(after_marker(block))).unwrap();

        let command = md
            .command(&editor, editor.selection(), BlockAction::Enter)
            .unwrap();
        editor.execute(command, editor.selection(), None).unwrap();
        let output = md.serialize(editor.document()).unwrap();

        assert_eq!(output.trim_end(), "- [x] done");
    }

    #[test]
    fn enter_preserves_the_parent_subtree_and_starts_an_unchecked_sibling() {
        let md = Markdown::builder().plugin(Gfm).build().unwrap();
        let original = "- [x] 親\n  - [x] 子\n    - [ ] 孫\n- [ ] 後\n";
        let doc = md.parse(original).unwrap();
        let block = doc
            .walk()
            .find(|n| n.is_kind(kind::Paragraph))
            .unwrap()
            .id();
        let at = TextBlockPosition {
            block,
            offset: 2,
            affinity: Affinity::Upstream,
        };
        let mut editor = EditorEngine::new(doc, BlockSpan::caret(at)).unwrap();

        let command = md
            .command(&editor, editor.selection(), BlockAction::Enter)
            .unwrap();
        editor.execute(command, editor.selection(), None).unwrap();
        let inserted = md.serialize(editor.document()).unwrap();
        editor
            .execute(Command::Undo, editor.selection(), None)
            .unwrap();
        let restored = md.serialize(editor.document()).unwrap();

        assert_eq!(
            inserted,
            "- [x] 親\n  - [x] 子\n    - [ ] 孫\n- [ ] \n- [ ] 後\n"
        );
        assert_eq!(restored, original);
    }

    #[test]
    fn splitting_an_item_keeps_completion_only_on_the_original_text() {
        let md = Markdown::builder().plugin(Gfm).build().unwrap();
        let doc = md.parse("- [x] 前後").unwrap();
        let block = doc
            .walk()
            .find(|n| n.is_kind(kind::Paragraph))
            .unwrap()
            .id();
        let at = TextBlockPosition {
            block,
            offset: 2,
            affinity: Affinity::Upstream,
        };
        let mut editor = EditorEngine::new(doc, BlockSpan::caret(at)).unwrap();

        let command = md
            .command(&editor, editor.selection(), BlockAction::Enter)
            .unwrap();
        editor.execute(command, editor.selection(), None).unwrap();
        let output = md.serialize(editor.document()).unwrap();

        assert_eq!(output, "- [x] 前\n- [ ] 後\n");
        assert_eq!(editor.view().selection_positions().focus().offset, 1);
    }
}
