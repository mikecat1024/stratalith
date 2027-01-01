use stratalith_core::{
    Command, Document, EditorEngine, HeadingLevel, NodeKind, Selection, TextBlockPosition, builder,
};
use stratalith_document::{Edit, SplitPlacement, Transaction, kind};

const TITLE: kind::Heading = kind::Heading {
    level: HeadingLevel::H1,
};

pub(super) fn normalize(doc: &Document) -> Option<Transaction> {
    let first = *doc.blocks().first()?;
    let mut edits = Vec::new();
    match doc.node(first)?.kind() {
        NodeKind::Heading(heading) if *heading == TITLE => {}
        NodeKind::Paragraph(_) => edits.push(Edit::SetHeading {
            block: first,
            level: HeadingLevel::H1,
        }),
        _ => edits.push(Edit::InsertNode {
            id: doc.unissued_node_ids().next()?,
            parent: None,
            index: 0,
            kind: TITLE.into(),
        }),
    }
    for node in doc.walk().skip(1) {
        if node.is_kind(TITLE) {
            edits.push(Edit::SetHeading {
                block: node.id(),
                level: HeadingLevel::H2,
            });
        }
    }
    (!edits.is_empty()).then(|| Transaction::new(edits))
}

pub(super) fn repair(editor: &mut EditorEngine) -> Result<(), String> {
    if let Some(transaction) = normalize(editor.document()) {
        editor
            .migrate(transaction)
            .map_err(|error| error.to_string())?;
    }
    Ok(())
}

pub(super) fn command(
    editor: &EditorEngine,
    selection: Selection,
    command: Command,
) -> Result<Command, String> {
    if let Selection::Block(_) = selection {
        let range = editor
            .selected_block_range(selection)
            .map_err(|e| e.to_string())?;
        if range.start == 0 && matches!(command, Command::Backspace | Command::Delete) {
            let fragment = builder::document([builder::text_block(TITLE, [])]).unwrap();
            return Ok(Command::ReplaceBlocks { range, fragment });
        }
        return Ok(command);
    }

    let doc = editor.document();
    let span = editor
        .view()
        .resolve_selection(selection)
        .map_err(|e| e.to_string())?;
    let at = span.focus();
    let collapsed = span.anchor().block == at.block && span.anchor().offset == at.offset;
    if at.block == doc.blocks()[0] {
        return Ok(match command {
            Command::Backspace if collapsed && at.offset == 0 => Command::NoOp,
            Command::Delete if collapsed && at.offset == title_end(doc).offset => Command::NoOp,
            Command::Enter | Command::InsertHardBreak if collapsed && at.offset == 0 => {
                split_title(doc)
            }
            Command::InsertHardBreak => Command::Enter,
            _ => command,
        });
    }
    if matches!(command, Command::Backspace)
        && collapsed
        && at.offset == 0
        && doc.blocks().get(1) == Some(&at.block)
        && doc.node(at.block).unwrap().is_kind(kind::Paragraph)
    {
        return Ok(Command::MoveCaret(title_end(doc)));
    }
    Ok(command)
}

fn title_end(doc: &Document) -> TextBlockPosition {
    let block = doc.blocks()[0];
    TextBlockPosition {
        block,
        offset: stratalith_document::TextBlock::new(doc, block)
            .unwrap()
            .cursor_len(),
        affinity: stratalith_core::Affinity::Upstream,
    }
}

// Enter at offset zero normally inserts a paragraph above a heading.
fn split_title(doc: &Document) -> Command {
    let at = TextBlockPosition {
        block: doc.blocks()[0],
        offset: 0,
        affinity: stratalith_core::Affinity::Downstream,
    };
    Command::ApplyTransaction {
        transaction: Transaction::new([Edit::SplitBlock {
            at,
            placement: SplitPlacement::Sibling,
        }]),
        caret: TextBlockPosition {
            block: doc.unissued_node_ids().next().unwrap(),
            ..at
        },
    }
}
