use crate::markdown::{convert, with_markdown};
#[cfg(feature = "sync")]
mod relay;
use std::{cell::RefCell, time::Duration};
use stratalith_core::{
    Affinity, BlockSpan, Command, Document, EditorEngine, NodeId, Selection, SelectionAction,
    TextBlockPosition, builder,
};

thread_local! { static EDITOR: RefCell<EditorEngine> = RefCell::new(empty_editor()); }

fn empty_editor() -> EditorEngine {
    let document = builder::document([builder::paragraph([])]).unwrap();
    let selection = BlockSpan::caret(TextBlockPosition {
        block: document.blocks()[0],
        offset: 0,
        affinity: Affinity::Downstream,
    });
    let mut editor = EditorEngine::new(document, selection).unwrap();
    editor.set_text_boundary(stratalith::unicode_boundary);
    editor
}

fn blocks(document: &Document) -> impl Iterator<Item = NodeId> + '_ {
    document
        .walk()
        .filter(|node| node.kind().is_block())
        .map(|node| node.id())
}

fn tracked(editor: &EditorEngine, coordinates: [usize; 5]) -> Result<Selection, String> {
    let [a, start, b, end, tag] = coordinates;
    let view = editor.view();
    if tag == 4 && start == 0 && end == 0 {
        let id = |index| {
            blocks(editor.document())
                .nth(index)
                .ok_or("Invalid selection block")
        };
        return view.track_blocks(id(a)?, id(b)?).map_err(|e| e.to_string());
    }
    if tag > 3 {
        return Err("Invalid selection tag".into());
    }
    view.track_selection(selection(editor.document(), coordinates)?)
        .map_err(|e| e.to_string())
}

fn selection(document: &Document, coordinates: [usize; 5]) -> Result<BlockSpan, String> {
    let endpoint = |index, offset, upstream| {
        Ok::<_, String>(TextBlockPosition {
            block: blocks(document)
                .nth(index)
                .ok_or("Invalid selection block")?,
            offset,
            affinity: if upstream {
                Affinity::Upstream
            } else {
                Affinity::Downstream
            },
        })
    };
    let [anchor, start, focus, end, affinity] = coordinates;
    Ok(BlockSpan::new(
        endpoint(anchor, start, affinity & 1 != 0)?,
        endpoint(focus, end, affinity & 2 != 0)?,
    ))
}

#[unsafe(no_mangle)]
extern "C" fn rich_text_state() -> bool {
    convert(|_| Ok(EDITOR.with_borrow(EditorEngine::snapshot)))
}

#[unsafe(no_mangle)]
extern "C" fn restore_rich_text() -> bool {
    convert(|bytes| {
        let mut editor = EditorEngine::from_snapshot(bytes)?;
        editor.set_text_boundary(stratalith::unicode_boundary);
        EDITOR.replace(editor);
        Ok(Vec::new())
    })
}

#[unsafe(no_mangle)]
extern "C" fn document_markdown() -> bool {
    convert(|_| {
        EDITOR.with_borrow(|editor| {
            with_markdown(|markdown| markdown.serialize(editor.document()))
                .map(String::into_bytes)
                .map_err(|error| error.to_string())
        })
    })
}

/// Serializes a range of the current editor document. Coordinates use block preorder.
#[unsafe(no_mangle)]
extern "C" fn selected_markdown(
    anchor: usize,
    start: usize,
    focus: usize,
    end: usize,
    affinity: usize,
    clipboard: bool,
) -> bool {
    convert(|_| {
        EDITOR.with_borrow(|editor| {
            let doc = editor.document();
            let coords = [anchor, start, focus, end, affinity];
            let selected = if affinity == 4 {
                let range = tracked(editor, coords)?;
                with_markdown(|md| md.copy_selection(editor, range))
            } else if clipboard {
                // Copy ranges can include a synthetic unit for an empty heading
                // or a structural block. These are not editable caret positions.
                let range = selection(doc, coords)?;
                with_markdown(|md| md.serialize_selection(doc, range))
            } else {
                let range = selection(doc, coords)?;
                let fragment = doc.extract(range).map_err(|error| error.to_string())?;
                with_markdown(|markdown| markdown.serialize_fragment(&fragment))
            };
            selected
                .map(String::into_bytes)
                .map_err(|error| error.to_string())
        })
    })
}

/// Successful edits return the selection and tree. Sync builds append the first log
/// index and the number of operations committed by this dispatch (u32 LE).
/// A successful no-op returns an empty buffer. Status 2 returns the selection
/// and tree for a caret move. Status 0 indicates an error.
#[unsafe(no_mangle)]
extern "C" fn edit_rich_text(
    op: u32,
    anchor: usize,
    start: usize,
    focus: usize,
    end: usize,
    affinity: usize,
    typing_millis_plus_one: u32,
    target_anchor: usize,
    target_start: usize,
    target_focus: usize,
    target_end: usize,
    target_affinity: usize,
    gap: usize,
) -> u32 {
    let mut moved_caret = false;
    let success = convert(|input| {
        EDITOR.with_borrow_mut(|editor| {
            let dispatch = if matches!(op, 4 | 5) {
                editor.selection()
            } else {
                tracked(editor, [anchor, start, focus, end, affinity])?
            };
            use stratalith_markdown::BlockAction;
            let action = |action| {
                with_markdown(|md| md.command(editor, dispatch, action)).map_err(|e| e.to_string())
            };
            let command = match op {
                0 => action(BlockAction::Input(
                    std::str::from_utf8(input).map_err(|e| e.to_string())?,
                ))?,
                1 => action(BlockAction::Backspace)?,
                2 => action(BlockAction::Delete)?,
                3 => action(BlockAction::Enter)?,
                4 => Command::Undo,
                5 => Command::Redo,
                6 => Command::InsertHardBreak,
                7 => Command::IndentListItem,
                8 => Command::OutdentListItem,
                9 | 10 => {
                    let target = tracked(
                        editor,
                        [
                            target_anchor,
                            target_start,
                            target_focus,
                            target_end,
                            target_affinity,
                        ],
                    )?;

                    let text = std::str::from_utf8(input).map_err(|e| e.to_string())?;
                    if op == 10 {
                        let Some(command) =
                            with_markdown(|markdown| markdown.paste_command(editor, target, text))
                                .map_err(|e| e.to_string())?
                        else {
                            return Ok(Vec::new());
                        };
                        command
                    } else if !text.is_empty() {
                        with_markdown(|md| md.command(editor, target, BlockAction::Input(text)))
                            .map_err(|e| e.to_string())?
                    } else {
                        Command::ReplaceRange {
                            target,
                            text: text.into(),
                        }
                    }
                }
                11 => action(BlockAction::Tab)?,
                12 => Command::ClearDocument,
                13 => action(BlockAction::BackTab)?,
                14 => action(BlockAction::Left)?,
                15 => action(BlockAction::Right)?,
                16 => Command::Select(SelectionAction::ToggleBlock),
                17 => Command::Select(SelectionAction::PreviousBlock),
                18 => Command::Select(SelectionAction::NextBlock),
                19 => Command::Select(SelectionAction::ExtendBlockUp),
                20 => Command::Select(SelectionAction::ExtendBlockDown),
                21 => Command::Select(SelectionAction::Set),
                22 => Command::MoveBlocksUp,
                23 => Command::MoveBlocksDown,
                24 => Command::MoveBlocksTo(gap),
                25 => action(BlockAction::InsertRow(gap))?,
                26 => action(BlockAction::InsertColumn(gap))?,
                27 => action(BlockAction::DeleteRow)?,
                28 => action(BlockAction::DeleteColumn)?,
                29 => action(BlockAction::MoveRow(gap))?,
                30 => action(BlockAction::MoveColumn(gap))?,
                31 => {
                    let caret = editor
                        .view()
                        .resolve_selection(dispatch)
                        .map_err(|e| e.to_string())?
                        .focus();
                    let Some(stratalith_core::NodeKind::CodeBlock(code)) =
                        editor.document().node(caret.block).map(|n| n.kind())
                    else {
                        return Ok(Vec::new());
                    };
                    let value = std::str::from_utf8(input)
                        .map_err(|e| e.to_string())?
                        .trim();
                    let language = (!value.is_empty()).then(|| value.to_owned());
                    if code.language == language {
                        return Ok(Vec::new());
                    }
                    Command::ApplyTransaction {
                        transaction: stratalith_document::Transaction::new([
                            stratalith_document::Edit::SetCodeLanguage {
                                block: caret.block,
                                language,
                            },
                        ]),
                        caret,
                    }
                }
                32 => Command::Select(SelectionAction::SelectAll),
                33 => Command::Select(SelectionAction::ExtendLeft),
                34 => Command::Select(SelectionAction::ExtendRight),
                35 => action(BlockAction::AppendRow)?,
                36 => action(BlockAction::AppendColumn)?,
                37 => Command::Select(SelectionAction::WordLeft),
                38 => Command::Select(SelectionAction::WordRight),
                39 => Command::Select(SelectionAction::ExtendWordLeft),
                40 => Command::Select(SelectionAction::ExtendWordRight),
                41 | 42 => {
                    let direction = if op == 41 {
                        BlockAction::Left
                    } else {
                        BlockAction::Right
                    };
                    let command = action(direction)?;
                    if matches!(
                        command,
                        Command::Select(SelectionAction::Left | SelectionAction::Right)
                    ) {
                        return Ok(Vec::new());
                    }
                    command
                }
                _ => return Err("Unknown rich-text command".into()),
            };
            moved_caret = matches!(command, Command::MoveCaret(_) | Command::Select(_));
            // Zero (also supplied by older JS callers) denotes an isolated edit.
            let typing_at = typing_millis_plus_one
                .checked_sub(1)
                .map(|ms| Duration::from_millis(ms.into()));
            let count = editor
                .execute_with_structure_check(command, dispatch, typing_at, |before, after| {
                    with_markdown(|markdown| markdown.accepts_structure(before, after))
                })
                .map_err(|error| error.to_string())?
                .len();
            if count == 0 {
                return Ok(if moved_caret {
                    editor.snapshot()
                } else {
                    Vec::new()
                });
            }
            let output = editor.snapshot();
            #[cfg(feature = "sync")]
            let output = {
                let mut output = output;
                let first = editor.operations().len() - count;
                output.extend((first as u32).to_le_bytes());
                output.extend((count as u32).to_le_bytes());
                output
            };
            Ok(output)
        })
    });
    match (success, moved_caret) {
        (false, _) => 0,
        (true, false) => 1,
        (true, true) => 2,
    }
}

#[cfg(feature = "sync")]
#[unsafe(no_mangle)]
extern "C" fn start_sharing() -> bool {
    convert(|input| {
        EDITOR.with_borrow_mut(|editor| {
            let writer = input
                .try_into()
                .map_err(|_| "Expected a 16-byte writer ID")?;
            editor.start_sharing(writer).map_err(|e| e.to_string())?;
            Ok(Vec::new())
        })
    })
}

/// An empty buffer marks the current end of the operation log.
#[cfg(feature = "sync")]
#[unsafe(no_mangle)]
extern "C" fn document_operation(index: usize) -> bool {
    convert(|_| {
        Ok(EDITOR.with_borrow(|editor| {
            editor
                .operations()
                .get(index)
                .map_or_else(Vec::new, |op| op.to_bytes())
        }))
    })
}

#[cfg(feature = "sync")]
#[unsafe(no_mangle)]
extern "C" fn apply_document_operation(
    anchor: usize,
    start: usize,
    focus: usize,
    end: usize,
    affinity: usize,
) -> bool {
    convert(|input| {
        EDITOR.with_borrow_mut(|editor| {
            let cursor = tracked(editor, [anchor, start, focus, end, affinity])?;
            let op = stratalith_core::collaboration::DocumentOperation::from_bytes(input)?;
            let result = editor
                .apply_remote_checked(&op, cursor, |before, after| {
                    with_markdown(|md| md.accepts_structure(before, after))
                })
                .map_err(|e| e.to_string())?;
            Ok(match result {
                stratalith_core::collaboration::ApplyOutcome::Applied => editor.snapshot(),
                stratalith_core::collaboration::ApplyOutcome::Duplicate => Vec::new(),
            })
        })
    })
}
