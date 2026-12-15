use crate::markdown::{convert, with_markdown};
#[cfg(feature = "sync")]
mod relay;
use std::{cell::RefCell, time::Duration};
use stratalith_core::{
    Affinity, BlockSpan, Command, Document, EditorEngine, NodeId, Selection, TextBlockPosition,
    builder,
};

thread_local! { static EDITOR: RefCell<EditorEngine> = RefCell::new(empty_editor()); }

fn empty_editor() -> EditorEngine {
    let document = builder::document([builder::paragraph([])]).unwrap();
    let selection = BlockSpan::caret(TextBlockPosition {
        block: document.blocks()[0],
        offset: 0,
        affinity: Affinity::Downstream,
    });
    EditorEngine::new(document, selection).unwrap()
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

fn move_selection(editor: &mut EditorEngine, dispatch: Selection, op: u32) -> Result<(), String> {
    let view = editor.view();
    let doc = editor.document();
    let roots = doc.blocks();
    let next = match dispatch {
        _ if op == 21 => Ok(dispatch),
        Selection::Text(_) => {
            let span = view
                .resolve_selection(dispatch)
                .map_err(|e| e.to_string())?;
            let root = doc
                .find_ancestor_or_self(span.focus().block, |n| n.parent().is_none())
                .map_err(|e| e.to_string())?;
            view.track_blocks(root.id(), root.id())
        }
        Selection::Block(range) if op == 16 => {
            editor
                .set_selection(Selection::Block(range))
                .map_err(|e| e.to_string())?;
            editor
                .view()
                .track_selection(editor.view().selection_positions())
        }
        Selection::Block(range) => {
            let [anchor, focus] = view.resolve_blocks(range).map_err(|e| e.to_string())?;
            let index = roots.iter().position(|id| *id == focus).unwrap();
            let index = if matches!(op, 17 | 19) {
                index.saturating_sub(1)
            } else {
                (index + 1).min(roots.len() - 1)
            };
            let focus = roots[index];
            view.track_blocks(if op >= 19 { anchor } else { focus }, focus)
        }
    }
    .map_err(|e| e.to_string())?;
    editor.set_selection(next).map_err(|e| e.to_string())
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
        let editor = EditorEngine::from_snapshot(bytes)?;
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
            if affinity == 4 {
                let Selection::Block(range) = tracked(editor, coords)? else {
                    unreachable!()
                };
                let [a, b] = editor
                    .view()
                    .resolve_blocks(range)
                    .map_err(|e| e.to_string())?;
                let fragment = doc.extract_blocks(a, b).map_err(|e| e.to_string())?;
                return with_markdown(|md| md.serialize_fragment(&fragment))
                    .map(String::into_bytes)
                    .map_err(|e| e.to_string());
            }
            let range = selection(doc, coords)?;
            let selected = if clipboard {
                with_markdown(|markdown| markdown.serialize_selection(doc, range))
            } else {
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
            if (16..=21).contains(&op) {
                move_selection(editor, dispatch, op)?;
                moved_caret = true;
                return Ok(editor.snapshot());
            }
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
                22 | 23 => {
                    let range = editor
                        .selected_block_range(dispatch)
                        .map_err(|e| e.to_string())?;
                    let destination = if op == 22 {
                        range.start.saturating_sub(1)
                    } else {
                        (range.end + 1).min(editor.document().blocks().len())
                    };
                    Command::MoveBlocksTo(destination)
                }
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
                _ => return Err("Unknown rich-text command".into()),
            };
            moved_caret = matches!(command, Command::MoveCaret(_));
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
