use super::{convert, tracked, with_editor, with_markdown};
use std::time::Duration;
use stratalith_core::{Command, SelectionAction};
use stratalith_document::InlineFormat;

/// Successful edits return the selection and tree. Append the first log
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
        super::STATE.with_borrow_mut(|peer| {
            let editor = &mut peer.session.replica;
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
                57 => {
                    peer.page = true;
                    Command::NoOp
                }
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
                43 => {
                    let name = std::str::from_utf8(input).map_err(|e| e.to_string())?;
                    let Some(command) =
                        with_markdown(|md| md.slash_command(editor, dispatch, name))
                            .map_err(|error| error.to_string())?
                    else {
                        return Ok(Vec::new());
                    };
                    command
                }
                44 | 45 => {
                    use stratalith_markdown::ParagraphIntent;
                    if anchor != focus || start != end || affinity > 3 {
                        return Ok(Vec::new());
                    }
                    let caret = editor
                        .view()
                        .resolve_selection(dispatch)
                        .map_err(|e| e.to_string())?
                        .focus();
                    let intent = if op == 44 {
                        ParagraphIntent::Insert
                    } else {
                        ParagraphIntent::Down(gap)
                    };
                    let text = std::str::from_utf8(input).map_err(|e| e.to_string())?;
                    let Some(stop) = with_markdown(|md| {
                        md.paragraph_exit(editor.document(), caret.block, intent, text)
                    }) else {
                        return Ok(Vec::new());
                    };
                    stop.command
                }
                46 | 47 => {
                    if anchor != focus || start != end || affinity > 3 {
                        return Ok(Vec::new());
                    }
                    let caret = editor
                        .view()
                        .resolve_selection(dispatch)
                        .map_err(|error| error.to_string())?
                        .focus();
                    let Some(command) = with_markdown(|md| {
                        if op == 47 {
                            md.activate_leading_inline(editor.document(), caret)
                        } else {
                            md.activate_inline(editor.document(), caret)
                        }
                    }) else {
                        return Ok(Vec::new());
                    };
                    command
                }
                48..=50 => {
                    // The target indices identify containers, not text positions.
                    let doc = editor.document();
                    let block = |index| {
                        super::selection::blocks(doc)
                            .nth(index)
                            .ok_or("Invalid list block")
                    };
                    let item = block(target_anchor)?;
                    let edit = if op == 50 {
                        stratalith_document::Edit::MoveListItemToRoot { item, gap }
                    } else if op == 49 {
                        stratalith_document::Edit::NestListItem {
                            item,
                            parent: block(target_focus)?,
                        }
                    } else {
                        let list = block(target_focus)?;
                        let siblings = doc.node(list).unwrap().children();
                        if siblings.get(gap) == Some(&item)
                            || gap.checked_sub(1).and_then(|i| siblings.get(i)) == Some(&item)
                        {
                            return Ok(Vec::new());
                        }
                        stratalith_document::Edit::MoveListItem { item, list, gap }
                    };
                    let caret = editor
                        .view()
                        .resolve_selection(dispatch)
                        .map_err(|e| e.to_string())?
                        .focus();
                    Command::ApplyTransaction {
                        transaction: stratalith_document::Transaction::new([edit]),
                        caret,
                    }
                }
                51 => {
                    // The ranges are half-open root indices in the live and
                    // saved trees. Reject a comparison made before another edit.
                    if gap != editor.operation_count() {
                        return Err("The document changed. Compare the versions again.".into());
                    }
                    let version = stratalith_document::binary::decode(input)?;
                    let selected = version
                        .blocks()
                        .get(target_focus..target_end)
                        .ok_or("Invalid source block range")?;
                    let fragment = match (selected.first(), selected.last()) {
                        (Some(&first), Some(&last)) => version
                            .extract_blocks(first, last)
                            .map_err(|error| error.to_string())?,
                        _ => stratalith_document::Document::new(),
                    };
                    Command::ReplaceBlocks {
                        range: target_anchor..target_start,
                        fragment,
                    }
                }
                52 => Command::ToggleFormat(InlineFormat::Strong),
                53 => Command::ToggleFormat(InlineFormat::Emphasis),
                54 => Command::ToggleFormat(InlineFormat::Code),
                55 => Command::SetLink(Some(
                    std::str::from_utf8(input)
                        .map_err(|error| error.to_string())?
                        .to_owned(),
                )),
                56 => Command::SetLink(None),
                _ => return Err("Unknown rich-text command".into()),
            };
            let command = if peer.page && matches!(op, 1..=3 | 6) {
                super::page::command(editor, dispatch, command)?
            } else {
                command
            };
            moved_caret = matches!(command, Command::MoveCaret(_) | Command::Select(_));
            // Zero (also supplied by older JS callers) denotes an isolated edit.
            let typing_at = typing_millis_plus_one
                .checked_sub(1)
                .map(|ms| Duration::from_millis(ms.into()));
            let first = editor.operation_count();
            editor
                .execute_with_structure_check(command, dispatch, typing_at, |before, after| {
                    if peer.page {
                        if matches!(op, 22..=24 | 50)
                            && before.blocks().first() != after.blocks().first()
                        {
                            return false;
                        }
                        if let Some(transaction) = super::page::normalize(after)
                            && transaction.apply(after, None).is_err()
                        {
                            return false;
                        }
                    }
                    with_markdown(|markdown| markdown.accepts_structure(before, after))
                })
                .map_err(|error| error.to_string())?;
            if peer.page && matches!(op, 4 | 5 | 57) {
                super::page::repair(editor)?;
            }
            let count = editor.operation_count() - first;
            if count == 0 {
                return Ok(if moved_caret {
                    editor.view_bytes()
                } else {
                    Vec::new()
                });
            }
            peer.publish_since(first);
            let mut output = peer.session.replica.view_bytes();
            output.extend((first as u32).to_le_bytes());
            output.extend((count as u32).to_le_bytes());
            Ok(output)
        })
    });
    match (success, moved_caret) {
        (false, _) => 0,
        (true, false) => 1,
        (true, true) => 2,
    }
}

#[unsafe(no_mangle)]
extern "C" fn search_slash(
    anchor: usize,
    start: usize,
    focus: usize,
    end: usize,
    affinity: usize,
) -> bool {
    convert(|input| {
        super::STATE.with_borrow(|peer| {
            let editor = &peer.session.replica;
            let selection = tracked(editor, [anchor, start, focus, end, affinity])?;
            let query = std::str::from_utf8(input).map_err(|e| e.to_string())?;
            with_markdown(|md| {
                if !md.can_slash(editor, selection) {
                    return Ok(Vec::new());
                }
                Ok(md
                    .search_slash(query)
                    .filter(|item| !peer.page || item.name != "h1")
                    .map(|item| format!("{}\t{}", item.name, item.label))
                    .collect::<Vec<_>>()
                    .join("\n")
                    .into_bytes())
            })
        })
    })
}

#[unsafe(no_mangle)]
extern "C" fn paragraph_exit(block: usize, level: usize) -> usize {
    with_editor(|editor| {
        let doc = editor.document();
        let blocks = || doc.walk().filter(|n| n.kind().is_block());
        let Some(node) = blocks().nth(block) else {
            return 0;
        };
        with_markdown(|md| {
            md.paragraph_exit(
                doc,
                node.id(),
                stratalith_markdown::ParagraphIntent::Down(level),
                "",
            )
        })
        .and_then(|stop| blocks().position(|n| n.id() == stop.after))
        .map_or(0, |index| index + 1)
    })
}
