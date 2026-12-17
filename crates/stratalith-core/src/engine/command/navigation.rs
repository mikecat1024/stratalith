use super::*;
use unicode_segmentation::{GraphemeCursor, UnicodeSegmentation};

impl EditorEngine {
    pub(super) fn apply_selection(
        &mut self,
        dispatch: Selection,
        action: SelectionAction,
    ) -> Result<(), super::super::EditorError> {
        use SelectionAction::*;
        let view = self.view();
        let roots = self.document.blocks();
        let next = match (action, dispatch) {
            (Set, _) => dispatch,
            (SelectAll, _) => view.track_blocks(roots[0], roots[roots.len() - 1])?,
            (
                Left | Right | ExtendLeft | ExtendRight | WordLeft | WordRight | ExtendWordLeft
                | ExtendWordRight,
                Selection::Text(_),
            ) => {
                let span = view.resolve_selection(dispatch)?;
                let left = matches!(action, Left | ExtendLeft | WordLeft | ExtendWordLeft);
                let extend = matches!(
                    action,
                    ExtendLeft | ExtendRight | ExtendWordLeft | ExtendWordRight
                );
                let word = matches!(
                    action,
                    WordLeft | WordRight | ExtendWordLeft | ExtendWordRight
                );
                let moved = if extend {
                    let next = horizontal(&self.document, span.focus(), left, word)?;
                    let anchor = span.anchor();
                    if (anchor.block, anchor.offset) == (next.block, next.offset) {
                        BlockSpan::caret(anchor)
                    } else {
                        BlockSpan::new(anchor, next)
                    }
                } else {
                    let [start, end] = selected_endpoints(&self.document, span)?;
                    BlockSpan::caret(if start == end {
                        horizontal(&self.document, start, left, word)?
                    } else if left {
                        start
                    } else {
                        end
                    })
                };
                view.track_selection(moved)?
            }
            (Left | Right | WordLeft | WordRight, Selection::Block(range)) => {
                let selected = self.selected_block_range(dispatch)?;
                let first = roots[selected.start];
                let stop = roots.get(selected.end).copied();
                let mut text = self
                    .document
                    .walk()
                    .skip_while(|node| node.id() != first)
                    .take_while(|node| Some(node.id()) != stop)
                    .filter(|node| node.kind().is_text_block());
                let left = matches!(action, Left | WordLeft);
                let edge = if left { text.next() } else { text.last() };
                let caret = if let Some(node) = edge {
                    let block = node.id();
                    let offset = if left {
                        0
                    } else {
                        TextBlock::new(&self.document, block)?.cursor_len()
                    };
                    BlockSpan::caret(position(block, offset))
                } else {
                    let [_, focus] = view.resolve_blocks(range)?;
                    view.block_caret(focus)
                };
                view.track_selection(caret)?
            }
            (
                ToggleBlock | ExtendLeft | ExtendRight | ExtendWordLeft | ExtendWordRight,
                Selection::Block(range),
            ) => {
                let [_, focus] = view.resolve_blocks(range)?;
                view.track_selection(view.block_caret(focus))?
            }
            (
                ToggleBlock | PreviousBlock | NextBlock | ExtendBlockUp | ExtendBlockDown,
                Selection::Text(_),
            ) => {
                let focus = view.resolve_selection(dispatch)?.focus();
                let root = self
                    .document
                    .find_ancestor_or_self(focus.block, |n| n.parent().is_none())
                    .map_err(EditError::from)?
                    .id();
                view.track_blocks(root, root)?
            }
            (
                PreviousBlock | NextBlock | ExtendBlockUp | ExtendBlockDown,
                Selection::Block(range),
            ) => {
                let [anchor, focus] = view.resolve_blocks(range)?;
                let index = blocks::siblings_and_index(&self.document, focus).1;
                let next = if matches!(action, PreviousBlock | ExtendBlockUp) {
                    index.saturating_sub(1)
                } else {
                    (index + 1).min(roots.len() - 1)
                };
                let extend = matches!(action, ExtendBlockUp | ExtendBlockDown);
                view.track_blocks(if extend { anchor } else { roots[next] }, roots[next])?
            }
        };
        Ok(self.set_selection(next)?)
    }
}

fn position(block: stratalith_document::NodeId, offset: usize) -> TextBlockPosition {
    TextBlockPosition {
        block,
        offset,
        affinity: if offset == 0 {
            Affinity::Downstream
        } else {
            Affinity::Upstream
        },
    }
}

pub(super) fn delete_word(
    doc: &Document,
    selection: BlockSpan,
    direction: Direction,
) -> Result<Vec<EditStep>, EditError> {
    let [start, end] = selected_endpoints(doc, selection)?;
    let left = matches!(direction, Direction::Backward);
    let target = if start == end
        && let Some(edge) = within_block(doc, start, left, true)?
    {
        BlockSpan::new(start, edge)
    } else {
        selection
    };
    delete(doc, target, direction)
}

fn within_block(
    doc: &Document,
    at: TextBlockPosition,
    left: bool,
    word: bool,
) -> Result<Option<TextBlockPosition>, PositionError> {
    let text = TextBlock::new(doc, at.block)?.text_in_cursor_units();
    let byte = text
        .char_indices()
        .nth(at.offset)
        .map_or(text.len(), |(i, _)| i);
    let boundary = if word {
        word_boundary(&text, byte, left)
    } else {
        let mut cursor = GraphemeCursor::new(byte, text.len(), true);
        if left {
            cursor.prev_boundary(&text, 0)
        } else {
            cursor.next_boundary(&text, 0)
        }
        .expect("the cursor has the entire text block")
    };
    Ok(boundary.map(|byte| position(at.block, text[..byte].chars().count())))
}

fn horizontal(
    doc: &Document,
    at: TextBlockPosition,
    left: bool,
    word: bool,
) -> Result<TextBlockPosition, PositionError> {
    if let Some(next) = within_block(doc, at, left, word)? {
        return Ok(next);
    }
    let mut blocks = doc
        .walk()
        .filter(|node| node.kind().is_text_block())
        .map(|node| node.id());
    let mut previous = None;
    while let Some(id) = blocks.next() {
        if id == at.block {
            let Some(block) = (if left { previous } else { blocks.next() }) else {
                return Ok(at);
            };
            let offset = if left {
                TextBlock::new(doc, block)?.cursor_len()
            } else {
                0
            };
            return Ok(position(block, offset));
        }
        previous = Some(id);
    }
    Ok(at)
}

fn word_boundary(text: &str, byte: usize, left: bool) -> Option<usize> {
    if left {
        text[..byte]
            .split_word_bound_indices()
            .rev()
            .find(|(_, part)| !part.trim().is_empty())
            .map(|(index, _)| index)
            .or((byte != 0).then_some(0))
    } else {
        text[byte..]
            .split_word_bound_indices()
            .find(|(_, part)| !part.trim().is_empty())
            .map(|(index, part)| byte + index + part.len())
            .or((byte != text.len()).then_some(text.len()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use builder::{block, document, inline, paragraph, text};
    use stratalith_macros::stratest;

    fn run(editor: &mut EditorEngine, command: Command) {
        editor.execute(command, editor.selection(), None).unwrap();
    }

    #[stratest]
    #[case::left(SelectionAction::Left, 0, 0)]
    #[case::right(SelectionAction::Right, 1, 2)]
    fn collapse_all_skips_rules_and_enters_nested_text(
        #[case] action: SelectionAction,
        #[case] index: usize,
        #[case] offset: usize,
    ) {
        let doc = document([
            block(kind::ThematicBreak, []),
            block(
                kind::BlockQuote,
                [paragraph([text("one")]), paragraph([text("猫🐾")])],
            ),
            block(kind::ThematicBreak, []),
        ])
        .unwrap();
        let children = doc.node(doc.blocks()[1]).unwrap().children();
        let start = position(children[0], 0);
        let expected = position(children[index], offset);
        let mut editor = EditorEngine::new(doc, BlockSpan::caret(start)).unwrap();
        run(&mut editor, Command::Select(SelectionAction::SelectAll));

        run(&mut editor, Command::Select(action));

        assert_eq!(
            editor.view().selection_positions(),
            BlockSpan::caret(expected)
        );
    }

    #[stratest]
    #[case::left(SelectionAction::Left, 1, 0)]
    #[case::right(SelectionAction::Right, 2, 3)]
    fn backward_block_selection_collapses_inside_its_range(
        #[case] action: SelectionAction,
        #[case] index: usize,
        #[case] offset: usize,
    ) {
        let doc = document(["a", "two", "猫🐾!", "b"].map(|s| paragraph([text(s)]))).unwrap();
        let expected = position(doc.blocks()[index], offset);
        let start = position(doc.blocks()[0], 0);
        let mut editor = EditorEngine::new(doc, BlockSpan::caret(start)).unwrap();
        let roots = editor.document().blocks();
        let selection = editor.view().track_blocks(roots[2], roots[1]).unwrap();

        editor
            .execute(Command::Select(action), selection, None)
            .unwrap();

        assert_eq!(
            editor.view().selection_positions(),
            BlockSpan::caret(expected)
        );
    }

    #[stratest]
    #[case::emoji(SelectionAction::Right, 0, 2)]
    #[case::combining_mark(SelectionAction::Left, 4, 2)]
    fn horizontal_motion_steps_over_a_grapheme(
        #[case] action: SelectionAction,
        #[case] from: usize,
        #[case] to: usize,
    ) {
        let doc = document([paragraph([text("👍🏽e\u{301}")])]).unwrap();
        let id = doc.blocks()[0];
        let mut editor = EditorEngine::new(doc, BlockSpan::caret(position(id, from))).unwrap();

        run(&mut editor, Command::Select(action));

        assert_eq!(
            editor.view().selection_positions(),
            BlockSpan::caret(position(id, to))
        );
    }

    #[stratest]
    #[case::backward(Command::DeleteWordBackward, 5)]
    #[case::forward(Command::DeleteWordForward, 0)]
    fn delete_word_keeps_the_neighboring_atom(#[case] command: Command, #[case] offset: usize) {
        let doc = document([paragraph([
            text("don't"),
            inline(kind::InlineHtml("<br>".into()), []),
        ])])
        .unwrap();
        let id = doc.blocks()[0];
        let mut editor = EditorEngine::new(doc, BlockSpan::caret(position(id, offset))).unwrap();

        run(&mut editor, command);

        let block = TextBlock::new(editor.document(), id).unwrap();
        assert_eq!(block.text_in_cursor_units(), "\u{fffc}");
    }

    #[test]
    fn word_left_moves_over_only_the_atom() {
        let doc = document([paragraph([
            text("abc"),
            inline(kind::InlineHtml("<br>".into()), []),
        ])])
        .unwrap();
        let id = doc.blocks()[0];
        let mut editor = EditorEngine::new(doc, BlockSpan::caret(position(id, 4))).unwrap();

        run(&mut editor, Command::Select(SelectionAction::WordLeft));

        assert_eq!(
            editor.view().selection_positions(),
            BlockSpan::caret(position(id, 3))
        );
    }

    #[test]
    fn right_moves_after_extension_returns_to_the_anchor() {
        let doc = document([paragraph([text("abc")])]).unwrap();
        let id = doc.blocks()[0];
        let mut at = position(id, 1);
        at.affinity = Affinity::Downstream;
        let mut editor = EditorEngine::new(doc, BlockSpan::caret(at)).unwrap();
        run(&mut editor, Command::Select(SelectionAction::ExtendRight));
        run(&mut editor, Command::Select(SelectionAction::ExtendLeft));

        run(&mut editor, Command::Select(SelectionAction::Right));

        assert_eq!(editor.view().selection_positions().focus().offset, 2);
    }

    #[test]
    fn undo_skips_selection_gestures() {
        let doc = document([paragraph([text("a")])]).unwrap();
        let id = doc.blocks()[0];
        let mut editor = EditorEngine::new(doc, BlockSpan::caret(position(id, 1))).unwrap();
        run(&mut editor, Command::InsertText("b".into()));
        run(&mut editor, Command::Select(SelectionAction::SelectAll));
        run(&mut editor, Command::Select(SelectionAction::Left));

        run(&mut editor, Command::Undo);

        assert_eq!(editor.document().text_content(id).as_deref(), Some("a"));
    }
}
