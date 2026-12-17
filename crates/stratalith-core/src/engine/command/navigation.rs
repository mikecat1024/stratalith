use super::*;

/// Direction and unit requested by a horizontal cursor gesture.
pub enum TextMotion {
    Left,
    Right,
    WordLeft,
    WordRight,
}

pub(crate) fn simple_boundary(text: &str, offset: usize, motion: TextMotion) -> Option<usize> {
    let byte = text
        .char_indices()
        .nth(offset)
        .map_or(text.len(), |(i, _)| i);
    let (before, after) = text.split_at(byte);
    let non_space = |c: char| !c.is_whitespace();
    let edge = match motion {
        TextMotion::Left => offset.checked_sub(1)?,
        TextMotion::Right => (!after.is_empty()).then_some(offset + 1)?,
        TextMotion::WordLeft => before
            .trim_end()
            .trim_end_matches(non_space)
            .chars()
            .count(),
        TextMotion::WordRight => {
            let rest = after.trim_start().trim_start_matches(non_space);
            offset + after[..after.len() - rest.len()].chars().count()
        }
    };
    (edge != offset).then_some(edge)
}

impl EditorEngine {
    /// Supply a session-local boundary finder. Offsets count Unicode scalars.
    /// The default steps by scalar and separates words at whitespace.
    /// Reinstall the finder after reopening a snapshot.
    ///
    /// ```
    /// use stratalith_core::{builder::*, *};
    /// let doc = document([paragraph([text("abc")])])?;
    /// let start = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    /// let mut editor = EditorEngine::new(doc, BlockSpan::caret(start))?;
    ///
    /// editor.set_text_boundary(|text, _, _| Some(text.chars().count()));
    /// editor.execute(Command::Select(SelectionAction::Right), editor.selection(), None)?;
    ///
    /// assert_eq!(editor.view().selection_positions().focus().offset, 3);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn set_text_boundary(&mut self, boundary: fn(&str, usize, TextMotion) -> Option<usize>) {
        self.boundary = boundary;
    }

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
                    let next = horizontal(self, span.focus(), left, word)?;
                    let anchor = span.anchor();
                    if (anchor.block, anchor.offset) == (next.block, next.offset) {
                        BlockSpan::caret(anchor)
                    } else {
                        BlockSpan::new(anchor, next)
                    }
                } else {
                    let [start, end] = selected_endpoints(&self.document, span)?;
                    BlockSpan::caret(if start == end {
                        horizontal(self, start, left, word)?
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
    editor: &EditorEngine,
    selection: BlockSpan,
    direction: Direction,
) -> Result<Vec<EditStep>, EditError> {
    let doc = editor.document();
    let [start, end] = selected_endpoints(doc, selection)?;
    let left = matches!(direction, Direction::Backward);
    let target = if start == end
        && let Some(edge) = within_block(editor, start, left, true)?
    {
        BlockSpan::new(start, edge)
    } else {
        selection
    };
    delete(doc, target, direction)
}

fn within_block(
    editor: &EditorEngine,
    at: TextBlockPosition,
    left: bool,
    word: bool,
) -> Result<Option<TextBlockPosition>, PositionError> {
    let text = TextBlock::new(editor.document(), at.block)?.text_in_cursor_units();
    let motion = match (left, word) {
        (true, false) => TextMotion::Left,
        (false, false) => TextMotion::Right,
        (true, true) => TextMotion::WordLeft,
        (false, true) => TextMotion::WordRight,
    };
    Ok((editor.boundary)(&text, at.offset, motion).map(|offset| position(at.block, offset)))
}

fn horizontal(
    editor: &EditorEngine,
    at: TextBlockPosition,
    left: bool,
    word: bool,
) -> Result<TextBlockPosition, PositionError> {
    if let Some(next) = within_block(editor, at, left, word)? {
        return Ok(next);
    }
    let doc = editor.document();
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

#[cfg(test)]
mod tests {
    use super::*;
    use builder::{block, document, paragraph, text};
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
