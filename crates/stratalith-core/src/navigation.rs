use crate::TextMotion;
use unicode_segmentation::{GraphemeCursor, UnicodeSegmentation};

/// Unicode grapheme and word boundaries for [crate::EditorEngine::set_text_boundary].
///
/// ```
/// use stratalith_core::{unicode_boundary, TextMotion};
/// let text = "👍🏽!";
///
/// let next = unicode_boundary(text, 0, TextMotion::Right);
///
/// assert_eq!(next, Some(2));
/// ```
pub fn unicode_boundary(text: &str, offset: usize, motion: TextMotion) -> Option<usize> {
    let byte = text
        .char_indices()
        .nth(offset)
        .map_or(text.len(), |(i, _)| i);
    let mut cursor = GraphemeCursor::new(byte, text.len(), true);
    let boundary = match motion {
        TextMotion::Left => cursor.prev_boundary(text, 0).ok()?,
        TextMotion::Right => cursor.next_boundary(text, 0).ok()?,
        TextMotion::WordLeft => word_boundary(text, byte, true),
        TextMotion::WordRight => word_boundary(text, byte, false),
    };
    boundary.map(|byte| text[..byte].chars().count())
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
    use crate::{
        Affinity, BlockSpan, Command, EditorEngine, SelectionAction, TextBlockPosition,
        builder::{document, inline, paragraph, text},
        kind,
    };
    use stratalith_document::TextBlock;
    use stratalith_macros::stratest;

    fn position(block: crate::NodeId, offset: usize) -> TextBlockPosition {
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

    fn run(editor: &mut EditorEngine, command: Command) {
        editor.set_text_boundary(unicode_boundary);
        editor.execute(command, editor.selection(), None).unwrap();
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
}
