use crate::{Markdown, MarkdownError};
use stratalith_core::{Command, EditorEngine, Selection};
use stratalith_document::NodeKind;
use stratalith_document::kind;

/// Prepares an edit for clipboard text at the target selection. Empty text returns
/// `None` so pasting an empty clipboard preserves the selection. Code blocks
/// receive literal text. Other blocks accept Markdown formatting.
///
/// ```
/// use stratalith_core::{Affinity, TextBlockPosition, EditorEngine, BlockSpan};
/// use stratalith_markdown::{parse, paste_command, serialize_fragment};
///
/// let doc = parse("Start")?;
/// let target = BlockSpan::caret(TextBlockPosition {
///     block: doc.blocks()[0], offset: 5, affinity: Affinity::Upstream,
/// });
/// let mut editor = EditorEngine::new(doc, target)?;
///
/// let command = paste_command(&editor, editor.selection(), "**bold**")?.unwrap();
/// editor.execute(command, editor.selection(), None)?;
///
/// assert_eq!(serialize_fragment(editor.document())?, "Start**bold**");
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub fn paste_command(
    editor: &EditorEngine,
    target: Selection,
    text: &str,
) -> Result<Option<Command>, MarkdownError> {
    Markdown::COMMONMARK.paste_command(editor, target, text)
}

pub(crate) fn paste_command_with(
    editor: &EditorEngine,
    target: Selection,
    text: &str,
    markdown: &Markdown<'_>,
) -> Result<Option<Command>, MarkdownError> {
    if text.is_empty() {
        return Ok(None);
    }
    let span = editor
        .view()
        .resolve_selection(target)
        .map_err(MarkdownError::Position)?;
    let [start, _] = span
        .ordered_endpoints(editor.document())
        .map_err(MarkdownError::Position)?;
    if !matches!(
        editor.document().node(start.block).unwrap().kind(),
        NodeKind::CodeBlock(_)
    ) {
        let fragment = markdown.parse(text)?;
        let plain = {
            let mut nodes = fragment.walk().map(|n| n.kind());
            matches!(nodes.next(), Some(NodeKind::Paragraph(_)))
                && matches!(nodes.next(), Some(NodeKind::Text(kind::Text(value))) if value == text.trim() || value == text)
                && nodes.next().is_none()
        };
        if !plain && !fragment.blocks().is_empty() {
            return Ok(Some(Command::Paste { target, fragment }));
        }
    }
    Ok(Some(Command::ReplaceRange {
        target,
        text: text.into(),
    }))
}
