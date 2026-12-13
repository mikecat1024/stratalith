use crate::{Markdown, MarkdownError};
use stratalith_core::{Command, EditorEngine, Selection};
use stratalith_document::NodeKind;
use stratalith_document::kind;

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
