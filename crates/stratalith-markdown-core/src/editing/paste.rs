use crate::BlockAction;
use crate::{Markdown, MarkdownError};
use stratalith_core::{Command, EditorEngine, Selection};
use stratalith_document::NodeKind;
use stratalith_document::kind;

pub(super) fn paste_command_with(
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

impl Markdown<'_> {
    /// Prepares a paste using the same extensions as regular document input.
    ///
    /// ```
    /// use stratalith_core::{Affinity, BlockSpan, Command, EditorEngine, TextBlockPosition};
    /// use stratalith_markdown_core::Markdown;
    ///
    /// let markdown = Markdown::from_rules(&[], &[])?;
    /// let doc = markdown.parse("a")?;
    /// let caret = BlockSpan::caret(TextBlockPosition {
    ///     block: doc.blocks()[0], offset: 1, affinity: Affinity::Upstream,
    /// });
    /// let editor = EditorEngine::new(doc, caret)?;
    ///
    /// let command = markdown.paste_command(&editor, editor.selection(), "**b**")?;
    ///
    /// assert!(matches!(command, Some(Command::ReplaceRange { text, .. }) if text == "**b**"));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn paste_command(
        &self,
        editor: &EditorEngine,
        range: Selection,
        source: &str,
    ) -> Result<Option<Command>, MarkdownError> {
        if matches!(range, Selection::Block(_)) {
            return if source.is_empty() {
                Ok(None)
            } else {
                Ok(Some(Command::Paste {
                    target: range,
                    fragment: self.parse(source)?,
                }))
            };
        }
        let span = editor
            .view()
            .resolve_selection(range)
            .map_err(MarkdownError::Position)?;
        if let Some(command) =
            self.custom_command(editor.document(), span, BlockAction::Paste(source))
        {
            return Ok(Some(command));
        }
        paste_command_with(editor, range, source, self)
    }
}
