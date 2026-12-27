use crate::{BlockAction, Markdown, MarkdownError};
use stratalith_core::{Command, EditorEngine, Selection};
use stratalith_document::{BlockSpan, NodeKind, kind};

impl Markdown<'_> {
    /// A single HTTP(S) URL uses the editor's link action on a nonempty inline
    /// selection. At a caret, Markdown extensions can recognize automatic links.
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
        self.paste_text(editor, range, span, source)
    }

    pub(super) fn paste_text(
        &self,
        editor: &EditorEngine,
        range: Selection,
        span: BlockSpan,
        text: &str,
    ) -> Result<Option<Command>, MarkdownError> {
        if text.is_empty() {
            return Ok(None);
        }
        let target = self.insertion_target(editor, range, span)?;
        let [start, end] = span
            .ordered_endpoints(editor.document())
            .map_err(MarkdownError::Position)?;
        let link_selection = start.block == end.block
            && start.offset != end.offset
            && stratalith_core::is_web_url(text);
        if !link_selection
            && !matches!(
                editor.document().node(start.block).unwrap().kind(),
                NodeKind::CodeBlock(_)
            )
        {
            let fragment = self.parse(text)?;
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
}
