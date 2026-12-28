use crate::{Markdown, MarkdownBuilder};
use stratalith_core::{EditorEngine, Selection};
use stratalith_document::{Edit, ListKind, ListTarget, Transaction, kind};

/// Wrap the current paragraph to keep the caret inside an empty container.
pub enum SlashAction {
    List(ListKind),
    Quote,
    Paste(&'static str),
}

/// A local menu entry. Use [Markdown::slash_command] only on confirmation.
pub struct SlashCommand {
    pub name: &'static str,
    pub label: &'static str,
    pub keywords: &'static str,
    pub action: SlashAction,
}

impl MarkdownBuilder<'_> {
    /// Plugins can register entries alongside the syntax needed to interpret them.
    ///
    /// ```
    /// use stratalith_markdown_core::{SlashAction, Markdown, SlashCommand};
    /// let note = SlashCommand { name: "note", label: "メモ", keywords: "memo",
    ///     action: SlashAction::Paste("Note") };
    ///
    /// let md = Markdown::builder().slash(note).build()?;
    ///
    /// assert_eq!(md.search_slash("メモ").count(), 1);
    /// # Ok::<(), stratalith_markdown_core::MarkdownError>(())
    /// ```
    pub fn slash(mut self, command: SlashCommand) -> Self {
        self.slashes.push(command);
        self
    }
}

impl Markdown<'_> {
    /// Resolve a registered name again at confirmation time. Stale targets and unknown names are ignored.
    ///
    /// ```
    /// use stratalith_core::{Affinity, BlockSpan, EditorEngine, TextBlockPosition};
    /// use stratalith_document::builder::{document, paragraph};
    /// use stratalith_markdown_core::{Markdown, SlashCommand, SlashAction};
    /// let md = Markdown::builder().slash(SlashCommand { name: "quote", label: "引用",
    ///     keywords: "", action: SlashAction::Quote }).build()?;
    /// let doc = document([paragraph([])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    /// let editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
    ///
    /// let command = md.slash_command(&editor, editor.selection(), "quote")?;
    ///
    /// assert!(command.is_some());
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn slash_command(
        &self,
        editor: &EditorEngine,
        target: Selection,
        name: &str,
    ) -> Result<Option<stratalith_core::Command>, crate::MarkdownError> {
        if !self.can_slash(editor, target) {
            return Ok(None);
        }
        let Some(entry) = self.slashes.iter().find(|entry| entry.name == name) else {
            return Ok(None);
        };
        let caret = editor
            .view()
            .resolve_selection(target)
            .map_err(crate::MarkdownError::Position)?
            .focus();
        let block = caret.block;
        let edit = match entry.action {
            SlashAction::Quote => Edit::WrapInQuote(block),
            SlashAction::List(kind) => Edit::WrapInList {
                block,
                list: ListTarget::New(kind),
            },
            SlashAction::Paste(text) => return self.paste_command(editor, target, text),
        };
        Ok(Some(stratalith_core::Command::ApplyTransaction {
            transaction: Transaction::new([edit]),
            caret,
        }))
    }

    /// Match names, labels and aliases in registration order, ignoring full-width spaces.
    ///
    /// ```
    /// use stratalith_markdown_core::{SlashAction, Markdown, SlashCommand};
    /// let md = Markdown::builder().slash(SlashCommand {
    ///     name: "note", label: "メモ", keywords: "memo", action: SlashAction::Paste("Note")
    /// }).build()?;
    ///
    /// let entry = md.search_slash("/MEMO　").next().unwrap();
    ///
    /// assert_eq!(entry.label, "メモ");
    /// # Ok::<(), stratalith_markdown_core::MarkdownError>(())
    /// ```
    pub fn search_slash(&self, query: &str) -> impl Iterator<Item = &SlashCommand> {
        let query = query.trim().trim_start_matches(['/', '／']).to_lowercase();
        self.slashes.iter().filter(move |entry| {
            [entry.name, entry.label, entry.keywords]
                .iter()
                .any(|s| s.to_lowercase().contains(&query))
        })
    }

    /// Only empty top-level paragraphs accept a menu insertion.
    ///
    /// ```
    /// use stratalith_core::{Affinity, BlockSpan, EditorEngine, TextBlockPosition};
    /// use stratalith_markdown_core::Markdown;
    /// let md = Markdown::builder().build()?;
    /// let doc = md.parse("text")?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    /// let editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
    ///
    /// let available = md.can_slash(&editor, editor.selection());
    ///
    /// assert!(!available);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn can_slash(&self, editor: &EditorEngine, target: Selection) -> bool {
        !self.slashes.is_empty()
            && matches!(target, Selection::Text(_))
            && editor.view().resolve_selection(target).is_ok_and(|span| {
                span.anchor().block == span.focus().block
                    && span.anchor().offset == 0
                    && span.focus().offset == 0
                    && editor
                        .document()
                        .node(span.focus().block)
                        .is_some_and(|node| {
                            node.parent().is_none()
                                && node.is_kind(kind::Paragraph)
                                && node.children().is_empty()
                        })
            })
    }
}
