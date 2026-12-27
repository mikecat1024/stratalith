use crate::builder::{RegisteredBlock, RegisteredInline};
use crate::{BlockExtension, BlockRule, InlineExtension, InlineRule, MarkdownError};
use stratalith_document::{BlockSpan, Document};

/// The selected block and inline rules, in matching order.
pub struct Markdown<'a> {
    pub(crate) slashes: Vec<crate::SlashCommand>,
    pub(crate) blocks: Vec<RegisteredBlock<'a>>,
    pub(crate) inlines: Vec<RegisteredInline<'a>>,
}

impl<'a> Markdown<'a> {
    /// Select and order syntax rules. First match wins.
    ///
    /// ```
    /// use stratalith_markdown_core::Markdown;
    /// let source = "# literal";
    ///
    /// let md = Markdown::from_rules(&[], &[])?;
    /// let doc = md.parse(source)?;
    ///
    /// assert_eq!(doc.text_content(doc.blocks()[0]).as_deref(), Some(source));
    /// # Ok::<(), stratalith_markdown_core::MarkdownError>(())
    /// ```
    pub fn from_rules(
        blocks: &[BlockRule<'a>],
        inlines: &[InlineRule<'a>],
    ) -> Result<Self, MarkdownError> {
        Self::builder().rules(blocks, inlines).build()
    }

    pub(crate) fn extensions(&self) -> impl Iterator<Item = &dyn BlockExtension> + '_ {
        self.blocks.iter().map(|rule| &**rule)
    }

    pub(crate) fn inline_extensions(&self) -> impl Iterator<Item = &dyn InlineExtension> + '_ {
        self.inlines.iter().map(|rule| &**rule)
    }

    pub(crate) fn validated(self) -> Result<Self, MarkdownError> {
        let mut names = std::collections::HashSet::new();
        for entry in &self.slashes {
            if entry.name.is_empty()
                || entry.name.contains(char::is_whitespace)
                || entry.name.contains(char::is_control)
                || entry.label.contains(char::is_control)
                || !names.insert(entry.name.to_lowercase())
            {
                return Err(MarkdownError::Unrepresentable(
                    "Invalid or duplicate slash command",
                ));
            }
        }
        let mut ids = std::collections::HashSet::new();
        for id in self
            .extensions()
            .map(|c| c.id())
            .chain(self.inline_extensions().map(|c| c.id()))
        {
            if id.is_empty() || !ids.insert(id) {
                return Err(MarkdownError::Unrepresentable(
                    "Markdown extension IDs must be nonempty and unique",
                ));
            }
        }
        if self.inline_extensions().any(|c| {
            !(c.marker().is_ascii_punctuation() || c.marker() == '\n')
                || (c.marker() == '\\' && !c.escapes_punctuation())
        }) {
            return Err(MarkdownError::Unrepresentable(
                "Inline markers must be escapable punctuation",
            ));
        }
        Ok(self)
    }

    /// Resolves the registered block and inline syntax.
    ///
    /// ```
    /// use stratalith_markdown_core::Markdown;
    /// let source = "text";
    ///
    /// let doc = Markdown::from_rules(&[], &[])?.parse(source)?;
    ///
    /// assert_eq!(doc.blocks().len(), 1);
    /// # Ok::<(), stratalith_markdown_core::MarkdownError>(())
    /// ```
    pub fn parse(&self, source: &str) -> Result<Document, MarkdownError> {
        crate::parser::parse_with(source, self)
    }

    /// Writes a document only if it can be read back with this configuration.
    ///
    /// ```
    /// use stratalith_document::{builder, kind};
    /// use stratalith_markdown_core::{Markdown, MarkdownError};
    ///
    /// let divider = kind::ExtensionBlock { id: "example.divider".into(), data: String::new() };
    /// let doc = builder::document([builder::block(divider, [])])?;
    ///
    /// let error = Markdown::from_rules(&[], &[])?.serialize(&doc).unwrap_err();
    ///
    /// assert!(matches!(error, MarkdownError::MissingExtension(id) if id == "example.divider"));
    /// # Ok::<(), stratalith_markdown_core::MarkdownError>(())
    /// ```
    pub fn serialize(&self, doc: &Document) -> Result<String, MarkdownError> {
        crate::serialize::serialize_with(doc, self)
    }

    /// Formats a fragment without a final document line ending.
    ///
    /// ```
    /// use stratalith_markdown_core::Markdown;
    ///
    /// let markdown = Markdown::from_rules(&[], &[])?;
    /// let doc = markdown.parse("a")?;
    ///
    /// let source = markdown.serialize_fragment(&doc)?;
    ///
    /// assert_eq!(source, "a");
    /// # Ok::<(), stratalith_markdown_core::MarkdownError>(())
    /// ```
    pub fn serialize_fragment(&self, doc: &Document) -> Result<String, MarkdownError> {
        crate::serialize::serialize_fragment_with(doc, self)
    }

    /// Formats selected content for the clipboard. A selection contained in
    /// one paragraph inside an extension copies its inline contents.
    ///
    /// ```
    /// use stratalith_document::{Affinity, BlockSpan, TextBlockPosition};
    /// use stratalith_markdown_core::Markdown;
    ///
    /// let markdown = Markdown::from_rules(&[], &[])?;
    /// let doc = markdown.parse("a text")?;
    /// let from = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    /// let range = BlockSpan::new(from, TextBlockPosition { offset: 1, ..from });
    ///
    /// let source = markdown.serialize_selection(&doc, range)?;
    ///
    /// assert_eq!(source, "a");
    /// # Ok::<(), stratalith_markdown_core::MarkdownError>(())
    /// ```
    pub fn serialize_selection(
        &self,
        doc: &Document,
        range: BlockSpan,
    ) -> Result<String, MarkdownError> {
        crate::serialize::serialize_selection_with(doc, range, self)
    }
}
