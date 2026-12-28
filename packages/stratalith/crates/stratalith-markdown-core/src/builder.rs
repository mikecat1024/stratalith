use crate::{BlockExtension, BlockRule, InlineExtension, InlineRule, Markdown, MarkdownError};

// Rule sets can borrow shared tables. Individually registered rules can carry
// configuration owned by this dialect.
pub(crate) enum Rule<'a, T: ?Sized> {
    Shared(&'a T),
    Owned(Box<T>),
}

impl<T: ?Sized> std::ops::Deref for Rule<'_, T> {
    type Target = T;

    fn deref(&self) -> &T {
        match self {
            Self::Shared(rule) => rule,
            Self::Owned(rule) => rule,
        }
    }
}

pub(crate) type RegisteredBlock<'a> = Rule<'a, dyn BlockExtension + 'a>;
pub(crate) type RegisteredInline<'a> = Rule<'a, dyn InlineExtension + 'a>;

/// A group of rules inserted at the point where [MarkdownBuilder::plugin] is called.
/// Append to the supplied builder to preserve earlier registrations.
///
/// ```
/// use stratalith_markdown_core::{BlockExtension, Markdown, MarkdownBuilder, MarkdownPlugin};
/// struct Notes;
/// struct Note;
/// impl BlockExtension for Note {
///     fn id(&self) -> &'static str { "note" }
/// }
/// impl<'a> MarkdownPlugin<'a> for Notes {
///     fn register(self, builder: MarkdownBuilder<'a>) -> MarkdownBuilder<'a> {
///         builder.block(Note)
///     }
/// }
///
/// let duplicate = Markdown::builder().plugin(Notes).block(Note).build();
///
/// assert!(duplicate.is_err());
/// ```
pub trait MarkdownPlugin<'a> {
    fn register(self, builder: MarkdownBuilder<'a>) -> MarkdownBuilder<'a>;
}

/// Registration order determines priority within each kind of rule.
/// Validation runs once, after all plugins and individual rules are registered.
#[must_use]
pub struct MarkdownBuilder<'a> {
    pub(crate) slashes: Vec<crate::SlashCommand>,
    blocks: Vec<RegisteredBlock<'a>>,
    inlines: Vec<RegisteredInline<'a>>,
}

impl<'a> Markdown<'a> {
    /// Start with no rules, even when plugins are available.
    ///
    /// ```
    /// use stratalith_markdown_core::Markdown;
    /// let source = "# literal";
    ///
    /// let md = Markdown::builder().build()?;
    /// let doc = md.parse(source)?;
    ///
    /// assert_eq!(doc.text_content(doc.blocks()[0]).as_deref(), Some(source));
    /// # Ok::<(), stratalith_markdown_core::MarkdownError>(())
    /// ```
    pub fn builder() -> MarkdownBuilder<'a> {
        MarkdownBuilder {
            slashes: Vec::new(),
            blocks: Vec::new(),
            inlines: Vec::new(),
        }
    }
}

impl<'a> MarkdownBuilder<'a> {
    /// See [MarkdownPlugin] for an example of grouping rules.
    ///
    /// ```
    /// use stratalith_markdown_core::{Markdown, MarkdownBuilder, MarkdownPlugin};
    /// struct OptionalRules;
    /// impl<'a> MarkdownPlugin<'a> for OptionalRules {
    ///     fn register(self, builder: MarkdownBuilder<'a>) -> MarkdownBuilder<'a> {
    ///         builder.rules(&[], &[])
    ///     }
    /// }
    ///
    /// let dialect = Markdown::builder().plugin(OptionalRules).build();
    ///
    /// assert!(dialect.is_ok());
    /// ```
    pub fn plugin(self, plugin: impl MarkdownPlugin<'a>) -> Self {
        plugin.register(self)
    }

    /// Append borrowed rules without taking ownership of their implementations.
    ///
    /// ```
    /// use stratalith_markdown_core::{BlockExtension, Markdown};
    /// struct Note;
    /// impl BlockExtension for Note {
    ///     fn id(&self) -> &'static str { "note" }
    /// }
    /// let note = Note;
    ///
    /// let dialect = Markdown::builder().rules(&[&note], &[]).build();
    ///
    /// assert!(dialect.is_ok());
    /// ```
    pub fn rules(mut self, blocks: &[BlockRule<'a>], inlines: &[InlineRule<'a>]) -> Self {
        self.blocks.extend(blocks.iter().copied().map(Rule::Shared));
        self.inlines
            .extend(inlines.iter().copied().map(Rule::Shared));
        self
    }

    /// Append an owned block rule.
    ///
    /// ```
    /// use stratalith_markdown_core::{BlockExtension, BlockWriter, ExtensionStart, ExtensionBlock, Markdown, MarkdownError, OpenExtension};
    /// use stratalith_document::{Document, Node};
    ///
    /// struct Divider;
    /// struct DividerBlock;
    ///
    /// impl OpenExtension for DividerBlock {
    ///     fn push(&mut self, _line: &str) -> bool { false }
    ///     fn finish(self: Box<Self>) -> Result<ExtensionBlock, MarkdownError> {
    ///         Ok(ExtensionBlock { data: String::new(), children: vec![] })
    ///     }
    /// }
    ///
    /// impl BlockExtension for Divider {
    ///     fn id(&self) -> &'static str { "example.divider" }
    ///     fn start(&self, previous: Option<&str>, line: &str) -> Option<ExtensionStart> {
    ///         (previous.is_none() && line == ":::divider")
    ///             .then(|| ExtensionStart::CurrentLine(Box::new(DividerBlock)))
    ///     }
    ///     fn write(
    ///         &self, _doc: &Document, _root: &Node,
    ///         _writer: &BlockWriter<'_>,
    ///     ) -> Result<String, MarkdownError> {
    ///         Ok(":::divider".into())
    ///     }
    /// }
    ///
    /// let source = ":::divider";
    ///
    /// let markdown = Markdown::builder().block(Divider).build()?;
    /// let doc = markdown.parse(source)?;
    /// let output = markdown.serialize(&doc)?;
    ///
    /// assert_eq!(output, ":::divider\n");
    /// # Ok::<(), MarkdownError>(())
    /// ```
    pub fn block(mut self, rule: impl BlockExtension + 'a) -> Self {
        self.blocks.push(Rule::Owned(Box::new(rule)));
        self
    }

    /// Append an owned inline rule.
    ///
    /// ```
    /// use stratalith_markdown_core::{InlineExtension, Markdown};
    /// struct Tag;
    /// impl InlineExtension for Tag {
    ///     fn id(&self) -> &'static str { "tag" }
    ///     fn marker(&self) -> char { '@' }
    /// }
    ///
    /// let dialect = Markdown::builder().inline(Tag).build();
    ///
    /// assert!(dialect.is_ok());
    /// ```
    pub fn inline(mut self, rule: impl InlineExtension + 'a) -> Self {
        self.inlines.push(Rule::Owned(Box::new(rule)));
        self
    }

    /// Reject empty or duplicate IDs across both registries and invalid inline markers.
    ///
    /// ```
    /// use stratalith_markdown_core::Markdown;
    /// let builder = Markdown::builder();
    ///
    /// let dialect = builder.build();
    ///
    /// assert!(dialect.is_ok());
    /// ```
    pub fn build(self) -> Result<Markdown<'a>, MarkdownError> {
        Markdown {
            slashes: self.slashes,
            blocks: self.blocks,
            inlines: self.inlines,
        }
        .validated()
    }
}
