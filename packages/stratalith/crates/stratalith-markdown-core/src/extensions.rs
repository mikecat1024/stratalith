use crate::MarkdownError;
use stratalith_core::Command;
use stratalith_document::{BlockSpan, Document, Node, NodeId, NodeKind};

pub enum InlinePlacement {
    Anywhere,
    /// A leading atom. Typing and pasting before it starts the label.
    Prefix,
    Invalid,
}

/// Registration order breaks ties at the same marker.
pub trait InlineExtension {
    fn id(&self) -> &'static str;
    fn marker(&self) -> char;
    /// Check an atom owned by this extension in its current document context.
    ///
    /// ```
    /// use stratalith_document::{builder, kind};
    /// use stratalith_markdown_core::{InlineExtension, InlinePlacement};
    /// struct Mention;
    /// impl InlineExtension for Mention {
    ///     fn id(&self) -> &'static str { "mention" }
    ///     fn marker(&self) -> char { '@' }
    /// }
    /// let atom = kind::ExtensionInline { id: "mention".into(), data: "alice".into() };
    /// let doc = builder::document([builder::paragraph([builder::inline(atom, [])])])?;
    /// let node = doc.walk().last().unwrap();
    ///
    /// let placement = Mention.placement(&doc, node);
    ///
    /// assert!(matches!(placement, InlinePlacement::Anywhere));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    fn placement(&self, _doc: &Document, _node: &Node) -> InlinePlacement {
        InlinePlacement::Anywhere
    }

    /// Return replacement data when the user activates this atom.
    /// By default inline objects have no activation behavior.
    ///
    /// ```
    /// use stratalith_markdown_core::InlineExtension;
    /// struct Mention;
    /// impl InlineExtension for Mention {
    ///     fn id(&self) -> &'static str { "mention" }
    ///     fn marker(&self) -> char { '@' }
    /// }
    ///
    /// let replacement = Mention.activate("alice");
    ///
    /// assert!(replacement.is_none());
    /// ```
    fn activate(&self, _data: &str) -> Option<String> {
        None
    }
    /// Handle typing shortcuts and editing around an inline object.
    /// Enclosing block extensions take priority.
    ///
    /// ```
    /// use stratalith_document::{Affinity, BlockSpan, TextBlockPosition, builder};
    /// use stratalith_markdown_core::{BlockAction, InlineExtension};
    /// struct Mention;
    /// impl InlineExtension for Mention {
    ///     fn id(&self) -> &'static str { "mention" }
    ///     fn marker(&self) -> char { '@' }
    /// }
    /// let doc = builder::document([builder::paragraph([])])?;
    /// let span = BlockSpan::caret(TextBlockPosition {
    ///     block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream,
    /// });
    ///
    /// let command = Mention.command(&doc, span, BlockAction::Enter);
    ///
    /// assert!(command.is_none());
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    fn command(
        &self,
        _doc: &Document,
        _span: BlockSpan,
        _action: BlockAction<'_>,
    ) -> Option<Command> {
        None
    }
    fn matches_marker(&self, c: char) -> bool {
        self.marker() == c
    }
    fn supports(&self, _kind: &NodeKind) -> bool {
        false
    }
    fn escapes_punctuation(&self) -> bool {
        false
    }
    /// Return true to backslash-escape this ASCII punctuation in literal text.
    /// A contextual rule can protect punctuation inside a token such as a URL.
    ///
    /// ```
    /// use stratalith_markdown_core::InlineExtension;
    /// struct Tag;
    /// impl InlineExtension for Tag {
    ///     fn id(&self) -> &'static str { "tag" }
    ///     fn marker(&self) -> char { '#' }
    /// }
    ///
    /// let escaped = Tag.escape_literal("a#", 1);
    ///
    /// assert!(!escaped);
    /// ```
    fn escape_literal(&self, text: &str, offset: usize) -> bool {
        text[offset..].starts_with(self.marker()) && self.parse(&text[offset..]).is_some()
    }
    /// Contextual rules can inspect adjacent text and cache searches within this paragraph.
    fn scan(&self, input: &mut crate::InlineInput<'_>) -> Option<InlineMatch> {
        self.parse(&input.source[input.offset..])
    }
    /// Opt in to conversion when the user finishes typing a delimiter.
    fn finishes_input(&self, _text: &str) -> bool {
        false
    }
    /// Match a prefix, including delimiters, measured in UTF-8 bytes.
    fn parse(&self, _source: &str) -> Option<InlineMatch> {
        None
    }
    fn write(&self, _data: &str) -> Result<String, MarkdownError> {
        Err(MarkdownError::MissingExtension(self.id().into()))
    }
}

pub struct InlineMatch {
    pub bytes: usize,
    pub value: InlineValue,
}

pub enum InlineValue {
    Atom(String),
    Node(crate::Inline),
    Exclusive(crate::Inline),
    Delimiter(crate::Delimiter),
    Open(crate::Span),
    Close(&'static str),
}

pub enum ExtensionStart {
    Emit(crate::Block),
    /// The first line is passed to the state only after this rule wins.
    Stream(Box<dyn crate::BlockState>),
    Paragraph(fn(String) -> crate::Block),

    CurrentLine(Box<dyn OpenExtension>),
    WithPreviousLine(Box<dyn OpenExtension>),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BlockAction<'a> {
    Input(&'a str),
    Paste(&'a str),
    Left,
    Right,
    Tab,
    BackTab,
    AppendRow,
    AppendColumn,
    InsertRow(usize),
    InsertColumn(usize),
    DeleteRow,
    DeleteColumn,
    MoveRow(usize),
    MoveColumn(usize),
    Enter,
    Backspace,
    Delete,
}

/// Both callbacks use the document's active Markdown extensions.
pub struct BlockWriter<'a> {
    pub inlines: &'a dyn Fn(&[NodeId]) -> Result<String, MarkdownError>,
    pub blocks: &'a dyn Fn(&[NodeId]) -> Result<String, MarkdownError>,
    pub clipboard: bool,
}

/// A codec for a block syntax. The same ID identifies its nodes in documents
/// and snapshots. Registration order resolves competing block openers.
pub trait BlockExtension {
    fn id(&self) -> &'static str;

    /// Recognize an opening line, optionally consuming the last line of an
    /// open paragraph. This also runs during serialization to escape literal
    /// text that would otherwise reopen the extension.
    fn start(&self, _previous: Option<&str>, _line: &str) -> Option<ExtensionStart> {
        None
    }
    fn recognize(&self, previous: Option<&str>, line: crate::Line<'_>) -> Option<ExtensionStart> {
        if line.indent() > 3 {
            return None;
        }
        self.start(previous, line.content())
    }
    /// Transform the text left after reference collection. The first matching
    /// rule wins. Unclaimed text stays in an ordinary paragraph.
    fn paragraph(&self, _text: &str) -> Option<crate::Block> {
        None
    }
    fn collect<'s>(&self, source: &'s str, _refs: &mut crate::References) -> &'s str {
        source
    }
    fn supports(&self, _kind: &NodeKind) -> bool {
        false
    }
    fn heading_underline(&self, _level: stratalith_document::HeadingLevel) -> Option<&'static str> {
        None
    }

    /// Supply the spelling for native nodes handled by this rule.
    fn heading_marker(&self, _level: stratalith_document::HeadingLevel) -> Option<String> {
        None
    }
    fn thematic_break(&self) -> Option<&'static str> {
        None
    }

    /// Override clipboard output for a selection within this extension.
    fn copy(
        &self,
        _doc: &Document,
        _selection: BlockSpan,
    ) -> Option<Result<String, MarkdownError>> {
        None
    }

    /// Return None to use the normal editing behavior.
    fn command(
        &self,
        _doc: &Document,
        _selection: BlockSpan,
        _action: BlockAction,
    ) -> Option<Command> {
        None
    }

    /// Check each owned node, including nested nodes with the same ID.
    fn valid(&self, _doc: &Document, _node: &Node) -> bool {
        true
    }

    /// Recognize typed prefixes before built-in input shortcuts.
    fn input(&self, _doc: &Document, _selection: BlockSpan, _text: &str) -> Option<Command> {
        None
    }

    /// Format a node using the editor's ordinary inline Markdown serializer
    /// for text-bearing children.
    fn write(
        &self,
        _doc: &Document,
        _root: &Node,
        _writer: &BlockWriter<'_>,
    ) -> Result<String, MarkdownError> {
        Err(MarkdownError::MissingExtension(self.id().into()))
    }
}

/// State of a block being read, up to a line the
/// extension declines. Returning false leaves the line for the block parser.
pub trait OpenExtension {
    /// Receive indented source including blank lines and CommonMark openers.
    fn accepts_block_starts(&self) -> bool {
        false
    }

    fn push(&mut self, line: &str) -> bool;
    fn finish(self: Box<Self>) -> Result<ExtensionBlock, MarkdownError>;
}

pub struct ExtensionBlock {
    pub data: String,
    pub children: Vec<ExtensionChild>,
}

pub enum ExtensionChild {
    Block(ExtensionBlock),
    /// A paragraph whose source is resolved with the document's link references.
    Inlines(String),
    /// Parse nested blocks in the same reference and extension context.
    Markdown(String),
    /// Editable literal source with no nested Markdown interpretation.
    Source(String),
}

pub type BlockRule<'a> = &'a dyn BlockExtension;
pub type InlineRule<'a> = &'a dyn InlineExtension;
