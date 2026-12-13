use crate::MarkdownError;
use stratalith_core::{Command, EditorEngine, Selection};
use stratalith_document::{
    Affinity, BlockSpan, Document, Node, NodeId, NodeKind, TextBlockPosition, kind,
};

/// An atomic inline syntax. Registration order breaks ties at the same marker.
/// The lexer skips escaped markers and consumes code spans before their contents.
pub trait InlineExtension {
    fn id(&self) -> &'static str;
    fn marker(&self) -> char;
    /// Opt in to conversion when the user finishes typing a delimiter.
    fn finishes_input(&self, _text: &str) -> bool {
        false
    }
    /// Match a prefix, including delimiters, measured in UTF-8 bytes.
    fn parse(&self, source: &str) -> Option<InlineMatch>;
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
    Text(String),
    Code(String),
    Html(String),
}

pub enum ExtensionStart {
    /// Emit native CommonMark nodes to retain standard editing and rendering.
    Heading(stratalith_document::HeadingLevel, String),
    ThematicBreak,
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
    fn start(&self, previous: Option<&str>, line: &str) -> Option<ExtensionStart>;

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

#[cfg_attr(test, derive(Debug, PartialEq))]
pub struct ExtensionBlock {
    pub data: String,
    pub children: Vec<ExtensionChild>,
}

#[cfg_attr(test, derive(Debug, PartialEq))]
pub enum ExtensionChild {
    Block(ExtensionBlock),
    /// A paragraph whose source is resolved with the document's link references.
    Inlines(String),
    /// Parse nested blocks in the same reference and extension context.
    Markdown(String),
    /// Editable literal source with no nested Markdown interpretation.
    Source(String),
}

/// Ordered recognizers. Blank lines and the paragraph fallback are intrinsic.
#[derive(Clone, Copy)]
pub enum BlockRule<'a> {
    IndentedCode,
    SetextHeading,
    FencedCode,
    BlockQuote,
    List,
    Html,
    LinkDefinition,
    Extension(&'a dyn BlockExtension),
}

#[derive(Clone, Copy)]
pub enum InlineRule<'a> {
    Autolink,
    Escape,
    CodeSpan,
    Image,
    Link,
    Emphasis,
    Extension(&'a dyn InlineExtension),
}

pub const COMMONMARK_BLOCKS: &[BlockRule<'static>] = &[
    BlockRule::IndentedCode,
    BlockRule::SetextHeading,
    BlockRule::Extension(&crate::commonmark::AtxHeading),
    BlockRule::FencedCode,
    BlockRule::Extension(&crate::commonmark::ThematicBreak),
    BlockRule::BlockQuote,
    BlockRule::List,
    BlockRule::Html,
    BlockRule::LinkDefinition,
];
pub const COMMONMARK_INLINES: &[InlineRule<'static>] = &[
    InlineRule::Extension(&crate::commonmark::Entity),
    InlineRule::Autolink,
    InlineRule::Extension(&crate::commonmark::InlineHtml),
    InlineRule::Escape,
    InlineRule::CodeSpan,
    InlineRule::Image,
    InlineRule::Link,
    InlineRule::Emphasis,
];

/// Markdown conversions with a caller-selected set of block extensions.
///
/// ```
/// use stratalith_markdown::Markdown;
///
/// let markdown = Markdown::new(&[])?;
/// let source = "An **important** note.\n";
///
/// let document = markdown.parse(source)?;
/// let exported = markdown.serialize(&document)?;
///
/// assert_eq!(exported, source);
/// # Ok::<(), stratalith_markdown::MarkdownError>(())
/// ```
pub struct Markdown<'a> {
    pub(crate) blocks: std::borrow::Cow<'a, [BlockRule<'a>]>,
    pub(crate) inlines: std::borrow::Cow<'a, [InlineRule<'a>]>,
}

impl<'a> Markdown<'a> {
    pub const COMMONMARK: Self = Self {
        blocks: std::borrow::Cow::Borrowed(COMMONMARK_BLOCKS),
        inlines: std::borrow::Cow::Borrowed(COMMONMARK_INLINES),
    };

    /// Select and order standard and application syntax together. First match wins.
    ///
    /// ```
    /// use stratalith_markdown::{BlockRule, InlineRule, Markdown};
    /// let md = Markdown::from_rules(&[BlockRule::Extension(&stratalith_markdown::commonmark::AtxHeading)], &[InlineRule::CodeSpan])?;
    ///
    /// let doc = md.parse("# `code` and *literal*")?;
    ///
    /// assert_eq!(doc.walk().count(), 3);
    /// # Ok::<(), stratalith_markdown::MarkdownError>(())
    /// ```
    pub fn from_rules(
        blocks: &[BlockRule<'a>],
        inlines: &[InlineRule<'a>],
    ) -> Result<Self, MarkdownError> {
        Self {
            blocks: blocks.to_vec().into(),
            inlines: inlines.to_vec().into(),
        }
        .validated()
    }

    pub(crate) fn extensions(&self) -> impl Iterator<Item = &'a dyn BlockExtension> + '_ {
        self.blocks.iter().filter_map(|rule| match rule {
            BlockRule::Extension(codec) => Some(*codec),
            _ => None,
        })
    }

    pub(crate) fn inline_extensions(&self) -> impl Iterator<Item = &'a dyn InlineExtension> + '_ {
        self.inlines.iter().filter_map(|rule| match rule {
            InlineRule::Extension(codec) => Some(*codec),
            _ => None,
        })
    }

    fn validated(self) -> Result<Self, MarkdownError> {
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
        if self
            .inline_extensions()
            .any(|c| !c.marker().is_ascii_punctuation() || c.marker() == '\\')
        {
            return Err(MarkdownError::Unrepresentable(
                "Inline markers must be escapable punctuation",
            ));
        }
        Ok(self)
    }

    /// Builds a configuration with unique extension IDs.
    ///
    /// ```
    /// use stratalith_markdown::{BlockExtension, BlockWriter, ExtensionStart, ExtensionBlock, Markdown, MarkdownError, OpenExtension};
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
    /// let extensions: [&dyn BlockExtension; 1] = [&Divider];
    ///
    /// let markdown = Markdown::new(&extensions)?;
    /// let doc = markdown.parse(":::divider")?;
    /// let output = markdown.serialize(&doc)?;
    ///
    /// assert_eq!(output, ":::divider\n");
    /// # Ok::<(), MarkdownError>(())
    /// ```
    pub fn new(extensions: &'a [&'a dyn BlockExtension]) -> Result<Self, MarkdownError> {
        let mut md = Self::COMMONMARK;
        md.blocks
            .to_mut()
            .extend(extensions.iter().copied().map(BlockRule::Extension));
        md.validated()
    }

    /// Inline markers must be escapable ASCII punctuation. IDs are unique across both registries.
    ///
    /// ```
    /// use stratalith_markdown::Markdown;
    /// let blocks = Markdown::COMMONMARK;
    ///
    /// let md = blocks.with_inlines(&[])?;
    ///
    /// assert!(md.parse("ordinary text").is_ok());
    /// # Ok::<(), stratalith_markdown::MarkdownError>(())
    /// ```
    pub fn with_inlines(
        mut self,
        inlines: &'a [&'a dyn InlineExtension],
    ) -> Result<Self, MarkdownError> {
        self.inlines
            .to_mut()
            .splice(..0, inlines.iter().copied().map(InlineRule::Extension));
        self.validated()
    }

    /// Resolves registered block syntax and shared CommonMark inlines.
    ///
    /// ```
    /// use stratalith_document::NodeKind;
    /// use stratalith_markdown::Markdown;
    ///
    /// let doc = Markdown::COMMONMARK.parse("**a**")?;
    ///
    /// assert!(doc.walk().any(|node| matches!(node.kind(), NodeKind::Strong(_))));
    /// # Ok::<(), stratalith_markdown::MarkdownError>(())
    /// ```
    pub fn parse(&self, source: &str) -> Result<Document, MarkdownError> {
        crate::parser::parse_with(source, self)
    }

    /// Writes a document only if it can be read back with this configuration.
    ///
    /// ```
    /// use stratalith_document::{builder, kind};
    /// use stratalith_markdown::{Markdown, MarkdownError};
    ///
    /// let divider = kind::ExtensionBlock { id: "example.divider".into(), data: String::new() };
    /// let doc = builder::document([builder::block(divider, [])])?;
    ///
    /// let error = Markdown::COMMONMARK.serialize(&doc).unwrap_err();
    ///
    /// assert!(matches!(error, MarkdownError::MissingExtension(id) if id == "example.divider"));
    /// # Ok::<(), stratalith_markdown::MarkdownError>(())
    /// ```
    pub fn serialize(&self, doc: &Document) -> Result<String, MarkdownError> {
        crate::serialize::serialize_with(doc, self)
    }

    /// Formats a fragment without a final document line ending.
    ///
    /// ```
    /// use stratalith_markdown::Markdown;
    ///
    /// let markdown = Markdown::COMMONMARK;
    /// let doc = markdown.parse("*a*")?;
    ///
    /// let source = markdown.serialize_fragment(&doc)?;
    ///
    /// assert_eq!(source, "*a*");
    /// # Ok::<(), stratalith_markdown::MarkdownError>(())
    /// ```
    pub fn serialize_fragment(&self, doc: &Document) -> Result<String, MarkdownError> {
        crate::serialize::serialize_fragment_with(doc, self)
    }

    /// Formats selected content for the clipboard. A selection contained in
    /// one paragraph inside an extension copies its inline contents.
    ///
    /// ```
    /// use stratalith_document::{Affinity, BlockSpan, TextBlockPosition};
    /// use stratalith_markdown::Markdown;
    ///
    /// let markdown = Markdown::COMMONMARK;
    /// let doc = markdown.parse("**a** text")?;
    /// let from = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    /// let range = BlockSpan::new(from, TextBlockPosition { offset: 1, ..from });
    ///
    /// let source = markdown.serialize_selection(&doc, range)?;
    ///
    /// assert_eq!(source, "**a**");
    /// # Ok::<(), stratalith_markdown::MarkdownError>(())
    /// ```
    pub fn serialize_selection(
        &self,
        doc: &Document,
        range: BlockSpan,
    ) -> Result<String, MarkdownError> {
        crate::serialize::serialize_selection_with(doc, range, self)
    }

    /// Prepares a paste using the same extensions as regular document input.
    ///
    /// ```
    /// use stratalith_core::{Affinity, BlockSpan, Command, EditorEngine, TextBlockPosition};
    /// use stratalith_markdown::{Markdown, parse};
    ///
    /// let doc = parse("a")?;
    /// let caret = BlockSpan::caret(TextBlockPosition {
    ///     block: doc.blocks()[0], offset: 1, affinity: Affinity::Upstream,
    /// });
    /// let editor = EditorEngine::new(doc, caret)?;
    ///
    /// let command = Markdown::COMMONMARK.paste_command(&editor, editor.selection(), "**b**")?;
    ///
    /// assert!(matches!(command, Some(Command::Paste { .. })));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn paste_command(
        &self,
        editor: &EditorEngine,
        range: Selection,
        source: &str,
    ) -> Result<Option<Command>, MarkdownError> {
        let span = editor
            .view()
            .resolve_selection(range)
            .map_err(MarkdownError::Position)?;
        if let Some(command) =
            self.custom_command(editor.document(), span, BlockAction::Paste(source))
        {
            return Ok(Some(command));
        }
        crate::paste::paste_command_with(editor, range, source, self)
    }

    /// Check a proposed edit. Saved drafts with structural violations can be
    /// repaired or removed. Unmodified invalid subtrees remain editable elsewhere.
    ///
    /// ```
    /// use stratalith_markdown::Markdown;
    /// let markdown = Markdown::COMMONMARK;
    /// let before = markdown.parse("one")?;
    /// let after = markdown.parse("one\n\ntwo")?;
    ///
    /// let accepted = markdown.accepts_structure(&before, &after);
    ///
    /// assert!(accepted);
    /// # Ok::<(), stratalith_markdown::MarkdownError>(())
    /// ```
    pub fn accepts_structure(&self, before: &Document, after: &Document) -> bool {
        after.walk().all(|node| {
            match node.kind() {
                NodeKind::ExtensionBlock(block) => {
                    let Some(codec) = self.extensions().find(|codec| codec.id() == block.id) else {
                        return true;
                    };
                    return codec.valid(after, node) || unchanged(before, after, node);
                }
                NodeKind::Heading(heading)
                    if !self
                        .extensions()
                        .any(|codec| codec.heading_marker(heading.level).is_some())
                        && !self
                            .blocks
                            .iter()
                            .any(|rule| matches!(rule, BlockRule::SetextHeading)) => {}
                NodeKind::List(_)
                    if !self
                        .blocks
                        .iter()
                        .any(|rule| matches!(rule, BlockRule::List)) => {}
                NodeKind::BlockQuote(_)
                    if !self
                        .blocks
                        .iter()
                        .any(|rule| matches!(rule, BlockRule::BlockQuote)) => {}
                NodeKind::Emphasis(_) | NodeKind::Strong(_)
                    if !self
                        .inlines
                        .iter()
                        .any(|rule| matches!(rule, InlineRule::Emphasis)) => {}
                NodeKind::Code(_)
                    if !self
                        .inlines
                        .iter()
                        .any(|rule| matches!(rule, InlineRule::CodeSpan)) => {}
                _ => return true,
            }
            before
                .node(node.id())
                .is_some_and(|old| old.kind() == node.kind())
        })
    }

    fn inline_shortcut(
        &self,
        editor: &EditorEngine,
        span: BlockSpan,
        text: &str,
    ) -> Result<Option<Command>, MarkdownError> {
        use stratalith_document::{TextBlock, builder};
        let at = span.focus();
        if text.is_empty()
            || span.anchor().block != at.block
            || span.anchor().offset != at.offset
            || !self
                .inline_extensions()
                .any(|codec| codec.finishes_input(text))
        {
            return Ok(None);
        }
        let doc = editor.document();
        let block = TextBlock::new(doc, at.block).map_err(MarkdownError::Position)?;
        let mut offset = 0;
        for leaf in block.cursor_walk() {
            let end = offset + usize::from(leaf.cursor_len());
            if offset < at.offset
                && at.offset <= end
                && let Some(NodeKind::Text(kind::Text(value))) = doc.node(leaf.id()).map(Node::kind)
            {
                let mut prefix: String = value.chars().take(at.offset - offset).collect();
                let typed = prefix.len();
                prefix.push_str(text);
                let Ok(Some(atom)) = crate::parser::parse_inline_shortcut(&prefix, &self.inlines)
                else {
                    return Ok(None);
                };
                if atom.start > typed
                    || !self
                        .inline_extensions()
                        .any(|codec| codec.id() == atom.value.id && codec.finishes_input(text))
                {
                    return Ok(None);
                }
                let start = TextBlockPosition {
                    offset: offset + prefix[..atom.start].chars().count(),
                    ..at
                };
                let target = editor
                    .view()
                    .track_selection(BlockSpan::new(start, at))
                    .map_err(MarkdownError::Position)?;
                let fragment =
                    builder::document([builder::paragraph([builder::inline(atom.value, [])])])?;
                return Ok(Some(Command::Paste { target, fragment }));
            }
            offset = end;
        }
        Ok(None)
    }

    pub(crate) fn custom_command(
        &self,
        doc: &Document,
        span: BlockSpan,
        action: BlockAction<'_>,
    ) -> Option<Command> {
        let mut current = doc.node(span.focus().block);
        while let Some(node) = current {
            if let NodeKind::ExtensionBlock(block) = node.kind()
                && let Some(codec) = self.extensions().find(|codec| codec.id() == block.id)
                && let Some(command) = codec.command(doc, span, action)
            {
                return Some(command);
            }
            current = node.parent().and_then(|id| doc.node(id));
        }
        None
    }

    /// Dispatch editing actions to the closest extension before applying defaults.
    ///
    /// ```
    /// use stratalith_core::{Affinity, BlockSpan, Command, EditorEngine, TextBlockPosition};
    /// use stratalith_markdown::{BlockAction, Markdown};
    /// let md = Markdown::COMMONMARK;
    /// let doc = md.parse("Hello")?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    /// let editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
    ///
    /// let command = md.command(&editor, editor.selection(), BlockAction::Tab)?;
    ///
    /// assert!(matches!(command, Command::IndentListItem));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn command(
        &self,
        editor: &EditorEngine,
        selection: Selection,
        action: BlockAction,
    ) -> Result<Command, MarkdownError> {
        let view = editor.view();
        let span = view
            .resolve_selection(selection)
            .map_err(MarkdownError::Position)?;
        let doc = editor.document();
        let caret = span.focus();
        if let Some(command) = self.custom_command(doc, span, action) {
            return Ok(command);
        }
        match action {
            BlockAction::Input(text) => {
                if let Some(command) = self
                    .extensions()
                    .find_map(|codec| codec.input(doc, span, text))
                {
                    return Ok(command);
                }
                if let Some(command) = self.inline_shortcut(editor, span, text)? {
                    return Ok(command);
                }
                return Ok(Command::ReplaceRange {
                    target: selection,
                    text: text.into(),
                });
            }
            BlockAction::Paste(text) => {
                return crate::paste::paste_command_with(editor, selection, text, self)
                    .map(|cmd| cmd.unwrap_or_else(|| Command::InsertText(String::new())));
            }
            BlockAction::Left | BlockAction::Right => {
                return Ok(Command::InsertText(String::new()));
            }

            BlockAction::Tab => return Ok(Command::IndentListItem),
            BlockAction::BackTab => return Ok(Command::OutdentListItem),
            BlockAction::Backspace => return Ok(Command::Backspace),
            BlockAction::Delete => return Ok(Command::Delete),
            BlockAction::Enter => {}
        }
        if self.extensions().next().is_none()
            || (span.anchor().block, span.anchor().offset) != (caret.block, caret.offset)
        {
            return Ok(Command::Enter);
        }
        let Some(line) = plain_paragraph(doc, caret.block) else {
            return Ok(Command::Enter);
        };
        if line.is_empty() || caret.offset != line.chars().count() {
            return Ok(Command::Enter);
        }
        let siblings = doc
            .node(caret.block)
            .and_then(Node::parent)
            .and_then(|id| doc.node(id))
            .map_or(doc.blocks(), Node::children);
        let previous = siblings
            .windows(2)
            .find(|pair| pair[1] == caret.block)
            .and_then(|pair| plain_paragraph(doc, pair[0]).map(|text| (pair[0], text)));
        let Some((codec, opener)) = self.extensions().find_map(|codec| {
            codec
                .start(previous.as_ref().map(|(_, text)| text.as_str()), &line)
                .map(|start| (codec, start))
        }) else {
            return Ok(Command::Enter);
        };
        let (first, source) = match opener {
            ExtensionStart::CurrentLine(_)
            | ExtensionStart::Heading(..)
            | ExtensionStart::ThematicBreak => (caret.block, line),
            ExtensionStart::WithPreviousLine(_) => {
                let Some((id, text)) = previous else {
                    return Ok(Command::Enter);
                };
                (id, format!("{text}\n{line}"))
            }
        };
        let Ok(fragment) = self.parse(&source) else {
            return Ok(Command::Enter);
        };
        let [root] = fragment.blocks() else {
            return Ok(Command::Enter);
        };
        let recognized = match fragment.node(*root).map(Node::kind) {
            Some(NodeKind::ExtensionBlock(block)) => block.id == codec.id(),
            Some(NodeKind::Heading(_)) => matches!(opener, ExtensionStart::Heading(..)),
            Some(NodeKind::ThematicBreak(_)) => matches!(opener, ExtensionStart::ThematicBreak),
            _ => false,
        };
        if !recognized {
            return Ok(Command::Enter);
        }
        let start = TextBlockPosition {
            block: first,
            offset: 0,
            affinity: Affinity::Downstream,
        };
        let target = view
            .track_selection(BlockSpan::new(start, caret))
            .map_err(MarkdownError::Position)?;
        Ok(Command::Paste { target, fragment })
    }
}

fn unchanged(before: &Document, after: &Document, node: &Node) -> bool {
    before.node(node.id()).is_some_and(|old| {
        old.parent() == node.parent()
            && old.kind() == node.kind()
            && old.children() == node.children()
            && node
                .children()
                .iter()
                .all(|id| unchanged(before, after, after.node(*id).unwrap()))
    })
}

fn plain_paragraph(doc: &Document, id: NodeId) -> Option<String> {
    let node = doc.node(id)?;
    if !matches!(node.kind(), NodeKind::Paragraph(_)) {
        return None;
    }
    let mut text = String::new();
    for child in node.children() {
        let NodeKind::Text(kind::Text(part)) = doc.node(*child)?.kind() else {
            return None;
        };
        text.push_str(part);
    }
    Some(text)
}
