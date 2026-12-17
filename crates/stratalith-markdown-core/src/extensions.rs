use crate::MarkdownError;
use crate::builder::{RegisteredBlock, RegisteredInline};
use stratalith_core::{Command, EditorEngine, Selection, SelectionAction};
use stratalith_document::{
    Affinity, BlockSpan, Document, Node, NodeId, NodeKind, TextBlockPosition, kind,
};

/// Registration order breaks ties at the same marker.
pub trait InlineExtension {
    fn id(&self) -> &'static str;
    fn marker(&self) -> char;
    fn matches_marker(&self, c: char) -> bool {
        self.marker() == c
    }
    fn supports(&self, _kind: &NodeKind) -> bool {
        false
    }
    fn escapes_punctuation(&self) -> bool {
        false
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

/// The selected block and inline rules, in matching order.
pub struct Markdown<'a> {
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

    /// Copy whole roots as Markdown, preserving structural blocks even if they contain no text.
    ///
    /// ```
    /// use stratalith_core::{Affinity, BlockSpan, EditorEngine, TextBlockPosition};
    /// use stratalith_markdown_core::Markdown;
    /// let md = Markdown::from_rules(&[], &[])?;
    /// let doc = md.parse("hello")?;
    /// let block = doc.blocks()[0];
    /// let editor = EditorEngine::new(doc, BlockSpan::caret(TextBlockPosition {
    ///     block, offset: 0, affinity: Affinity::Downstream,
    /// }))?;
    /// let selection = editor.view().track_blocks(block, block)?;
    ///
    /// let text = md.copy_selection(&editor, selection)?;
    ///
    /// assert_eq!(text.trim_end(), "hello");
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn copy_selection(
        &self,
        editor: &EditorEngine,
        selection: Selection,
    ) -> Result<String, MarkdownError> {
        let view = editor.view();
        let doc = editor.document();
        match selection {
            Selection::Text(_) => self.serialize_selection(
                doc,
                view.resolve_selection(selection)
                    .map_err(MarkdownError::Position)?,
            ),
            Selection::Block(range) => {
                let [a, b] = view
                    .resolve_blocks(range)
                    .map_err(MarkdownError::Position)?;
                let fragment = doc.extract_blocks(a, b).map_err(MarkdownError::Position)?;
                self.serialize_fragment(&fragment)
            }
        }
    }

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
        crate::paste::paste_command_with(editor, range, source, self)
    }

    /// Check a proposed edit. Saved drafts with structural violations can be
    /// repaired or removed. Unmodified invalid subtrees remain editable elsewhere.
    ///
    /// ```
    /// use stratalith_markdown_core::Markdown;
    /// let markdown = Markdown::from_rules(&[], &[])?;
    /// let before = markdown.parse("one")?;
    /// let after = markdown.parse("one\n\ntwo")?;
    ///
    /// let accepted = markdown.accepts_structure(&before, &after);
    ///
    /// assert!(accepted);
    /// # Ok::<(), stratalith_markdown_core::MarkdownError>(())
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
                    if !self.extensions().any(|codec| {
                        codec.heading_marker(heading.level).is_some()
                            || codec.heading_underline(heading.level).is_some()
                    }) => {}
                NodeKind::List(_) | NodeKind::BlockQuote(_)
                    if !self.extensions().any(|codec| codec.supports(node.kind())) => {}
                NodeKind::Emphasis(_) | NodeKind::Strong(_) | NodeKind::Code(_)
                    if !self
                        .inline_extensions()
                        .any(|codec| codec.supports(node.kind())) => {}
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
    /// use stratalith_markdown_core::{BlockAction, Markdown};
    /// let md = Markdown::from_rules(&[], &[])?;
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
        if matches!(selection, Selection::Block(_)) {
            return Ok(match action {
                BlockAction::Backspace => Command::Backspace,
                BlockAction::Delete => Command::Delete,
                BlockAction::Input(text) => Command::InsertText(text.into()),
                BlockAction::Paste(text) => self
                    .paste_command(editor, selection, text)?
                    .unwrap_or(Command::InsertText(String::new())),
                BlockAction::Left => Command::Select(SelectionAction::Left),
                BlockAction::Right => Command::Select(SelectionAction::Right),
                BlockAction::Enter => Command::Enter,
                _ => Command::InsertText(String::new()),
            });
        }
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
            BlockAction::Left => return Ok(Command::Select(SelectionAction::Left)),
            BlockAction::Right => return Ok(Command::Select(SelectionAction::Right)),
            BlockAction::AppendRow
            | BlockAction::AppendColumn
            | BlockAction::InsertRow(_)
            | BlockAction::InsertColumn(_)
            | BlockAction::DeleteRow
            | BlockAction::DeleteColumn
            | BlockAction::MoveRow(_)
            | BlockAction::MoveColumn(_) => {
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
            ExtensionStart::Stream(_) | ExtensionStart::Paragraph(_) => return Ok(Command::Enter),
            ExtensionStart::CurrentLine(_) | ExtensionStart::Emit(_) => (caret.block, line),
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
            Some(NodeKind::Heading(_)) => {
                matches!(opener, ExtensionStart::Emit(crate::Block::Heading(..)))
            }
            Some(NodeKind::ThematicBreak(_)) => {
                matches!(opener, ExtensionStart::Emit(crate::Block::Rule))
            }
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
