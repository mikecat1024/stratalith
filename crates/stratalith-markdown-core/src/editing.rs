mod paste;
mod shortcuts;

use crate::{BlockAction, ExtensionStart, InlinePlacement, Markdown, MarkdownError};
use stratalith_core::{Command, EditorEngine, Selection, SelectionAction};
use stratalith_document::{
    Affinity, BlockSpan, Document, Node, NodeId, NodeKind, TextBlockPosition, kind,
};

impl Markdown<'_> {
    /// Activate a leading marker from the keyboard, keeping the caret in its label.
    ///
    /// ```
    /// use stratalith_document::{Affinity, TextBlockPosition};
    /// use stratalith_markdown_core::Markdown;
    /// let md = Markdown::builder().build()?;
    /// let doc = md.parse("text")?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 2, affinity: Affinity::Downstream };
    ///
    /// let command = md.activate_leading_inline(&doc, at);
    ///
    /// assert!(command.is_none());
    /// # Ok::<(), stratalith_markdown_core::MarkdownError>(())
    /// ```
    pub fn activate_leading_inline(
        &self,
        doc: &Document,
        caret: TextBlockPosition,
    ) -> Option<Command> {
        let mut command = self.activate_inline(doc, TextBlockPosition { offset: 0, ..caret })?;
        if caret.offset > 0
            && let Command::ApplyTransaction { caret: target, .. } = &mut command
        {
            *target = caret;
        }
        Some(command)
    }

    /// Activate the atom immediately after `at` as a single undoable edit.
    /// Ordinary text and extensions without an action return `None`.
    ///
    /// ```
    /// use stratalith_document::{Affinity, TextBlockPosition};
    /// use stratalith_markdown_core::Markdown;
    /// let md = Markdown::builder().build()?;
    /// let doc = md.parse("plain")?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    ///
    /// let command = md.activate_inline(&doc, at);
    ///
    /// assert!(command.is_none());
    /// # Ok::<(), stratalith_markdown_core::MarkdownError>(())
    /// ```
    pub fn activate_inline(&self, doc: &Document, mut at: TextBlockPosition) -> Option<Command> {
        use stratalith_document::{Edit, Transaction};
        at.affinity = Affinity::Downstream;
        let position = at.to_node_position(doc).ok()?;
        if position.node_offset() != 0 {
            return None;
        }
        let node = doc.node(position.node())?;
        let NodeKind::ExtensionInline(value) = node.kind() else {
            return None;
        };
        let rule = self
            .inline_extensions()
            .find(|rule| rule.id() == value.id)?;
        let data = rule.activate(&value.data)?;
        Some(Command::ApplyTransaction {
            transaction: Transaction::new([Edit::SetExtensionData {
                block: node.id(),
                data,
            }]),
            caret: TextBlockPosition {
                offset: at.offset + 1,
                affinity: Affinity::Upstream,
                ..at
            },
        })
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
                    return codec.valid(after, node)
                        || preexisting_violation(before, after, node, |old| {
                            !codec.valid(before, old)
                        });
                }
                NodeKind::ExtensionInline(_) => {
                    return !matches!(self.placement(after, node), InlinePlacement::Invalid)
                        || preexisting_violation(before, after, node, |old| {
                            matches!(self.placement(before, old), InlinePlacement::Invalid)
                        });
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

    fn placement(&self, doc: &Document, node: &Node) -> InlinePlacement {
        let NodeKind::ExtensionInline(atom) = node.kind() else {
            return InlinePlacement::Anywhere;
        };
        self.inline_extensions()
            .find(|rule| rule.id() == atom.id)
            .map_or(InlinePlacement::Anywhere, |rule| rule.placement(doc, node))
    }

    fn insertion_target(
        &self,
        editor: &EditorEngine,
        selection: Selection,
        span: BlockSpan,
    ) -> Result<Selection, MarkdownError> {
        let at = span.focus();
        let doc = editor.document();
        if at.offset == 0
            && span.anchor().offset == 0
            && at.block == span.anchor().block
            && let Some(first) = doc
                .node(at.block)
                .and_then(|block| block.children().first())
                .and_then(|id| doc.node(*id))
            && matches!(self.placement(doc, first), InlinePlacement::Prefix)
        {
            return editor
                .view()
                .track_selection(BlockSpan::caret(TextBlockPosition {
                    offset: 1,
                    affinity: Affinity::Downstream,
                    ..at
                }))
                .map_err(MarkdownError::Position);
        }
        Ok(selection)
    }

    fn custom_command(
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
                    .unwrap_or(Command::NoOp),
                BlockAction::Left => Command::Select(SelectionAction::Left),
                BlockAction::Right => Command::Select(SelectionAction::Right),
                BlockAction::Enter => Command::Enter,
                BlockAction::Tab
                | BlockAction::BackTab
                | BlockAction::AppendRow
                | BlockAction::AppendColumn
                | BlockAction::InsertRow(_)
                | BlockAction::InsertColumn(_)
                | BlockAction::DeleteRow
                | BlockAction::DeleteColumn
                | BlockAction::MoveRow(_)
                | BlockAction::MoveColumn(_) => Command::NoOp,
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
        if let BlockAction::Input(text) = action {
            let target = self.insertion_target(editor, selection, span)?;
            if target != selection {
                return Ok(Command::ReplaceRange {
                    target,
                    text: text.into(),
                });
            }
        }
        if let Some(command) = self
            .inline_extensions()
            .find_map(|rule| rule.command(doc, span, action))
        {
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
                return Ok(self
                    .paste_text(editor, selection, span, text)?
                    .unwrap_or(Command::NoOp));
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
                return Ok(Command::NoOp);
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

fn preexisting_violation(
    before: &Document,
    after: &Document,
    node: &Node,
    invalid_before: impl FnOnce(&Node) -> bool,
) -> bool {
    unchanged(before, after, node) && before.node(node.id()).is_some_and(invalid_before)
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inapplicable_actions_and_empty_pastes_are_explicit_no_ops() {
        let md = Markdown::builder().build().unwrap();
        let doc = md.parse("label").unwrap();
        let block = doc.blocks()[0];
        let at = TextBlockPosition {
            block,
            offset: 0,
            affinity: Affinity::Downstream,
        };
        let editor = EditorEngine::new(doc, BlockSpan::caret(at)).unwrap();
        let blocks = editor.view().track_blocks(block, block).unwrap();
        for (selection, action) in [
            (blocks, BlockAction::Tab),
            (blocks, BlockAction::Paste("")),
            (editor.selection(), BlockAction::DeleteColumn),
            (editor.selection(), BlockAction::Paste("")),
        ] {
            let command = md.command(&editor, selection, action).unwrap();

            assert!(matches!(command, Command::NoOp));
        }
    }
}
