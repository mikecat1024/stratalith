mod blocks;
mod navigation;
pub use navigation::TextMotion;
pub(super) use navigation::simple_boundary;
mod shortcuts;
use super::{EditStep, EditorEngine, HistoryCommand, Selection};
use crate::collaboration::DocumentOperation;
use crate::{
    Affinity, BlockSpan, Document, Edit, EditError, NodeKind, PositionError, TextBlockPosition,
    Transaction,
};
use std::time::Duration;
use stratalith_document::{TextBlock, builder, kind};

/// Selection gestures operate on the dispatch selection, including changes
/// made by the host since the last edit. They never enter undo history.
#[derive(Clone, Copy)]
pub enum SelectionAction {
    Set,
    SelectAll,
    Left,
    Right,
    ExtendLeft,
    ExtendRight,
    WordLeft,
    WordRight,
    ExtendWordLeft,
    ExtendWordRight,
    ToggleBlock,
    PreviousBlock,
    NextBlock,
    ExtendBlockUp,
    ExtendBlockDown,
}

pub enum Command {
    /// Leave the document, selection and history untouched.
    NoOp,
    Select(SelectionAction),
    MoveBlocksUp,
    MoveBlocksDown,
    Undo,
    Redo,
    /// Clear the document, including structural blocks without caret positions.
    ClearDocument,
    /// Move selected roots (or roots containing the text selection) as a unit.
    /// Destination is a gap in the original top-level block list, starting at zero.
    MoveBlocksTo(usize),
    /// Move the caret without adding an undo entry.
    MoveCaret(TextBlockPosition),
    /// Commit a structural edit as one undo entry. The resulting caret refers
    /// to the document produced by the transaction.
    ApplyTransaction {
        transaction: Transaction,
        caret: TextBlockPosition,
    },
    /// Replaces the selection. A web URL links a nonempty inline selection
    /// when the label can be wrapped in a link. An empty string leaves it intact.
    InsertText(String),
    /// Toggle the given style on text within a single paragraph or heading.
    /// Other selections are left intact. Preserve both ends for further styling.
    ToggleFormat(stratalith_document::InlineFormat),
    /// Set the web destination for a label or remove its link with `None`.
    /// Invalid URLs and mixed selections leave the document and undo log intact.
    SetLink(Option<String>),
    /// Replaces a host-resolved range, recording the dispatch selection for Undo.
    /// Empty content deletes the range. A collapsed empty replacement is a no-op.
    ReplaceRange {
        target: Selection,
        text: String,
    },
    /// Inserts parsed blocks at the target range as one undoable edit.
    Paste {
        target: Selection,
        fragment: Document,
    },
    /// Replace a half-open range of top-level blocks as one undoable edit.
    /// An empty range inserts at the gap. An empty fragment removes the range.
    ReplaceBlocks {
        range: std::ops::Range<usize>,
        fragment: Document,
    },
    /// Deletes the selection or the preceding unit of [`TextBlockPosition`].
    /// At a block boundary, unwraps a list item or joins adjacent inline content.
    /// If the document contains only an empty heading, replaces it with an empty paragraph.
    /// A code block becomes a paragraph only if it was already empty.
    Backspace,
    /// Deletes the selection or the following unit of [`TextBlockPosition`].
    /// At a block boundary, joins adjacent inline content in document order.
    /// A code block becomes a paragraph only if it was already empty.
    Delete,
    /// Delete to the word navigation boundary, falling back to Backspace at block start.
    DeleteWordBackward,
    /// Delete to the word navigation boundary, falling back to Delete at block end.
    DeleteWordForward,
    /// Replaces the selection with a paragraph split or a newline in a code block.
    /// Continues list items and moves heading or quoted suffixes into a paragraph.
    Enter,
    /// Replace the selection with an inline hard break or a literal newline in code.
    InsertHardBreak,
    /// Nest the item containing the selection focus under its previous sibling.
    IndentListItem,
    /// Promote the focused item one list level. A top-level item stays in place.
    OutdentListItem,
}

impl EditorEngine {
    /// Uses the host selection at dispatch. Undo and redo restore the selection
    /// recorded in history. The supplied selection must be valid in the current document.
    /// Returns this command's committed operations in order, including undo and redo.
    /// A no-op returns an empty slice. Errors and no-ops preserve the document and history.
    ///
    /// Supply elapsed time from a common monotonic origin to group consecutive typing.
    /// With `None`, a text insertion forms its own undo step.
    ///
    /// ```
    /// use stratalith_core::{builder, Affinity, TextBlockPosition, Command, EditorEngine, BlockSpan};
    /// let doc = builder::document([builder::paragraph([])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    /// let mut editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
    ///
    /// let committed = editor.execute(Command::InsertText("猫".into()), editor.selection(), None)?;
    ///
    /// assert_eq!(committed.len(), 1);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn execute(
        &mut self,
        command: Command,
        dispatch: Selection,
        now: Option<Duration>,
    ) -> Result<&[DocumentOperation], super::EditorError> {
        self.execute_with_structure_check(command, dispatch, now, |_, _| true)
    }

    /// Apply a command while protecting application-specific tree structure.
    /// The check may normalize block kinds while preserving caret positions.
    /// A rejected step and any steps that depend on it are discarded. This
    /// allows literal typing to survive a rejected shortcut transformation.
    /// Caret moves, text splices and history commands do not use the check.
    ///
    /// ```
    /// use stratalith_core::{Affinity, BlockSpan, Command, EditorEngine, TextBlockPosition, builder};
    /// let doc = builder::document([builder::paragraph([])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    /// let mut editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
    ///
    /// let operations = editor.execute_with_structure_check(
    ///     Command::Enter, editor.selection(), None, |_, after| after.blocks().len() == 1,
    /// )?;
    ///
    /// assert!(operations.is_empty());
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn execute_with_structure_check(
        &mut self,
        command: Command,
        dispatch: Selection,
        now: Option<Duration>,
        accepts: impl Fn(&Document, &mut Document) -> bool,
    ) -> Result<&[DocumentOperation], super::EditorError> {
        let start = self.replica.log.len();
        let clock = self.clock.clone();
        if let Err(error) = self.apply_command(command, dispatch, now, &accepts) {
            self.clock = clock;
            return Err(error);
        }
        Ok(self
            .replica
            .log
            .suffix(start)
            .expect("newly committed edits"))
    }

    fn apply_command(
        &mut self,
        command: Command,
        dispatch: Selection,
        now: Option<Duration>,
        accepts: &impl Fn(&Document, &mut Document) -> bool,
    ) -> Result<(), super::EditorError> {
        match command {
            Command::NoOp => return Ok(()),
            Command::ReplaceBlocks { range, fragment } => {
                self.view().validate(dispatch)?;
                let steps = blocks::replace_range(&self.document, range, &fragment)?;
                return self.commit_steps(dispatch, steps, accepts);
            }
            Command::Select(action) => return self.apply_selection(dispatch, action),
            Command::MoveBlocksTo(gap) => return self.move_blocks(gap, dispatch, accepts),
            Command::MoveBlocksUp | Command::MoveBlocksDown => {
                let range = self.selected_block_range(dispatch)?;
                let gap = if matches!(command, Command::MoveBlocksUp) {
                    range.start.saturating_sub(1)
                } else {
                    (range.end + 1).min(self.document.blocks().len())
                };
                return self.move_blocks(gap, dispatch, accepts);
            }
            _ => {}
        }
        if let Selection::Block(range) = dispatch {
            let [anchor, focus] = self.view().resolve_blocks(range)?;
            let steps = match command {
                Command::Undo => return self.apply_history(HistoryCommand::Undo),
                Command::Redo => return self.apply_history(HistoryCommand::Redo),
                Command::MoveCaret(at) => {
                    return Ok(
                        self.set_selection(self.view().track_selection(BlockSpan::caret(at))?)?
                    );
                }
                Command::ClearDocument => blocks::clear_document(&self.document)?,
                Command::Backspace
                | Command::Delete
                | Command::DeleteWordBackward
                | Command::DeleteWordForward => {
                    blocks::replace_blocks(&self.document, anchor, focus, None)?
                }
                Command::InsertText(text) if !text.is_empty() => blocks::replace_blocks(
                    &self.document,
                    anchor,
                    focus,
                    Some(text_fragment(text)?),
                )?,
                Command::ReplaceRange { target, text } if target == dispatch => {
                    let fragment = if text.is_empty() {
                        None
                    } else {
                        Some(text_fragment(text)?)
                    };
                    blocks::replace_blocks(&self.document, anchor, focus, fragment)?
                }
                Command::Paste { target, fragment }
                    if target == dispatch && !fragment.blocks().is_empty() =>
                {
                    blocks::replace_blocks(&self.document, anchor, focus, Some(fragment))?
                }
                Command::Enter => {
                    return Ok(self.set_selection(
                        self.view()
                            .track_selection(self.view().block_caret(focus))?,
                    )?);
                }
                Command::InsertText(_)
                | Command::ReplaceRange { .. }
                | Command::Paste { .. }
                | Command::ApplyTransaction { .. }
                | Command::ToggleFormat(_)
                | Command::SetLink(_)
                | Command::InsertHardBreak
                | Command::IndentListItem
                | Command::OutdentListItem => return Ok(()),
                Command::NoOp
                | Command::ReplaceBlocks { .. }
                | Command::Select(_)
                | Command::MoveBlocksUp
                | Command::MoveBlocksDown
                | Command::MoveBlocksTo(_) => unreachable!(),
            };
            return self.commit_steps(dispatch, steps, accepts);
        }
        let selection = self.view().resolve_selection(dispatch)?;
        let steps = match command {
            Command::NoOp
            | Command::ReplaceBlocks { .. }
            | Command::Select(_)
            | Command::MoveBlocksUp
            | Command::MoveBlocksDown
            | Command::MoveBlocksTo(_) => unreachable!(),
            Command::ClearDocument => blocks::clear_document(&self.document),
            Command::MoveCaret(caret) => {
                let selection = self.view().track_selection(BlockSpan::caret(caret))?;
                return Ok(self.set_selection(selection)?);
            }
            Command::ApplyTransaction { transaction, caret } => {
                let (document, _) = transaction.stage(&self.document)?;
                let after = BlockSpan::caret(caret);
                after.validate(&document)?;
                Ok(vec![EditStep::standalone(document, after)])
            }
            Command::InsertText(text) if text.is_empty() => Ok(Vec::new()),
            Command::ToggleFormat(style) => self.edit_label(
                selection,
                Edit::ToggleFormat {
                    target: selection,
                    style,
                },
            ),
            Command::SetLink(Some(url)) if !is_web_url(&url) => Ok(Vec::new()),
            Command::SetLink(url) => self.edit_label(
                selection,
                Edit::SetLink {
                    target: selection,
                    url,
                },
            ),
            Command::InsertText(text) => {
                return self.apply_text_input(dispatch, selection, selection, text, now, accepts);
            }
            Command::ReplaceRange { target, text } => {
                let target = if target == dispatch {
                    selection
                } else {
                    self.view().resolve_selection(target)?
                };
                return self.apply_text_input(dispatch, selection, target, text, now, accepts);
            }
            Command::Paste { target, fragment } => paste(
                &self.document,
                self.view().resolve_selection(target)?,
                fragment,
            ),
            Command::InsertHardBreak => {
                replace_with_break(&self.document, selection, LineBreak::Hard)
            }
            Command::IndentListItem => {
                move_list_item(&self.document, selection, Edit::IndentListItem)
            }
            Command::OutdentListItem => {
                move_list_item(&self.document, selection, Edit::OutdentListItem)
            }
            Command::Enter => {
                let steps = replace_with_break(&self.document, selection, LineBreak::Paragraph)?;
                let split = steps
                    .first()
                    .and_then(|step| blocks::list_split_depth(&self.document, step));
                let start = self.replica.log.len();
                self.commit_steps(dispatch, steps, accepts)?;
                if self.replica.log.len() > start
                    && let Some(group) = self.history.open_group_mut()
                {
                    group.list_split_depth = split;
                }
                return Ok(());
            }
            Command::Backspace => {
                match self
                    .history
                    .open_group_mut()
                    .filter(|group| group.after == dispatch)
                    .and_then(|group| group.list_split_depth)
                {
                    Some(depth) => {
                        blocks::rejoin_list_item(&self.document, selection.focus(), depth)
                    }
                    None => delete(&self.document, selection, Direction::Backward),
                }
            }
            Command::Delete => delete(&self.document, selection, Direction::Forward),
            Command::DeleteWordBackward => delete_word(self, selection, Direction::Backward),
            Command::DeleteWordForward => delete_word(self, selection, Direction::Forward),
            Command::Undo => return self.apply_history(HistoryCommand::Undo),
            Command::Redo => return self.apply_history(HistoryCommand::Redo),
        }?;
        self.commit_steps(dispatch, steps, accepts)
    }

    fn apply_text_input(
        &mut self,
        dispatch: Selection,
        before: BlockSpan,
        target: BlockSpan,
        text: String,
        now: Option<Duration>,
        accepts: &impl Fn(&Document, &mut Document) -> bool,
    ) -> Result<(), super::EditorError> {
        let [at, end] = selected_endpoints(&self.document, target)?;
        let collapsed = at.offset == end.offset;
        if at.block == end.block && !(collapsed && text.is_empty()) && !is_web_url(&text) {
            let block = self.document.node(at.block).expect("resolved block");
            let leaf = match (block.kind(), block.children()) {
                (NodeKind::CodeBlock(kind::CodeBlock { code, .. }), []) => Some((block.id(), code)),
                (_, [child]) => match self.document.node(*child).map(|node| node.kind()) {
                    Some(NodeKind::Text(kind::Text(body))) => Some((*child, body)),
                    _ => None,
                },
                _ => None,
            };
            // A partial splice of the sole plain leaf preserves its identity and shape.
            if let Some((leaf, body)) = leaf
                && !body.is_empty()
                && (collapsed || at.offset > 0 || end.offset < body.chars().count())
                && !shortcuts::may_trigger(&text)
            {
                let inserts_text = !text.is_empty();
                let after = TextBlockPosition {
                    offset: at.offset + text.chars().count(),
                    affinity: if inserts_text {
                        Affinity::Upstream
                    } else {
                        at.affinity
                    },
                    ..at
                };
                let splice = deltalith_replica::text::TextSplice {
                    range: at.offset..end.offset,
                    insert: text,
                };
                return self.commit_text_splice(
                    dispatch,
                    leaf,
                    splice,
                    after,
                    now.filter(|_| inserts_text && collapsed && before == target),
                );
            }
        }
        let steps = replace_text(&self.document, before, target, text, now)?;
        self.commit_steps(dispatch, steps, accepts)
    }

    fn edit_label(&self, selection: BlockSpan, edit: Edit) -> Result<Vec<EditStep>, EditError> {
        match Transaction::new([edit]).stage(&self.document) {
            Ok((document, _)) => Ok(vec![EditStep::standalone(document, selection)]),
            Err(EditError::IncompatibleBlockContents) => Ok(Vec::new()),
            Err(error) => Err(error),
        }
    }

    fn commit_steps(
        &mut self,
        dispatch: Selection,
        mut steps: Vec<EditStep>,
        accepts: &impl Fn(&Document, &mut Document) -> bool,
    ) -> Result<(), super::EditorError> {
        let mut accepted = 0;
        for step in &mut steps {
            step.document.merge_adjacent_bullet_lists();
            if !accepts(&self.document, &mut step.document) {
                break;
            }
            accepted += 1;
        }
        let ids = (0..accepted)
            .map(|_| super::issue_operation_id(self.writer, &mut self.clock))
            .collect::<Result<Vec<_>, _>>()?;
        // A conversion can run out of IDs after its input step succeeded.
        // Retain the original tree only for commands with multiple steps.
        let checkpoint = (accepted > 1).then(|| {
            (
                self.document.clone(),
                self.replica.ids.clone(),
                self.replica.log.len(),
            )
        });
        let mut records = Vec::new();
        let mut previous = None;
        if accepted == 0 {
            return Ok(());
        }
        let mut before = self.capture_selection(dispatch);
        for (step, id) in steps.into_iter().zip(ids) {
            let typing_at = step.typing_at;
            match self.commit_edit_step(id, step, previous.as_ref()) {
                Ok((preview, after)) => {
                    let after = self.capture_selection(after);
                    previous = Some(preview);
                    if checkpoint.is_none() {
                        self.record_edit(id, before, after, typing_at);
                        return Ok(());
                    }
                    records.push((id, after, typing_at));
                }
                Err(error) => {
                    if let Some((doc, ids, len)) = checkpoint {
                        self.document = doc;
                        self.replica.ids = ids;
                        self.replica.restore_prefix(len);
                    }
                    return Err(error);
                }
            }
        }
        for (id, after, typing_at) in records {
            self.record_edit(id, before, after, typing_at);
            before = after;
        }
        Ok(())
    }
}

impl EditStep {
    fn track_suffix(&mut self, start: TextBlockPosition, end: TextBlockPosition) {
        let after = if start.block != end.block && self.document.node(end.block).is_some() {
            TextBlockPosition { offset: 0, ..end }
        } else {
            self.after.focus()
        };
        self.suffix = Some((end, after));
    }

    fn standalone(document: Document, after: BlockSpan) -> Self {
        Self {
            document,
            splice: None,
            suffix: None,
            after,
            typing_at: None,
        }
    }
}

enum Direction {
    Backward,
    Forward,
}

enum LineBreak {
    Paragraph,
    Hard,
}

struct TextReplacement {
    start: TextBlockPosition,
    end: TextBlockPosition,
    text: String,
}

impl TextReplacement {
    fn stage(
        self,
        document: &Document,
        cursor: TextBlockPosition,
        affinity: Affinity,
        typing_at: Option<Duration>,
    ) -> Result<EditStep, EditError> {
        let end = self.end;
        let splice = splice_for_single_node(document, self.start, end, &self.text);
        let mut step = EditStep::stage_transaction(
            document,
            self.into_transaction(),
            cursor,
            affinity,
            typing_at,
        )?;
        step.splice = splice;
        step.track_suffix(cursor, end);
        Ok(step)
    }

    fn from_selection(
        document: &Document,
        target: BlockSpan,
        text: String,
    ) -> Result<Self, PositionError> {
        let [start, end] = selected_endpoints(document, target)?;
        Ok(Self { start, end, text })
    }

    fn has_nonempty_range(&self) -> bool {
        self.start != self.end
    }

    fn into_transaction(self) -> Transaction {
        let mut edits = Vec::new();
        if self.has_nonempty_range() {
            edits.push(Edit::Delete(BlockSpan::new(self.start, self.end)));
        }
        if !self.text.is_empty() {
            edits.push(Edit::InsertText {
                at: self.start,
                text: self.text,
            });
        }
        Transaction::new(edits)
    }
}

fn splice_for_single_node(
    document: &Document,
    start: TextBlockPosition,
    end: TextBlockPosition,
    insert: impl Into<String>,
) -> Option<(crate::NodeId, deltalith_replica::text::TextSplice)> {
    let first = start.to_node_position(document).ok()?;
    let last = end.to_node_position(document).ok()?;
    (first.node() == last.node()).then(|| {
        (
            first.node(),
            deltalith_replica::text::TextSplice {
                range: first.node_offset()..last.node_offset(),
                insert: insert.into(),
            },
        )
    })
}

enum TextInput {
    Plain(String),
    Url(String),
}

impl TextInput {
    fn classify(text: String) -> Self {
        if is_web_url(&text) {
            Self::Url(text)
        } else {
            Self::Plain(text)
        }
    }
}

/// A single HTTP(S) URL eligible to become the destination of a selected label.
///
/// ```
/// use stratalith_core::is_web_url;
/// let input = "https://localhost:8080";
///
/// let eligible = is_web_url(input);
///
/// assert!(eligible);
/// ```
pub fn is_web_url(text: &str) -> bool {
    let Some((scheme, rest)) = text.split_once("://") else {
        return false;
    };
    if !(scheme.eq_ignore_ascii_case("https") || scheme.eq_ignore_ascii_case("http"))
        || text
            .chars()
            .any(|c| c.is_whitespace() || c.is_control() || matches!(c, '<' | '>' | '"' | '\\'))
    {
        return false;
    }
    let authority = rest.split(['/', '?', '#']).next().unwrap();
    let host_port = authority.rsplit('@').next().unwrap();
    let (host, port) = if let Some(ipv6) = host_port.strip_prefix('[') {
        let Some((address, tail)) = ipv6.split_once(']') else {
            return false;
        };
        if address.parse::<std::net::Ipv6Addr>().is_err() {
            return false;
        }
        (address, tail)
    } else {
        let end = host_port.find(':').unwrap_or(host_port.len());
        let (host, port) = host_port.split_at(end);
        if host.contains(['[', ']', '|', '^', '%']) {
            return false;
        }
        (host, port)
    };
    !host.is_empty()
        && (port.is_empty()
            || port
                .strip_prefix(':')
                .is_some_and(|p| p.parse::<u16>().is_ok()))
}

fn plain_text_for_paste_splice(fragment: &Document) -> Option<&str> {
    let [block] = fragment.blocks() else {
        return None;
    };
    let paragraph = fragment.node(*block)?;
    if !paragraph.is_kind(kind::Paragraph) {
        return None;
    }
    match paragraph.children() {
        [] => Some(""),
        [leaf] => match fragment.node(*leaf)?.kind() {
            NodeKind::Text(kind::Text(text)) => Some(text),
            _ => None,
        },
        _ => None,
    }
}

fn text_fragment(text: String) -> Result<Document, EditError> {
    Ok(builder::document([builder::paragraph([builder::text(
        text,
    )])])?)
}

fn paste(
    document: &Document,
    target: BlockSpan,
    fragment: Document,
) -> Result<Vec<EditStep>, EditError> {
    if fragment.blocks().is_empty() {
        return Ok(Vec::new());
    }
    let [start, end] = target.ordered_endpoints(document)?;
    let splice = plain_text_for_paste_splice(&fragment)
        .and_then(|text| splice_for_single_node(document, start, end, text));
    let (document, changes) =
        Transaction::new([Edit::InsertFragment { target, fragment }]).stage(document)?;
    let Some(stratalith_document::Change::InsertFragment { caret, suffix, .. }) =
        changes.changes().last()
    else {
        unreachable!("nonempty fragment records its insertion");
    };
    let (after, suffix_start) = (*caret, *suffix);
    Ok(vec![EditStep {
        document,
        after: BlockSpan::caret(after),
        typing_at: None,
        splice,
        suffix: Some((end, suffix_start)),
    }])
}

fn move_list_item(
    document: &Document,
    selection: BlockSpan,
    edit: fn(crate::NodeId) -> Edit,
) -> Result<Vec<EditStep>, EditError> {
    let Ok(item) = document
        .find_ancestor_or_self(selection.focus().block, |node| node.is_kind(kind::ListItem))
    else {
        return Ok(Vec::new());
    };
    match Transaction::new([edit(item.id())]).stage(document) {
        Ok((document, _)) => {
            // Moving the subtree preserves block IDs and offsets at both endpoints.
            Ok(vec![EditStep::standalone(document, selection)])
        }
        Err(EditError::CannotMoveListItem(_)) => Ok(Vec::new()),
        Err(error) => Err(error),
    }
}

// A caret may have two affinities at the same offset. The focus determines
// where typing goes. A nonempty selection is replaced at its ordered start.
fn selected_endpoints(
    document: &Document,
    selection: BlockSpan,
) -> Result<[TextBlockPosition; 2], PositionError> {
    let (anchor, focus) = (selection.anchor(), selection.focus());
    if anchor.block == focus.block && anchor.offset == focus.offset {
        Ok([focus, focus])
    } else {
        selection.ordered_endpoints(document)
    }
}

fn replace_text(
    document: &Document,
    before: BlockSpan,
    target: BlockSpan,
    text: String,
    now: Option<Duration>,
) -> Result<Vec<EditStep>, EditError> {
    let text = match TextInput::classify(text) {
        TextInput::Url(url) => {
            let [_, end] = target.ordered_endpoints(document)?;
            if let Ok((document, _)) = Transaction::new([Edit::Link {
                target,
                url: url.clone(),
            }])
            .stage(document)
            {
                let after = BlockSpan::caret(TextBlockPosition {
                    affinity: Affinity::Downstream,
                    ..end
                });
                return Ok(vec![EditStep::standalone(document, after)]);
            }
            url
        }
        TextInput::Plain(text) => text,
    };
    let replacement = TextReplacement::from_selection(document, target, text)?;
    let at = replacement.start;
    let collapsed = !replacement.has_nonempty_range();
    let inserts_text = !replacement.text.is_empty();
    if collapsed && !inserts_text {
        return Ok(Vec::new());
    }
    let check_shortcut = shortcuts::may_trigger(&replacement.text);
    let input = replacement.stage(
        document,
        TextBlockPosition {
            affinity: Affinity::Downstream,
            ..at
        },
        if inserts_text {
            Affinity::Upstream
        } else {
            at.affinity
        },
        now.filter(|_| inserts_text && collapsed && before == target),
    )?;
    if check_shortcut
        && let Some((document, caret)) =
            shortcuts::stage(&input.document, at.offset, input.after.focus())
    {
        return Ok(vec![
            input,
            EditStep::standalone(document, BlockSpan::caret(caret)),
        ]);
    }
    Ok(vec![input])
}

fn replace_with_break(
    document: &Document,
    selection: BlockSpan,
    replacement: LineBreak,
) -> Result<Vec<EditStep>, EditError> {
    let [at, end] = selected_endpoints(document, selection)?;
    let collapsed = at == end;
    let edit = match replacement {
        LineBreak::Hard => Edit::InsertHardBreak(at),
        LineBreak::Paragraph
            if matches!(
                document.node(at.block).unwrap().kind(),
                NodeKind::CodeBlock(_)
            ) =>
        {
            Edit::InsertText {
                at,
                text: "\n".into(),
            }
        }
        LineBreak::Paragraph => {
            let (document, after) = blocks::stage_paragraph_break(document, selection)?;
            let mut step = EditStep::standalone(document, BlockSpan::caret(after));
            step.track_suffix(at, end);
            return Ok(vec![step]);
        }
    };
    let mut edits = Vec::new();
    if !collapsed {
        edits.push(Edit::Delete(selection));
    }
    edits.push(edit);
    // Follow the insertion or split even when the input targeted upstream text.
    let cursor = TextBlockPosition {
        affinity: Affinity::Downstream,
        ..at
    };
    let mut input = EditStep::stage_transaction(
        document,
        Transaction::new(edits),
        cursor,
        Affinity::Downstream,
        None,
    )?;
    input.track_suffix(at, end);
    Ok(vec![input])
}

fn delete_word(
    editor: &EditorEngine,
    selection: BlockSpan,
    direction: Direction,
) -> Result<Vec<EditStep>, EditError> {
    let doc = editor.document();
    let [start, end] = selected_endpoints(doc, selection)?;
    let motion = match direction {
        Direction::Backward => TextMotion::WordLeft,
        Direction::Forward => TextMotion::WordRight,
    };
    let target = if start == end
        && let Some(edge) = navigation::within_block(editor, start, motion)?
    {
        BlockSpan::new(start, edge)
    } else {
        selection
    };
    delete(doc, target, direction)
}

fn delete(
    document: &Document,
    selection: BlockSpan,
    direction: Direction,
) -> Result<Vec<EditStep>, EditError> {
    let [at, end] = selected_endpoints(document, selection)?;
    let collapsed = at == end;
    if collapsed {
        let boundary = match direction {
            Direction::Backward => at.offset == 0,
            Direction::Forward => at.offset == TextBlock::new(document, at.block)?.cursor_len(),
        };
        if boundary
            && let Some((after, caret)) = blocks::remove_empty_neighbor(document, at, &direction)
        {
            return Ok(vec![EditStep::standalone(after, BlockSpan::caret(caret))]);
        }
        if boundary
            && let Some(neighbor) = blocks::adjacent_block(document, at.block, &direction)
            && let Some(node) = document.node(neighbor)
            && node.children().is_empty()
            && matches!(
                node.kind(),
                NodeKind::ThematicBreak(_) | NodeKind::BlockHtml(_) | NodeKind::ExtensionBlock(_)
            )
        {
            let (document, _) = Transaction::new([Edit::RemoveNode(neighbor)]).stage(document)?;
            return Ok(vec![EditStep::standalone(document, BlockSpan::caret(at))]);
        }
    }
    if collapsed
        && let Some((document, caret)) =
            blocks::stage_block_exit_on_delete(document, at, &direction)
    {
        return Ok(vec![EditStep::standalone(
            document,
            BlockSpan::caret(caret),
        )]);
    }
    let target = if collapsed {
        let Some(target) = delete_target_at_caret(document, at, &direction) else {
            return Ok(Vec::new());
        };
        target
    } else {
        selection
    };
    let affinity = if collapsed
        && matches!(direction, Direction::Backward)
        && at.offset > 0
        && in_mark_before(document, at)
    {
        Affinity::Upstream
    } else {
        at.affinity
    };
    let replacement = TextReplacement::from_selection(document, target, String::new())?;
    let step = replacement.stage(document, at, affinity, None)?;
    Ok(vec![step])
}

fn delete_target_at_caret(
    document: &Document,
    at: TextBlockPosition,
    direction: &Direction,
) -> Option<BlockSpan> {
    let offset = match direction {
        Direction::Backward => at.offset.checked_sub(1),
        Direction::Forward => (at.offset < TextBlock::new(document, at.block).ok()?.cursor_len())
            .then(|| at.offset + 1),
    };
    if let Some(offset) = offset {
        return Some(BlockSpan::new(at, TextBlockPosition { offset, ..at }));
    }

    blocks::range_to_join_adjacent_blocks(document, at, direction)
}

fn in_mark_before(document: &Document, at: TextBlockPosition) -> bool {
    let position = crate::TextBlockPosition {
        affinity: crate::Affinity::Upstream,
        ..at
    };
    let Ok(point) = position.to_node_position(document) else {
        return false;
    };
    document
        .find_ancestor_or_self(point.node(), |n| {
            matches!(
                n.kind(),
                NodeKind::Code(_) | NodeKind::Strong(_) | NodeKind::Emphasis(_)
            )
        })
        .is_ok()
}

#[cfg(test)]
mod tests {
    use super::plain_text_for_paste_splice;
    use stratalith_document::builder::{document, paragraph, strong, text};

    #[test]
    fn rejected_conversion_does_not_publish_the_input_or_consume_redo() {
        use super::{Affinity, BlockSpan, Command, EditorEngine, TextBlockPosition, replace_text};

        let doc = document([paragraph([])]).unwrap();
        let at = TextBlockPosition {
            block: doc.blocks()[0],
            offset: 0,
            affinity: Affinity::Downstream,
        };
        let mut editor = EditorEngine::new(doc, BlockSpan::caret(at)).unwrap();
        let input = Command::InsertText("猫".into());
        editor.execute(input, editor.selection(), None).unwrap();
        editor
            .execute(Command::Undo, editor.selection(), None)
            .unwrap();
        let before = editor.snapshot();
        let log = editor.operations().to_vec();
        let next = editor.document().unissued_node_ids().next();
        let span = editor.view().selection_positions();
        let mut steps = replace_text(editor.document(), span, span, "- ".into(), None).unwrap();
        assert_eq!(steps.len(), 2);
        // The second step references a nonexistent suffix. Its input has
        // already acquired a fresh node ID when the conversion is rejected.
        let missing = steps[1].document.unissued_node_ids().next().unwrap();
        steps[1].suffix = Some((
            at,
            TextBlockPosition {
                block: missing,
                ..at
            },
        ));

        let result = editor.commit_steps(editor.selection(), steps, &|_, _| true);

        assert!(result.is_err());
        assert_eq!(editor.operations(), log);
        assert_eq!(editor.snapshot(), before);
        assert_eq!(editor.document().unissued_node_ids().next(), next);
        editor
            .execute(Command::Redo, editor.selection(), None)
            .unwrap();
        assert_eq!(
            editor.document().text_content(at.block).as_deref(),
            Some("猫")
        );
    }

    #[test]
    fn only_empty_or_single_text_paragraphs_qualify_for_splicing() {
        for (blocks, expected) in [
            (vec![paragraph([])], Some("")),
            (vec![paragraph([text("milk")])], Some("milk")),
            (vec![paragraph([strong([text("milk")])])], None),
            (vec![paragraph([text("mi"), text("lk")])], None),
            (vec![paragraph([]), paragraph([])], None),
        ] {
            let fragment = document(blocks).unwrap();

            let text = plain_text_for_paste_splice(&fragment);

            assert_eq!(text, expected);
        }
    }
}
