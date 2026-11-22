use super::EditStep;
use crate::{
    Affinity, BlockKind, BlockPosition, Document, Edit, EditError, NodeKind, PositionError,
    Selection, Transaction,
};
use std::time::Duration;

pub enum InputCommand {
    /// Replaces the selection. A web URL links a nonempty inline selection
    /// when the label can be wrapped in a link. An empty string leaves it intact.
    InsertText(String),
    /// Replaces a host-resolved range, recording the dispatch selection for Undo.
    /// Empty content deletes the range. A collapsed empty replacement is a no-op.
    ReplaceRange { target: Selection, text: String },
    /// Inserts parsed blocks at the target range as one undoable edit.
    Paste {
        target: Selection,
        fragment: Document,
    },
    /// Deletes the selection or the preceding unit of [`BlockPosition`].
    /// At a block boundary, unwraps a list item or joins adjacent inline content.
    /// If the document contains only an empty heading, replaces it with an empty paragraph.
    Backspace,
    /// Deletes the selection or the following unit of [`BlockPosition`].
    /// At a block boundary, joins adjacent inline content in document order.
    Delete,
    /// Replaces the selection with a paragraph split or a newline in a code block.
    /// Continues list items and moves heading or quoted suffixes into a paragraph.
    Enter,
    /// Insert a hard break. Within one code block, move the surviving suffix
    /// to a sibling paragraph and place the caret at its start.
    InsertHardBreak,
    /// Nest the item containing the selection focus under its previous sibling.
    IndentListItem,
    /// Promote the focused item one list level. A top-level item stays in place.
    OutdentListItem,
}

impl InputCommand {
    pub(super) fn prepare_edit(
        self,
        document: &Document,
        selection: Selection,
        now: Option<Duration>,
    ) -> Result<Vec<EditStep>, EditError> {
        match self {
            Self::InsertText(text) if text.is_empty() => Ok(Vec::new()),
            Self::InsertText(text) => replace_text(document, selection, selection, text, now),
            Self::ReplaceRange { target, text } => {
                target.range(document)?;
                replace_text(document, selection, target, text, now)
            }
            Self::Paste { target, fragment } => paste(document, target, &fragment),
            Self::InsertHardBreak => insert_hard_break(document, selection),
            Self::IndentListItem => move_list_item(document, selection, Edit::IndentListItem),
            Self::OutdentListItem => move_list_item(document, selection, Edit::OutdentListItem),
            Self::Enter => replace_with_break(document, selection, LineBreak::Paragraph),
            Self::Backspace => delete(document, selection, Direction::Backward),
            Self::Delete => delete(document, selection, Direction::Forward),
        }
    }
}

impl EditStep {
    fn standalone(document: Document, after: Selection) -> Self {
        Self {
            document,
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
    start: BlockPosition,
    end: BlockPosition,
    text: String,
}

impl TextReplacement {
    fn resolve(
        document: &Document,
        target: Selection,
        text: String,
    ) -> Result<Self, PositionError> {
        let (start, end) = selected_endpoints(document, target)?;
        Ok(Self { start, end, text })
    }

    fn removes_text(&self) -> bool {
        self.start != self.end
    }

    fn into_transaction(self) -> Transaction {
        let mut edits = Vec::new();
        if self.removes_text() {
            edits.push(Edit::Delete(Selection {
                anchor: self.start,
                focus: self.end,
            }));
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

enum TextInput {
    Plain(String),
    Url(String),
}

enum LineBreakAction {
    HardBreak,
    ExitCodeBlock(crate::Range),
}

impl LineBreakAction {
    fn for_selection(document: &Document, range: crate::Range) -> Option<Self> {
        let in_code = |at: BlockPosition| {
            matches!(
                document.node(at.block).unwrap().kind(),
                NodeKind::Block(BlockKind::CodeBlock { .. })
            )
        };
        match (in_code(range.start()), in_code(range.end())) {
            (true, true) if range.start().block == range.end().block => {
                Some(Self::ExitCodeBlock(range))
            }
            (false, false) => Some(Self::HardBreak),
            _ => None,
        }
    }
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

fn is_web_url(text: &str) -> bool {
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

fn paste(
    document: &Document,
    target: Selection,
    fragment: &Document,
) -> Result<Vec<EditStep>, EditError> {
    if fragment.blocks().is_empty() {
        return Ok(Vec::new());
    }
    let mut document = document.edit_snapshot();
    let after = document.insert_fragment(target, fragment)?;
    Ok(vec![EditStep::standalone(
        document,
        Selection::caret(after),
    )])
}

fn insert_hard_break(
    document: &Document,
    selection: Selection,
) -> Result<Vec<EditStep>, EditError> {
    let range = selection.range(document)?;
    match LineBreakAction::for_selection(document, range) {
        Some(LineBreakAction::ExitCodeBlock(range)) => {
            let mut document = document.edit_snapshot();
            let block = document.exit_code_block(&range);
            let after = Selection::caret(BlockPosition {
                block,
                offset: 0,
                affinity: Affinity::Downstream,
            });
            Ok(vec![EditStep::standalone(document, after)])
        }
        Some(LineBreakAction::HardBreak) => {
            replace_with_break(document, selection, LineBreak::Hard)
        }
        None => Ok(Vec::new()),
    }
}

fn move_list_item(
    document: &Document,
    selection: Selection,
    edit: fn(crate::NodeId) -> Edit,
) -> Result<Vec<EditStep>, EditError> {
    let item = std::iter::successors(document.node(selection.focus.block), |node| {
        node.parent().and_then(|id| document.node(id))
    })
    .find(|node| matches!(node.kind(), NodeKind::Block(BlockKind::ListItem)));
    let Some(item) = item else {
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
    selection: Selection,
) -> Result<(BlockPosition, BlockPosition), PositionError> {
    let Selection { anchor, focus } = selection;
    if anchor.block == focus.block && anchor.offset == focus.offset {
        Ok((focus, focus))
    } else {
        let range = selection.range(document)?;
        Ok((range.start(), range.end()))
    }
}

fn replace_text(
    document: &Document,
    before: Selection,
    target: Selection,
    text: String,
    now: Option<Duration>,
) -> Result<Vec<EditStep>, EditError> {
    let text = match TextInput::classify(text) {
        TextInput::Url(url) => {
            let range = target.range(document)?;
            if let Some(document) = document.linked_selection(&range, &url) {
                let after = Selection::caret(BlockPosition {
                    affinity: Affinity::Downstream,
                    ..range.end()
                });
                return Ok(vec![EditStep::standalone(document, after)]);
            }
            url
        }
        TextInput::Plain(text) => text,
    };
    let replacement = TextReplacement::resolve(document, target, text)?;
    let at = replacement.start;
    let collapsed = !replacement.removes_text();
    let inserts_text = !replacement.text.is_empty();
    if collapsed && !inserts_text {
        return Ok(Vec::new());
    }
    let check_shortcut = Document::may_trigger_input_shortcut(&replacement.text);
    let input = EditStep::stage_transaction(
        document,
        replacement.into_transaction(),
        BlockPosition {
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
        && let Some((document, caret)) = input.document.input_shortcut(at.offset, input.after.focus)
    {
        return Ok(vec![
            input,
            EditStep::standalone(document, Selection::caret(caret)),
        ]);
    }
    Ok(vec![input])
}

fn replace_with_break(
    document: &Document,
    selection: Selection,
    replacement: LineBreak,
) -> Result<Vec<EditStep>, EditError> {
    let (at, end) = selected_endpoints(document, selection)?;
    let collapsed = at == end;
    let edit = match replacement {
        LineBreak::Hard => Edit::InsertHardBreak(at),
        LineBreak::Paragraph
            if matches!(
                document.node(at.block).unwrap().kind(),
                NodeKind::Block(BlockKind::CodeBlock { .. })
            ) =>
        {
            Edit::InsertText {
                at,
                text: "\n".into(),
            }
        }
        LineBreak::Paragraph => {
            let mut document = document.edit_snapshot();
            if !collapsed {
                document.apply_edit(Edit::Delete(selection), &mut Vec::new())?;
            }
            let after = document.enter_at(at)?;
            return Ok(vec![EditStep::standalone(
                document,
                Selection::caret(after),
            )]);
        }
    };
    let mut edits = Vec::new();
    if !collapsed {
        edits.push(Edit::Delete(selection));
    }
    edits.push(edit);
    // Follow the insertion or split even when the input targeted upstream text.
    let cursor = BlockPosition {
        affinity: Affinity::Downstream,
        ..at
    };
    let input = EditStep::stage_transaction(
        document,
        Transaction::new(edits),
        cursor,
        Affinity::Downstream,
        None,
    )?;
    Ok(vec![input])
}

fn delete(
    document: &Document,
    selection: Selection,
    direction: Direction,
) -> Result<Vec<EditStep>, EditError> {
    let (at, end) = selected_endpoints(document, selection)?;
    let collapsed = at == end;
    if collapsed
        && matches!(direction, Direction::Backward)
        && let Some((document, caret)) = document.exit_block_on_backspace(at)
    {
        return Ok(vec![EditStep::standalone(
            document,
            Selection::caret(caret),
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
        && document.in_mark_before(at)
    {
        Affinity::Upstream
    } else {
        at.affinity
    };
    let replacement = TextReplacement::resolve(document, target, String::new())?;
    let step =
        EditStep::stage_transaction(document, replacement.into_transaction(), at, affinity, None)?;
    Ok(vec![step])
}

fn delete_target_at_caret(
    document: &Document,
    at: BlockPosition,
    direction: &Direction,
) -> Option<Selection> {
    let offset = match direction {
        Direction::Backward => at.offset.checked_sub(1),
        Direction::Forward => (at.offset < document.block_len(at.block)).then(|| at.offset + 1),
    };
    if let Some(offset) = offset {
        return Some(Selection {
            anchor: at,
            focus: BlockPosition { offset, ..at },
        });
    }

    document.boundary_join(at, matches!(direction, Direction::Backward))
}
