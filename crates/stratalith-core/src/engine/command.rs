mod blocks;
mod empty_text;
mod endpoints;
mod input;
mod replacement;
mod shortcuts;
pub(super) mod text_step;

use endpoints::selected_endpoints;
use input::{Intent, Plan, StagedInput};
use super::{
    EditStep, EditorEngine, EditorError, HistoryCommand, MappedDocument, OperationId, Replica,
    Selection, publication::Record,
};
use crate::collaboration::{DocumentOperation, tree::Destination};
use crate::{
    Affinity, BlockSpan, Document, Edit, EditError, NodeKind, PositionError, TextBlockPosition,
    Transaction,
};
use std::time::Duration;
use stratalith_document::{DocumentError, TextBlock, kind};

pub enum Command {
    Undo,
    Redo,
    /// Replaces the selection. A web URL links a nonempty inline selection
    /// when the label can be wrapped in a link. An empty string leaves it intact.
    InsertText(String),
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
    /// Deletes the selection or the preceding unit of [`TextBlockPosition`].
    /// At a block boundary, unwraps a list item or joins adjacent inline content.
    /// If the document contains only an empty heading, replaces it with an empty paragraph.
    Backspace,
    /// Deletes the selection or the following unit of [`TextBlockPosition`].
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
    ) -> Result<&[DocumentOperation], EditorError> {
        let start = self.replica.operations().len();
        self.apply_command(command, dispatch, now)?;
        Ok(&self.replica.operations()[start..])
    }

    fn apply_command(
        &mut self,
        command: Command,
        dispatch: Selection,
        now: Option<Duration>,
    ) -> Result<(), EditorError> {
        let selection = self.view().resolve_selection(dispatch)?;
        let steps = match command {
            Command::InsertText(text) => {
                return self.apply_text_input(dispatch, selection, selection, text, Intent::Insert, now);
            }
            Command::ReplaceRange { target, text } => {
                let target = if target == dispatch {
                    selection
                } else {
                    self.view().resolve_selection(target)?
                };
                return self.apply_text_input(dispatch, selection, target, text, Intent::Replace, now);
            }
            Command::Paste { target, fragment } => paste(
                &self.document,
                self.view().resolve_selection(target)?,
                fragment,
            ),
            Command::InsertHardBreak => insert_hard_break(&self.document, selection),
            Command::IndentListItem => {
                move_list_item(&self.document, selection, Edit::IndentListItem)
            }
            Command::OutdentListItem => {
                move_list_item(&self.document, selection, Edit::OutdentListItem)
            }
            Command::Enter => replace_with_break(&self.document, selection, LineBreak::Paragraph),
            Command::Backspace => delete(&self.document, selection, Direction::Backward),
            Command::Delete => delete(&self.document, selection, Direction::Forward),
            Command::Undo => return self.apply_history(HistoryCommand::Undo),
            Command::Redo => return self.apply_history(HistoryCommand::Redo),
        }?;
        self.commit_steps(dispatch, steps)
    }

    fn apply_text_input(
        &mut self,
        dispatch: Selection,
        before: BlockSpan,
        target: BlockSpan,
        text: String,
        intent: Intent,
        now: Option<Duration>,
    ) -> Result<(), EditorError> {
        let now = now.map(|at| at.as_nanos());
        let url = is_web_url(&text);
        match input::plan(&self.document, before, target, text, url, intent)? {
            Plan::NoOp => Ok(()),
            Plan::Direct { node, splice, after, typing } => {
                self.commit_text_splice(dispatch, node, splice, after, input::timing(typing, now))
            }
            Plan::Stage(input) => {
                let steps = replace_text(&self.document, target, input, now)?;
                self.commit_steps(dispatch, steps)
            }
        }
    }

    fn commit_steps(
        &mut self,
        dispatch: Selection,
        steps: Vec<EditStep>,
    ) -> Result<(), EditorError> {
        self.commit_steps_with_ids(dispatch, steps, self.document.unissued_node_ids())
    }

    fn commit_steps_with_ids(
        &mut self,
        dispatch: Selection,
        steps: Vec<EditStep>,
        fresh: impl Iterator<Item = crate::NodeId>,
    ) -> Result<(), EditorError> {
        super::submission::submit(
            &mut self.history,
            &mut self.selection,
            &mut self.clock,
            self.writer,
            dispatch,
            &steps,
            EditorError::ClockExhausted,
            |steps, ids, compound, records| {
                self.replica.transact(&mut self.document, compound, |replica, target| {
                    write_steps(replica, target, fresh, steps, ids, records)
                })
            },
        )
    }
}

fn write_steps(
    replica: &mut Replica,
    target: &mut Destination<'_>,
    fresh: impl Iterator<Item = crate::NodeId>,
    steps: &[EditStep],
    ids: &[OperationId],
    records: &mut Vec<Record>,
) -> Result<(), EditorError> {
    let mut context = (replica, target, fresh);
    super::step_batch::apply(
        &mut context,
        steps,
        ids,
        records,
        |(replica, target, fresh), previous, id, step| {
            // Each patch addresses the preceding preview's nodes.
            let before = match &previous {
                None => MappedDocument::new(target.view(), &replica.ids),
                Some((doc, ids)) => MappedDocument::new(doc, ids),
            };
            let (op, preview_ids) = replica.prepare_local_patch(
                id,
                before,
                &step.document,
                step.splice.as_ref(),
                step.suffix,
            )?;
            replica.apply_to(target, &op, fresh)?;
            let after = Selection::from_positions(
                replica,
                MappedDocument::new(&step.document, &preview_ids),
                step.after,
            );
            Ok((after, preview_ids))
        },
    )
}

impl EditStep {
    fn track_suffix(&mut self, start: TextBlockPosition, end: TextBlockPosition) {
        self.suffix = Some(replacement::suffix(&self.document, start, end, self.after.focus()));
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

fn stage_inline(
    document: &Document,
    start: TextBlockPosition,
    end: TextBlockPosition,
    edits: Vec<Edit>,
    cursor: TextBlockPosition,
    affinity: Affinity,
    typing_at: Option<u128>,
) -> Result<EditStep, EditError> {
    let splice = empty_text::splice_text(&edits)
        .and_then(|text| splice_for_single_node(document, start, end, text));
    let mut step = EditStep::stage_transaction(
        document,
        Transaction::new(edits),
        cursor,
        affinity,
        typing_at,
    )?;
    step.splice = splice;
    step.track_suffix(cursor, end);
    Ok(step)
}

fn splice_for_single_node(
    document: &Document,
    start: TextBlockPosition,
    end: TextBlockPosition,
    insert: impl Into<String>,
) -> Option<(crate::NodeId, stratalith_replica::text::TextSplice)> {
    let first = start.to_node_position(document).ok()?;
    let last = end.to_node_position(document).ok()?;
    (first.node() == last.node()).then(|| {
        (
            first.node(),
            stratalith_replica::text::TextSplice {
                range: first.node_offset()..last.node_offset(),
                insert: insert.into(),
            },
        )
    })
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

fn insert_hard_break(
    document: &Document,
    selection: BlockSpan,
) -> Result<Vec<EditStep>, EditError> {
    let [start, end] = selection.ordered_endpoints(document)?;
    if !matches!(document.node(start.block).unwrap().kind(), NodeKind::CodeBlock(_)) {
        return replace_with_break(document, selection, LineBreak::Hard);
    }
    let edits = if start.block == end.block {
        vec![Edit::SplitCodeBlock(selection)]
    } else {
        vec![Edit::Delete(selection), Edit::SplitCodeBlock(BlockSpan::caret(start))]
    };
    let cursor = TextBlockPosition {
        affinity: Affinity::Downstream,
        ..start
    };
    let mut step = EditStep::stage_transaction(
        document,
        Transaction::new(edits),
        cursor,
        Affinity::Downstream,
        None,
    )?;
    step.track_suffix(start, end);
    Ok(vec![step])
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

// An inapplicable conversion falls back to the original keystroke. Running
// out of IDs must abort the command before any of its steps are committed.
fn optional_edit<T>(result: Result<T, EditError>) -> Result<Option<T>, EditError> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(error @ EditError::Document(DocumentError::NodeIdExhausted))
        | Err(error @ EditError::Position(PositionError::NodeIdExhausted)) => Err(error),
        Err(_) => Ok(None),
    }
}

fn replace_text(
    document: &Document,
    target: BlockSpan,
    input: StagedInput,
    now: Option<u128>,
) -> Result<Vec<EditStep>, EditError> {
    let StagedInput { start, end, shortcut, .. } = input;
    if input.link {
        let link = Transaction::new([Edit::Link { target, url: input.text.clone() }]);
        if let Some((document, _)) = optional_edit(link.stage(document))? {
            let after = BlockSpan::caret(TextBlockPosition {
                affinity: Affinity::Downstream,
                ..end
            });
            return Ok(vec![EditStep::standalone(document, after)]);
        }
    }
    let mut steps = match text_step::prepare(document, input, now)? {
        text_step::Prepared::Leaf(steps, _changes) => steps,
        text_step::Prepared::Inline { edits, cursor, affinity, typing_at } => {
            vec![stage_inline(document, start, end, edits, cursor, affinity, typing_at)?]
        }
    };
    if shortcut
        && let Some(step) = steps.first()
        && let Some((doc, caret)) = shortcuts::stage(&step.document, start.offset, step.after.focus())?
    {
        steps.push(EditStep::standalone(doc, BlockSpan::caret(caret)));
    }
    Ok(steps)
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
            && let Some(neighbor) = blocks::adjacent_block(document, at.block, &direction)
            && matches!(document.node(neighbor).unwrap().kind(), NodeKind::ThematicBreak(_) | NodeKind::BlockHtml(_))
        {
            let (document, _) = Transaction::new([Edit::RemoveNode(neighbor)]).stage(document)?;
            return Ok(vec![EditStep::standalone(document, BlockSpan::caret(at))]);
        }
    }
    if collapsed
        && matches!(direction, Direction::Backward)
        && let Some((document, caret)) = blocks::stage_block_exit_on_backspace(document, at)?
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
    let [start, end] = selected_endpoints(document, target)?;
    let edits = replacement::edits(start, end, String::new());
    let step = stage_inline(document, start, end, edits, at, affinity, None)?;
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
    use super::{
        DocumentError, EditError, PositionError, empty_text, optional_edit,
        plain_text_for_paste_splice, replacement,
    };
    use crate::{Affinity, BlockSpan, Edit, HeadingLevel, NodeKind, TextBlockPosition, Transaction, kind};
    use stratalith_document::builder::{block, document, paragraph, strong, text, text_block};

    #[test]
    fn url_staging_skips_link_wrapping_only_for_a_collapsed_target() {
        use super::{Intent, Plan, input, is_web_url, replace_text};

        let doc = document([paragraph([]), paragraph([text("ab")])]).unwrap();
        let at = |i, offset| TextBlockPosition {
            block: doc.blocks()[i], offset, affinity: Affinity::Downstream,
        };
        let url = "https://example.org/猫";
        let staged = |before, target, intent| {
            let plan = input::plan(&doc, before, target, url.into(), is_web_url(url), intent).unwrap();
            let Plan::Stage(input) = plan else { panic!("URL must use the staged path") };
            input
        };
        for (p, expected) in [(at(0, 0), url.to_owned()), (at(1, 1), format!("a{url}b"))] {
            let target = BlockSpan::new(TextBlockPosition { affinity: Affinity::Upstream, ..p }, p);
            let link = Transaction::new([Edit::Link { target, url: url.into() }]);
            assert!(matches!(link.stage(&doc), Err(EditError::IncompatibleBlockContents)));
            let input = staged(target, target, Intent::Insert);
            assert!(!input.link && input.typing);
            let steps = replace_text(&doc, target, input, None).unwrap();
            assert_eq!(steps.len(), 1);
            assert_eq!(steps[0].document.text_content(p.block), Some(expected));
            assert_eq!(steps[0].after.focus().offset, p.offset + url.chars().count());
        }

        let before = BlockSpan::caret(at(0, 0));
        let selected = BlockSpan::new(at(1, 2), at(1, 0));
        let input = staged(before, selected, Intent::Replace);
        assert!(input.link);
        let steps = replace_text(&doc, selected, input, None).unwrap();
        let linked = &steps[0].document;
        let label = linked.node(at(1, 0).block).unwrap().children()[0];
        assert!(matches!(linked.node(label).unwrap().kind(), NodeKind::Link(link) if link.url == url));
        assert_eq!(linked.text_content(label).as_deref(), Some("ab"));
        let across = BlockSpan::new(at(0, 0), at(1, 0));
        assert!(staged(before, across, Intent::Replace).link);
    }

    #[test]
    fn first_text_child_matches_ordinary_insertion_in_a_paragraph_and_nested_heading() {
        use crate::engine::caret;
        use stratalith_document::Change;

        let mut heading = None;
        let doc = document([
            paragraph([]),
            block(kind::BlockQuote, [
                text_block(kind::Heading { level: HeadingLevel::H2 }, []).capture(&mut heading),
                paragraph([text("unchanged")]),
            ]),
        ]).unwrap();
        let nodes = |doc: &crate::Document| doc.walk()
            .map(|n| (n.id(), n.parent(), n.kind().clone(), n.children().to_vec()))
            .collect::<Vec<_>>();
        let before = nodes(&doc);
        let mut ids = doc.unissued_node_ids();
        let fresh = ids.next().unwrap();
        let next = ids.next();
        let body = " \t# **猫** e\u{301} 🧭\n";
        let width = body.chars().count();
        for block in [doc.blocks()[0], heading.unwrap()] {
            for affinity in [Affinity::Upstream, Affinity::Downstream] {
                let at = TextBlockPosition { block, offset: 0, affinity };
                let edits = empty_text::edits(&doc, at, at, body.into());
                assert!(matches!(edits.as_slice(), [Edit::InsertNode { id, .. }] if *id == fresh));
                let (actual, changes) = Transaction::new(edits).stage(&doc).unwrap();
                let (expected, ordinary) = Transaction::new(replacement::edits(at, at, body.into()))
                    .stage(&doc).unwrap();

                assert_eq!(actual.blocks(), expected.blocks());
                assert_eq!(nodes(&actual), nodes(&expected));
                assert_eq!(actual.node(block).unwrap().children(), &[fresh]);
                assert_eq!(actual.node(fresh).unwrap().kind(), &NodeKind::Text(kind::Text(body.into())));
                let (cursor, side) = replacement::cursor(at, true);
                for log in [&changes, &ordinary] {
                    assert!(matches!(log.changes(), [Change::Insert { block: b, offset: 0, len }]
                        if *b == block && *len == width));
                    assert_eq!(caret::from_changes(log, cursor, side).unwrap(), BlockSpan::caret(
                        TextBlockPosition { block, offset: width, affinity: Affinity::Upstream }
                    ));
                }
                assert_eq!(actual.unissued_node_ids().next(), next);
                assert_eq!(expected.unissued_node_ids().next(), next);
                assert_eq!(nodes(&doc), before);
                assert_eq!(doc.unissued_node_ids().next(), Some(fresh));
            }
        }
    }

    #[test]
    fn first_leaf_steps_keep_the_focus_suffix_and_typing_time_inside_a_quote() {
        use super::{Intent, Plan, input, replace_text};
        use std::time::Duration;

        let doc = document([block(kind::BlockQuote, [
            paragraph([strong([text("left")])]),
            text_block(kind::Heading { level: HeadingLevel::H3 }, []),
            paragraph([]),
            paragraph([text("right")]),
        ])]).unwrap();
        let quote = doc.blocks()[0];
        let children = doc.node(quote).unwrap().children();
        let mut ids = doc.unissued_node_ids();
        let fresh = ids.next().unwrap();
        let next = ids.next();
        let body = "猫e\u{301}🌱";
        let now = Some(Duration::new(u64::MAX, 123_456_789).as_nanos());
        let elsewhere = BlockSpan::caret(TextBlockPosition {
            block: children[0], offset: 2, affinity: Affinity::Upstream,
        });
        for &block in &children[1..3] {
            let up = TextBlockPosition { block, offset: 0, affinity: Affinity::Upstream };
            let down = TextBlockPosition { affinity: Affinity::Downstream, ..up };
            let after = TextBlockPosition { offset: 4, ..up };
            for target in [BlockSpan::new(up, down), BlockSpan::new(down, up)] {
                for (before, intent, expected_time) in [
                    (target, Intent::Insert, now),
                    (elsewhere, Intent::Replace, None),
                ] {
                    let plan = input::plan(&doc, before, target, body.into(), false, intent).unwrap();
                    let Plan::Stage(input) = plan else { panic!("first text must be staged") };
                    let steps = replace_text(&doc, target, input, now).unwrap();
                    assert_eq!(steps.len(), 1);
                    let step = &steps[0];
                    assert_eq!(step.after, BlockSpan::caret(after));
                    assert_eq!(step.typing_at, expected_time);
                    assert_eq!(step.suffix, Some((target.focus(), after)));
                    assert!(step.splice.is_none());
                    let tree = &step.document;
                    assert_eq!(tree.node(quote).unwrap().children(), children);
                    assert_eq!(tree.node(block).unwrap().kind(), doc.node(block).unwrap().kind());
                    assert_eq!(tree.node(block).unwrap().children(), &[fresh]);
                    assert_eq!(tree.node(fresh).unwrap().parent(), Some(block));
                    assert_eq!(tree.text_content(block).as_deref(), Some(body));
                    assert_eq!(tree.unissued_node_ids().next(), next);
                    for node in doc.walk().filter(|n| n.id() != block) {
                        let other = tree.node(node.id()).unwrap();
                        assert_eq!(other.parent(), node.parent());
                        assert_eq!(other.kind(), node.kind());
                        assert_eq!(other.children(), node.children());
                    }
                }
            }
            assert!(doc.node(block).unwrap().children().is_empty());
        }
        assert_eq!(doc.unissued_node_ids().next(), Some(fresh));
    }

    #[test]
    fn list_shortcut_allocates_after_the_first_leaf_and_keeps_two_distinct_steps() {
        use super::{Intent, Plan, input, replace_text};

        let doc = document([paragraph([])]).unwrap();
        let mut ids = doc.unissued_node_ids();
        let leaf = ids.next().unwrap();
        let list = ids.next().unwrap();
        let item = ids.next().unwrap();
        let start = TextBlockPosition {
            block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream,
        };
        let target = BlockSpan::caret(start);
        let plan = input::plan(&doc, target, target, "- ".into(), false, Intent::Insert).unwrap();
        let Plan::Stage(input) = plan else { panic!("list marker must be staged") };
        let now = Some(500_000_001);
        let steps = replace_text(&doc, target, input, now).unwrap();
        let [typed, converted] = steps.as_slice() else { panic!("expected typing then conversion") };
        let end = TextBlockPosition { offset: 2, affinity: Affinity::Upstream, ..start };
        assert_eq!(typed.typing_at, now);
        assert_eq!(typed.after, BlockSpan::caret(end));
        assert_eq!(typed.suffix, Some((start, end)));
        assert!(typed.splice.is_none());
        assert_eq!(typed.document.node(start.block).unwrap().children(), &[leaf]);
        assert_eq!(typed.document.text_content(start.block).as_deref(), Some("- "));
        assert_eq!(typed.document.unissued_node_ids().next(), Some(list));

        assert_eq!(converted.typing_at, None);
        assert_eq!(converted.after, target);
        assert!(converted.splice.is_none() && converted.suffix.is_none());
        let tree = &converted.document;
        assert!(tree.node(leaf).is_none());
        assert_eq!(tree.blocks(), &[list]);
        assert_eq!(tree.node(list).unwrap().children(), &[item]);
        assert_eq!(tree.node(item).unwrap().children(), &[start.block]);
        assert!(tree.node(start.block).unwrap().children().is_empty());
        assert_eq!(tree.unissued_node_ids().next(), ids.next());
        assert_eq!(doc.unissued_node_ids().next(), Some(leaf));
    }

    #[test]
    fn first_child_optimization_leaves_other_insertions_to_the_text_handler() {
        let doc = document([
            block(kind::CodeBlock { language: None, code: String::new() }, []),
            paragraph([strong([text("bold")])]),
            paragraph([]),
        ]).unwrap();
        let at = |i, offset| TextBlockPosition {
            block: doc.blocks()[i], offset, affinity: Affinity::Downstream,
        };
        for p in [at(0, 0), at(1, 0), at(1, 2), at(2, 1)] {
            let edits = empty_text::edits(&doc, p, p, "猫".into());
            assert!(matches!(edits.as_slice(), [Edit::InsertText { at, text }] if *at == p && text == "猫"));
            let result = Transaction::new(edits).stage(&doc);
            if p.block == doc.blocks()[2] {
                assert!(matches!(result, Err(EditError::Position(
                    PositionError::OffsetOutOfBounds { offset: 1, len: 0 }
                ))));
            } else {
                result.unwrap();
            }
        }
        let p = at(2, 0);
        assert!(empty_text::edits(&doc, p, p, String::new()).is_empty());
    }

    #[test]
    fn a_failed_list_conversion_rolls_back_the_input_and_preserves_redo() {
        use super::{Command, EditorEngine, replace_text};
        use crate::{Affinity, BlockSpan, EditorError, NodeKind, TextBlockPosition};

        let doc = document([paragraph([])]).unwrap();
        let pos = TextBlockPosition {
            block: doc.blocks()[0],
            offset: 0,
            affinity: Affinity::Downstream,
        };
        let mut editor = EditorEngine::new(doc, BlockSpan::caret(pos)).unwrap();
        for command in [Command::InsertText("枝".into()), Command::Undo] {
            editor.execute(command, editor.selection(), None).unwrap();
        }
        let state = |editor: &EditorEngine| (
            editor.snapshot().unwrap(),
            editor.selection(),
            editor.replica.session,
            editor.replica.operations().to_vec(),
            editor.replica.document_updates.clone(),
            editor.document.unissued_node_ids().next(),
            editor.clock.next_timestamp(),
        );
        let before = state(&editor);
        let span = editor.view().selection_positions();
        let super::Plan::Stage(input) =
            super::input::plan(editor.document(), span, span, "- ".into(), false, super::Intent::Insert).unwrap()
        else {
            panic!("a list shortcut must be staged");
        };
        let steps = replace_text(editor.document(), span, input, None).unwrap();
        assert_eq!(steps.len(), 2);
        // The input fits. The new list and its first item cannot both fit.
        let fresh = editor.document.unissued_node_ids().take(1);
        assert!(matches!(
            editor.commit_steps_with_ids(editor.selection(), steps, fresh),
            Err(EditorError::Edit(EditError::Document(DocumentError::NodeIdExhausted)))
        ));
        assert_eq!(state(&editor), before);
        editor.execute(Command::Redo, editor.selection(), None).unwrap();
        assert_eq!(editor.document.text_content(pos.block).as_deref(), Some("枝"));
        editor.execute(Command::Undo, editor.selection(), None).unwrap();
        let ops = editor.execute(Command::InsertText("- ".into()), editor.selection(), None).unwrap();
        assert_eq!(ops.len(), 2);
        assert!(matches!(editor.document.node(editor.document.blocks()[0]).unwrap().kind(), NodeKind::List(_)));
    }

    #[test]
    fn failed_list_conversion_keeps_typing_open_for_the_trigger_space_on_retry() {
        use super::{Command, Intent, Plan, input, replace_text};
        use crate::{EditorError, engine::tests::empty_editor};
        use std::time::Duration;
        use stratalith_history::HistoryCommand;

        let mut editor = empty_editor();
        let initial = editor.selection();
        let first = Duration::from_nanos(7);
        let next = first + Duration::from_millis(500);
        let marker = editor.execute(Command::InsertText("-".into()), initial, Some(first)).unwrap()[0].id;
        let dispatch = editor.selection();
        let span = editor.view().selection_positions();
        let plan = input::plan(editor.document(), span, span, " ".into(), false, Intent::Insert).unwrap();
        let Plan::Stage(input) = plan else { panic!("a list shortcut must be staged") };
        let steps = replace_text(editor.document(), span, input, Some(next.as_nanos())).unwrap();
        assert_eq!(steps.len(), 2);
        let literal = steps[0].after;
        let before = editor.snapshot().unwrap();
        let next_node = editor.document().unissued_node_ids().next();
        // The space reuses the marker's text node. Only the list conversion needs IDs.
        assert_eq!(steps[0].document.unissued_node_ids().next(), next_node);
        assert!(matches!(
            editor.commit_steps_with_ids(dispatch, steps, std::iter::empty()),
            Err(EditorError::Edit(EditError::Document(DocumentError::NodeIdExhausted)))
        ));
        assert_eq!(editor.snapshot().unwrap(), before);
        assert_eq!(editor.selection(), dispatch);
        assert_eq!(editor.document().unissued_node_ids().next(), next_node);
        assert_eq!(editor.operations().len(), 1);
        assert_eq!(editor.clock.next_timestamp(), Some(marker.sequence + 1));
        let group = editor.history.open_group_mut().unwrap();
        assert_eq!(group.operations, [marker]);
        assert_eq!((group.before, group.after), (initial, dispatch));
        assert_eq!(group.last_typing_at, Some(first.as_nanos()));

        let ops = editor.execute(Command::InsertText(" ".into()), dispatch, Some(next)).unwrap();
        assert_eq!(ops.len(), 2);
        let (space, conversion) = (ops[0].id, ops[1].id);
        assert_eq!(space.sequence, marker.sequence + 1);
        let group = editor.history.target_group(HistoryCommand::Undo).unwrap();
        assert_eq!(group.operations, [conversion]);
        assert_eq!(group.last_typing_at, None);
        editor.execute(Command::Undo, editor.selection(), None).unwrap();
        assert_eq!(editor.view().selection_positions(), literal);
        assert_eq!(editor.document().text_content(span.focus().block).as_deref(), Some("- "));
        let group = editor.history.target_group(HistoryCommand::Undo).unwrap();
        assert_eq!(group.operations, [marker, space]);
        assert_eq!(group.last_typing_at, Some(next.as_nanos()));
        assert_eq!((group.before, group.after), (initial, editor.selection()));
        editor.execute(Command::Undo, editor.selection(), None).unwrap();
        assert_eq!(editor.selection(), initial);
        assert!(editor.document().node(span.focus().block).unwrap().children().is_empty());
    }

    #[test]
    fn shortcuts_fall_back_for_incompatible_content_but_propagate_id_exhaustion() {
        let attempt = |error| optional_edit::<()>(Err(error));
        assert!(matches!(
            attempt(EditError::IncompatibleBlockContents),
            Ok(None)
        ));
        assert!(matches!(
            attempt(EditError::Document(DocumentError::NodeIdExhausted)),
            Err(EditError::Document(DocumentError::NodeIdExhausted))
        ));
        assert!(matches!(
            attempt(EditError::Position(PositionError::NodeIdExhausted)),
            Err(EditError::Position(PositionError::NodeIdExhausted))
        ));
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
