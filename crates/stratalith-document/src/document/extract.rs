use super::{CursorNode, Document, Node};
use crate::kind;
use crate::{BlockSpan, CursorKind, NodeKind, PositionError, TextBlockPosition};
use std::ops::Range;

impl Document {
    /// Build a clipboard fragment from a directional selection. Copying part
    /// of a bold word keeps the bold wrapper around just the selected letters.
    /// Rule and raw HTML blocks are atomic for extraction, with offsets 0 and 1.
    /// Empty headings, code blocks, and containers may likewise be selected as a whole.
    /// The fragment allocates its own node IDs, even if this document has none left.
    ///
    /// # Examples
    ///
    /// Selecting backwards from after O to before 😀 keeps the bold formatting on O.
    ///
    /// ```
    /// use stratalith_document::builder::{document, paragraph, strong, text};
    /// use stratalith_document::{Affinity, TextBlockPosition, Node, BlockSpan};
    ///
    /// let doc = document([paragraph([text("A😀"), strong([text("OK")])])]).unwrap();
    /// let anchor = TextBlockPosition {
    ///     block: doc.blocks()[0], offset: 3, affinity: Affinity::Downstream,
    /// };
    /// let focus = TextBlockPosition { offset: 1, ..anchor };
    ///
    /// let selected = doc.extract(BlockSpan::new(anchor, focus)).unwrap();
    ///
    /// let expected = document([paragraph([text("😀"), strong([text("O")])])]).unwrap();
    /// assert!(selected.walk().map(Node::kind).eq(expected.walk().map(Node::kind)));
    /// ```
    pub fn extract(&self, selection: BlockSpan) -> Result<Document, PositionError> {
        let validate = |position: TextBlockPosition| {
            let node = self
                .node(position.block)
                .ok_or(PositionError::NodeNotFound(position.block))?;
            if atomic_block(node) {
                return (position.offset <= 1).then_some(()).ok_or(
                    PositionError::OffsetOutOfBounds {
                        offset: position.offset,
                        len: 1,
                    },
                );
            }
            position.to_node_position(self).map(|_| ())
        };
        validate(selection.anchor())?;
        validate(selection.focus())?;
        let endpoints = selection.order_valid_endpoints(self);
        let [start, end] = &endpoints;
        let mut result = Document::new();
        if start.block == end.block && start.offset == end.offset {
            return Ok(result);
        }
        let mut append = |parent, kind| {
            result
                .append_copy(parent, kind)
                .map_err(|_| PositionError::NodeIdExhausted)
        };
        let mut phase = Phase::Before;
        let mut range = 0..0;
        let mut offset = 0;
        let mut work: Vec<_> = self
            .blocks()
            .iter()
            .rev()
            .map(|&id| (id, 0, Visit::Block))
            .collect();

        // The copied nodes form a prefix of the current path. Defer unselected
        // wrappers until the first selected descendant needs them.
        let mut path = Vec::new();
        let mut copies = Vec::new();
        while let Some((id, depth, visit)) = work.pop() {
            path.truncate(depth);
            copies.truncate(depth);
            let node = self.live(id);
            let (kind, child_visit) = match visit {
                Visit::Block if matches!(phase, Phase::After) => break,
                Visit::Block if !node.kind.is_text_block() && !atomic_block(node) => {
                    (None, Visit::Block)
                }
                Visit::Block => {
                    let starts_here = id == start.block;
                    let ends_here = id == end.block;
                    if starts_here {
                        phase = Phase::Inside;
                    }
                    if !matches!(phase, Phase::Inside) {
                        continue;
                    }
                    if ends_here {
                        phase = Phase::After;
                    }
                    let from = if starts_here { start.offset } else { 0 };
                    let to = if ends_here { end.offset } else { usize::MAX };
                    range = from..to;
                    offset = 0;
                    if atomic_block(node) {
                        (range.contains(&0).then(|| node.kind.clone()), Visit::Whole)
                    } else if let Some(cursor) = super::cursor::from_node(node) {
                        (excerpt(node, cursor, &range, &mut offset), Visit::Whole)
                    } else {
                        let keep_empty = (!starts_here && !ends_here)
                            || (start.block != end.block && node.is_kind(kind::Paragraph));
                        (keep_empty.then(|| node.kind.clone()), Visit::Inline)
                    }
                }
                Visit::Inline => {
                    if let Some(cursor) = super::cursor::from_node(node) {
                        let Some(kind) = excerpt(node, cursor, &range, &mut offset) else {
                            continue;
                        };
                        // An image consumes one cursor unit. Its entire description
                        // travels with it without advancing the block offset.
                        (Some(kind), Visit::Whole)
                    } else if node.children.is_empty() {
                        (range.contains(&offset).then(|| node.kind.clone()), Visit::Whole)
                    } else {
                        (None, Visit::Inline)
                    }
                }
                Visit::Whole => (Some(node.kind.clone()), Visit::Whole),
            };

            if let Some(kind) = kind {
                for &ancestor in &path[copies.len()..] {
                    let parent = copies.last().copied();
                    copies.push(append(parent, self.live(ancestor).kind.clone())?);
                }
                let parent = copies.last().copied();
                copies.push(append(parent, kind)?);
            }
            path.push(id);
            work.extend(
                node.children
                    .iter()
                    .rev()
                    .map(|&child| (child, depth + 1, child_visit)),
            );
        }
        Ok(result)
    }
}

#[derive(Clone, Copy)]
enum Visit {
    Block,
    Inline,
    Whole,
}

enum Phase {
    Before,
    Inside,
    After,
}

fn excerpt(
    node: &Node,
    cursor: CursorNode<'_>,
    range: &Range<usize>,
    offset: &mut usize,
) -> Option<NodeKind> {
    let start = *offset;
    *offset += usize::from(cursor.cursor_len());
    if *offset <= range.start || start >= range.end {
        return None;
    }
    if range.start <= start && *offset <= range.end {
        return Some(node.kind.clone());
    }
    let from = range.start.saturating_sub(start);
    let to = range.end.min(*offset) - start;
    let slice = |s: &str| -> Option<String> {
        let part: String = s.chars().skip(from).take(to - from).collect();
        (!part.is_empty()).then_some(part)
    };
    Some(match cursor.kind() {
        CursorKind::Text(text) => kind::Text(slice(&text.0)?).into(),
        CursorKind::Code(code) => kind::Code(slice(&code.0)?).into(),
        CursorKind::CodeBlock(block) => kind::CodeBlock {
            language: block.language.clone(),
            code: slice(&block.code)?,
        }
        .into(),
        CursorKind::Image(_)
        | CursorKind::InlineHtml(_)
        | CursorKind::SoftBreak(_)
        | CursorKind::HardBreak(_) => return range.contains(&start).then(|| node.kind.clone()),
    })
}

fn atomic_block(node: &Node) -> bool {
    node.children.is_empty()
        && (matches!(
            node.kind,
            NodeKind::BlockHtml(_)
                | NodeKind::ThematicBreak(_)
                | NodeKind::Heading(_)
                | NodeKind::BlockQuote(_)
                | NodeKind::ListItem(_)
                | NodeKind::List(_)
        ) || matches!(&node.kind, NodeKind::CodeBlock(kind::CodeBlock{ code, .. }) if code.is_empty()))
}

#[cfg(test)]
mod tests {
    use crate::builder::{document, emphasis, inline, paragraph, strong, text};
    use crate::{Affinity, BlockSpan, Document, DocumentError, TextBlockPosition, kind};

    #[test]
    fn extraction_uses_fresh_ids_when_the_source_is_exhausted() {
        let mut doc = document([paragraph([strong([text("猫🌱")])])]).unwrap();
        doc.arena.next_id = u64::MAX;
        let start = TextBlockPosition {
            block: doc.blocks()[0],
            offset: 1,
            affinity: Affinity::Downstream,
        };
        let end = TextBlockPosition { offset: 2, ..start };
        let expected = document([paragraph([strong([text("🌱")])])]).unwrap();

        assert_eq!(doc.extract(BlockSpan::new(start, end)), Ok(expected));
        assert_eq!(doc.unissued_node_ids().next(), None);
    }

    #[test]
    fn backward_selection_keeps_deep_quotes_and_the_trailing_paragraph_break()
    -> Result<(), DocumentError> {
        const DEPTH: usize = 8192;
        let mut doc = Document::new();
        doc.append_copy(None, kind::Paragraph.into())?;
        let mut parent = None;
        for _ in 0..DEPTH {
            parent = Some(doc.append_copy(parent, kind::BlockQuote.into())?);
        }
        let first = doc.append_copy(parent, kind::Paragraph.into())?;
        doc.append_copy(Some(first), kind::Text("a猫".into()).into())?;
        let second = doc.append_copy(parent, kind::Paragraph.into())?;
        doc.append_copy(Some(second), kind::Text("outside".into()).into())?;
        doc.append_copy(None, kind::Paragraph.into())?;
        let start = TextBlockPosition {
            block: first,
            offset: 1,
            affinity: Affinity::Downstream,
        };
        let end = TextBlockPosition {
            block: second,
            offset: 0,
            ..start
        };

        let fragment = doc.extract(BlockSpan::new(end, start)).unwrap();

        assert_eq!(fragment.blocks().len(), 1);
        let mut nodes = fragment.walk();
        for _ in 0..DEPTH {
            assert!(nodes.next().unwrap().is_kind(kind::BlockQuote));
        }
        assert!(nodes.next().unwrap().is_kind(kind::Paragraph));
        assert!(nodes.next().unwrap().is_kind(kind::Text("猫".into())));
        let last = nodes.next().unwrap();
        assert!(last.is_kind(kind::Paragraph) && last.children().is_empty());
        assert!(nodes.next().is_none());
        Ok(())
    }

    #[test]
    fn deep_inline_selection_copies_the_whole_image_and_part_of_the_next_run()
    -> Result<(), DocumentError> {
        const DEPTH: usize = 8192;
        let mut doc = Document::new();
        let block = doc.append_copy(None, kind::Paragraph.into())?;
        let mut outer = block;
        for _ in 0..DEPTH {
            outer = doc.append_copy(Some(outer), kind::Strong.into())?;
        }
        doc.append_copy(Some(outer), kind::Text("skip".into()).into())?;
        let image = kind::Image {
            url: "cat.png".into(),
            title: None,
        };
        let mut inner = doc.append_copy(Some(outer), image.clone().into())?;
        for _ in 0..DEPTH {
            inner = doc.append_copy(Some(inner), kind::Emphasis.into())?;
        }
        doc.append_copy(Some(inner), kind::Text("cat".into()).into())?;
        doc.append_copy(Some(outer), kind::Text("😀z".into()).into())?;
        let start = TextBlockPosition {
            block,
            offset: 4,
            affinity: Affinity::Downstream,
        };
        let end = TextBlockPosition { offset: 6, ..start };

        let fragment = doc.extract(BlockSpan::new(start, end)).unwrap();

        let mut nodes = fragment.walk();
        assert!(nodes.next().unwrap().is_kind(kind::Paragraph));
        for _ in 0..DEPTH {
            assert!(nodes.next().unwrap().is_kind(kind::Strong));
        }
        let copied = nodes.next().unwrap();
        assert!(copied.is_kind(image));
        for _ in 0..DEPTH {
            assert!(nodes.next().unwrap().is_kind(kind::Emphasis));
        }
        assert!(nodes.next().unwrap().is_kind(kind::Text("cat".into())));
        let tail = nodes.next().unwrap();
        assert!(tail.is_kind(kind::Text("😀".into())));
        assert_eq!(tail.parent(), copied.parent());
        assert!(nodes.next().is_none());
        Ok(())
    }

    #[test]
    fn extracting_across_formatted_runs_keeps_the_image_description() {
        let image = || {
            inline(
                kind::Image {
                    url: "cat.png".into(),
                    title: None,
                },
                [text("cat")],
            )
        };
        let doc = document([paragraph([
            strong([text("a猫")]),
            image(),
            emphasis([text("😀z")]),
        ])])
        .unwrap();
        let start = TextBlockPosition {
            block: doc.blocks()[0],
            offset: 1,
            affinity: Affinity::Downstream,
        };
        let end = TextBlockPosition { offset: 4, ..start };
        let expected = document([paragraph([
            strong([text("猫")]),
            image(),
            emphasis([text("😀")]),
        ])])
        .unwrap();

        let fragment = doc.extract(BlockSpan::new(start, end)).unwrap();

        assert_eq!(fragment, expected);
    }

    #[test]
    fn extracting_through_the_next_paragraph_start_keeps_the_selected_break() {
        let doc = document([paragraph([text("left")]), paragraph([text("right")])]).unwrap();
        let selection = BlockSpan::new(
            TextBlockPosition {
                block: doc.blocks()[0],
                offset: 2,
                affinity: Affinity::Downstream,
            },
            TextBlockPosition {
                block: doc.blocks()[1],
                offset: 0,
                affinity: Affinity::Downstream,
            },
        );
        let expected = document([paragraph([text("ft")]), paragraph([])]).unwrap();

        let fragment = doc.extract(selection).unwrap();

        assert_eq!(fragment, expected);
    }
}
