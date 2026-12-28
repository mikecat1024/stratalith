use super::{CursorNode, Document, Node, NodeId};
use crate::kind;
use crate::{BlockSpan, CursorKind, NodeKind, PositionError, TextBlockPosition};
use std::ops::Range;

impl Document {
    /// Copy the selected top-level subtrees in document order, including empty blocks.
    ///
    /// ```
    /// use stratalith_document::builder::*;
    /// let doc = document([paragraph([]),paragraph([])])?;
    ///
    /// let fragment = doc.extract_blocks(doc.blocks()[1],doc.blocks()[0])?;
    ///
    /// assert_eq!(fragment.blocks().len(),2);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn extract_blocks(&self, anchor: NodeId, focus: NodeId) -> Result<Document, PositionError> {
        let index = |id| {
            self.blocks()
                .iter()
                .position(|&root| root == id)
                .ok_or(PositionError::InvalidBlockSelection)
        };
        let (a, b) = (index(anchor)?, index(focus)?);
        let mut result = Document::new();
        for &id in &self.blocks()[a.min(b)..=a.max(b)] {
            Fragment::Whole(id).append(self, &mut result, None);
        }
        Ok(result)
    }

    /// Build a clipboard fragment from a directional selection. Copying part
    /// of a bold word keeps the bold wrapper around just the selected letters.
    /// Rule and raw HTML blocks are atomic for extraction, with offsets 0 and 1.
    /// Empty headings, code blocks, and containers may likewise be selected as a whole.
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
        let mut phase = Phase::Before;
        for &id in self.blocks() {
            if let Some(fragment) = extract_block(self, self.live(id), &endpoints, &mut phase) {
                fragment.append(self, &mut result, None);
            }
            if matches!(phase, Phase::After) {
                break;
            }
        }
        Ok(result)
    }
}

enum Fragment {
    Whole(NodeId),
    Node(NodeKind, Vec<Fragment>),
}

impl Fragment {
    fn append(self, source: &Document, result: &mut Document, parent: Option<NodeId>) {
        match self {
            Self::Whole(id) => {
                let node = source.live(id);
                let copy = result
                    .append_copy(parent, node.kind.clone())
                    .expect("a fresh fragment contains at most the source nodes");
                for &child in &node.children {
                    Self::Whole(child).append(source, result, Some(copy));
                }
            }
            Self::Node(kind, children) => {
                let copy = result
                    .append_copy(parent, kind)
                    .expect("a fresh fragment contains at most the source nodes");
                for child in children {
                    child.append(source, result, Some(copy));
                }
            }
        }
    }
}

enum Phase {
    Before,
    Inside,
    After,
}

fn extract_block(
    doc: &Document,
    node: &Node,
    endpoints: &[TextBlockPosition; 2],
    phase: &mut Phase,
) -> Option<Fragment> {
    if !node.kind.is_text_block() && !atomic_block(node) {
        let mut children = Vec::new();
        for &child in &node.children {
            if let Some(fragment) = extract_block(doc, doc.live(child), endpoints, phase) {
                children.push(fragment);
            }
            if matches!(phase, Phase::After) {
                break;
            }
        }
        return (!children.is_empty()).then(|| Fragment::Node(node.kind.clone(), children));
    }

    let [start, end] = endpoints;
    let starts_here = node.id == start.block;
    let ends_here = node.id == end.block;
    if starts_here {
        *phase = Phase::Inside;
    }
    if !matches!(phase, Phase::Inside) {
        return None;
    }
    if ends_here {
        *phase = Phase::After;
    }

    let from = if starts_here { start.offset } else { 0 };
    let to = if ends_here { end.offset } else { usize::MAX };
    if atomic_block(node) {
        return (from == 0 && to > 0).then_some(Fragment::Whole(node.id));
    }

    let range = from..to;
    let mut offset = 0;
    if let Some(cursor) = CursorNode::from_node(node) {
        return cursor.extract_in(&range, &mut offset);
    }
    let children = extract_children(doc, node, &range, &mut offset);
    let keep_empty =
        (!starts_here && !ends_here) || (start.block != end.block && node.is_kind(kind::Paragraph));
    (keep_empty || !children.is_empty()).then(|| Fragment::Node(node.kind.clone(), children))
}

fn extract_children(
    doc: &Document,
    parent: &Node,
    range: &Range<usize>,
    offset: &mut usize,
) -> Vec<Fragment> {
    parent
        .children
        .iter()
        .filter_map(|&id| {
            let node = doc.live(id);
            if let Some(cursor) = CursorNode::from_node(node) {
                return cursor.extract_in(range, offset);
            }
            if node.children.is_empty() {
                return range.contains(offset).then_some(Fragment::Whole(id));
            }
            let children = extract_children(doc, node, range, offset);
            (!children.is_empty()).then(|| Fragment::Node(node.kind.clone(), children))
        })
        .collect()
}

enum CursorSlice {
    Whole,
    Before(usize),
    After(usize),
    Between(Range<usize>),
}

impl CursorNode<'_> {
    fn extract_in(&self, range: &Range<usize>, offset: &mut usize) -> Option<Fragment> {
        let start = *offset;
        let len = usize::from(self.cursor_len());
        *offset += len;
        if *offset <= range.start || start >= range.end {
            return None;
        }
        let slice = match (start < range.start, range.end < *offset) {
            (false, false) => CursorSlice::Whole,
            (true, false) => CursorSlice::After(range.start - start),
            (false, true) => CursorSlice::Before(range.end - start),
            (true, true) => CursorSlice::Between(range.start - start..range.end - start),
        };
        self.extract_slice(slice)
    }

    fn extract_slice(&self, selection: CursorSlice) -> Option<Fragment> {
        let range = match selection {
            CursorSlice::Whole => return Some(Fragment::Whole(self.id())),
            CursorSlice::Before(end) => 0..end,
            CursorSlice::After(start) => start..usize::MAX,
            CursorSlice::Between(range) => range,
        };
        let slice = |s: &str| -> Option<String> {
            let part: String = s.chars().skip(range.start).take(range.len()).collect();
            (!part.is_empty()).then_some(part)
        };
        let kind = match self.kind() {
            CursorKind::Text(text) => kind::Text(slice(&text.0)?).into(),
            CursorKind::Code(code) => kind::Code(slice(&code.0)?).into(),
            CursorKind::CodeBlock(block) => kind::CodeBlock {
                language: block.language.clone(),
                code: slice(&block.code)?,
            }
            .into(),
            CursorKind::Image(_)
            | CursorKind::InlineHtml(_)
            | CursorKind::ExtensionInline(_)
            | CursorKind::SoftBreak(_)
            | CursorKind::HardBreak(_) => {
                return range.contains(&0).then_some(Fragment::Whole(self.id()));
            }
        };
        Some(Fragment::Node(kind, Vec::new()))
    }
}

fn atomic_block(node: &Node) -> bool {
    node.children.is_empty()
        && (matches!(
            node.kind,
            NodeKind::BlockHtml(_)
                | NodeKind::ExtensionBlock(_)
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
    use crate::{Affinity, BlockSpan, TextBlockPosition, kind};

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
