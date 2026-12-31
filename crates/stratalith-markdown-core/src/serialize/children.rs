//! Markdown has no marker between adjacent editor text nodes. Writing and
//! checking a document must therefore see the same sequence of text runs.

use std::borrow::Cow;
use stratalith_document::kind;
use stratalith_document::{Document, ListKind, Node, NodeId, NodeKind};

pub(super) enum Child<'a> {
    Text(Cow<'a, str>),
    Node(&'a Node),
}

impl Child<'_> {
    pub(super) fn is_break(&self) -> bool {
        matches!(self, Self::Node(node) if matches!(node.kind(),
            NodeKind::HardBreak(_) | NodeKind::SoftBreak(_)))
    }
}

pub(super) fn visible_nodes<'a>(
    doc: &'a Document,
    ids: &'a [NodeId],
) -> impl Iterator<Item = &'a Node> {
    ids.iter()
        .map(|&id| doc.node(id).expect("linked document node"))
        .filter(|node| text(node) != Some(""))
}

fn text(node: &Node) -> Option<&str> {
    match node.kind() {
        NodeKind::Text(kind::Text(text)) => Some(text),
        _ => None,
    }
}

pub(super) fn children<'a>(
    doc: &'a Document,
    ids: &'a [NodeId],
) -> impl Iterator<Item = Child<'a>> {
    let mut nodes = visible_nodes(doc, ids).peekable();
    std::iter::from_fn(move || {
        let first = nodes.next()?;
        let Some(first_text) = text(first) else {
            return Some(Child::Node(first));
        };
        let mut run = Cow::Borrowed(first_text);
        while let Some(next_text) = nodes.peek().and_then(|node| text(node)) {
            run.to_mut().push_str(next_text);
            nodes.next();
        }
        Some(Child::Text(run))
    })
}

fn empty_paragraph(doc: &Document, id: NodeId) -> bool {
    doc.node(id)
        .is_some_and(|node| node.is_kind(kind::Paragraph) && node.children().is_empty())
}

pub(super) fn equivalent(left: &Document, right: &Document) -> bool {
    // The editor keeps an empty caret paragraph after leaving a list or quote.
    // Moving the preceding block can leave any kind of block before the caret.
    // Interior empty paragraphs still count as document boundaries.
    let roots = match left.blocks() {
        [blocks @ .., tail] if empty_paragraph(left, *tail) => blocks,
        roots => roots,
    };
    same_children(left, roots, right, right.blocks())
}

// An item can have an editable, empty label above a sublist. In Markdown
// the sublist itself is the first block of that item.
pub(super) fn item_blocks(doc: &Document, item: NodeId) -> &[NodeId] {
    let children = doc.node(item).expect("linked list item").children();
    match children {
        [label] if empty_paragraph(doc, *label) => &[],
        [label, first, ..]
            if empty_paragraph(doc, *label)
                && doc
                    .node(*first)
                    .is_some_and(|node| matches!(node.kind(), NodeKind::List(_))) =>
        {
            &children[1..]
        }
        _ => children,
    }
}

// Moving items can leave a list with spacing that Markdown cannot encode.
// Derive it from the current blocks so older drafts can be exported as well.
pub(super) fn list_tightness(doc: &Document, items: &[NodeId], tight: bool) -> bool {
    let node = |id| doc.node(id).expect("linked document node");
    if let [item] = items
        && item_blocks(doc, *item).len() <= 1
    {
        return true;
    }
    tight
        && !items.iter().any(|&item| {
            item_blocks(doc, item).windows(2).any(|pair| {
                node(pair[0]).is_kind(kind::Paragraph) && needs_blank_line(doc, node(pair[1]))
            })
        })
}

// A second paragraph, an empty marker or an ordered marker other than 1
// cannot interrupt a paragraph in CommonMark.
fn needs_blank_line(doc: &Document, next: &Node) -> bool {
    match next.kind() {
        NodeKind::Paragraph(_) => true,
        NodeKind::List(list) => {
            matches!(list.kind, ListKind::Ordered { start } if start != 1)
                || next
                    .children()
                    .first()
                    .is_some_and(|&first| item_blocks(doc, first).is_empty())
        }
        _ => false,
    }
}

fn same_kind(doc: &Document, original: &Node, parsed: &Node) -> bool {
    match (original.kind(), parsed.kind()) {
        (NodeKind::List(a), NodeKind::List(b)) => {
            a.kind == b.kind && list_tightness(doc, original.children(), a.tight) == b.tight
        }
        // The closing fence must start on a fresh line even when the last
        // character typed in the editor was not a newline.
        (NodeKind::CodeBlock(a), NodeKind::CodeBlock(b)) => {
            a == b
                || (a.language == b.language
                    && !a.code.is_empty()
                    && !a.code.ends_with('\n')
                    && b.code.strip_suffix('\n') == Some(a.code.as_str()))
        }
        (a, b) => a == b,
    }
}

fn same_children(
    left: &Document,
    left_ids: &[NodeId],
    right: &Document,
    right_ids: &[NodeId],
) -> bool {
    let mut a = children(left, left_ids);
    let mut b = children(right, right_ids);
    loop {
        match (a.next(), b.next()) {
            (None, None) => return true,
            (Some(Child::Text(a)), Some(Child::Text(b))) if a == b => {}
            (Some(Child::Node(a)), Some(Child::Node(b))) if same_kind(left, a, b) => {
                let children = match (a.kind(), a.children()) {
                    (NodeKind::ListItem(_), _) => item_blocks(left, a.id()),
                    (NodeKind::BlockQuote(_), [only]) if empty_paragraph(left, *only) => &[],
                    (_, children) => children,
                };
                if !same_children(left, children, right, b.children()) {
                    return false;
                }
            }
            _ => return false,
        }
    }
}
