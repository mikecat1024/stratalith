//! Block boundaries are resolved before inline delimiters. Only paragraphs and
//! headings carry inline input. Fenced code stays opaque in both passes.

use super::inlines;
use crate::MarkdownError;
use stratalith_document::kind;
use stratalith_document::{BlockKind, Document, HeadingLevel, InlineKind, ListKind, builder};

#[derive(Clone)]
pub struct LinkTarget {
    pub url: String,
    pub title: Option<String>,
}

/// Document-wide targets collected before the inline pass.
pub type References = std::collections::HashMap<String, LinkTarget>;

pub enum Block {
    Extension(&'static str, String, Vec<Block>),
    Paragraph(String),
    Heading(HeadingLevel, String),
    Code {
        info: Option<String>,
        body: String,
    },
    Quote(Vec<Block>),
    List {
        kind: ListKind,
        tight: bool,
        items: Vec<Vec<Block>>,
    },
    Rule,
    Html(String),
}

pub enum Inline {
    Extension(super::ParsedAtom),
    Text(String),
    Html(String),
    Code(String),
    SoftBreak,
    HardBreak,
    Strong(InlineSequence),
    Emphasis(InlineSequence),
    Link(LinkTarget, InlineSequence),
    Image(LinkTarget, InlineSequence),
}

#[derive(Default)]
pub struct InlineSequence {
    nodes: Vec<Inline>,
    height: usize,
}

/// Adjacent text fragments are combined before conversion to document nodes.
///
/// ```
/// use stratalith_markdown_core::{Inline, InlineSequence};
/// let mut children = InlineSequence::default();
///
/// children.push(Inline::Text("ab".into()));
/// children.push(Inline::Text("c".into()));
/// let nodes = children.into_nodes();
///
/// assert!(matches!(&nodes[..], [Inline::Text(s)] if s == "abc"));
/// ```
impl InlineSequence {
    pub fn push(&mut self, node: Inline) {
        let height = match &node {
            Inline::Link(_, children)
            | Inline::Image(_, children)
            | Inline::Strong(children)
            | Inline::Emphasis(children) => children.height + 1,
            Inline::Extension(_)
            | Inline::Text(_)
            | Inline::Code(_)
            | Inline::Html(_)
            | Inline::SoftBreak
            | Inline::HardBreak => 0,
        };
        self.height = self.height.max(height);
        match (self.nodes.last_mut(), node) {
            (Some(Inline::Text(last)), Inline::Text(text)) => last.push_str(&text),
            (_, node) => self.nodes.push(node),
        }
    }

    pub(super) fn height(&self) -> usize {
        self.height
    }

    pub fn into_nodes(self) -> Vec<Inline> {
        self.nodes
    }
}

impl FromIterator<Inline> for InlineSequence {
    fn from_iter<I: IntoIterator<Item = Inline>>(nodes: I) -> Self {
        let mut sequence = Self::default();
        for node in nodes {
            sequence.push(node);
        }
        sequence
    }
}

pub(super) struct ParsedBlocks {
    pub(super) roots: Vec<Block>,
    pub(super) references: References,
}

impl ParsedBlocks {
    // The complete reference table is needed even for the first paragraph.
    pub(super) fn into_document(
        self,
        codecs: &[crate::builder::RegisteredInline<'_>],
    ) -> Result<Document, MarkdownError> {
        let roots = build_blocks(self.roots, &self.references, 0, false, codecs)?;
        Ok(builder::document(roots)?)
    }
}

fn build_blocks(
    blocks: Vec<Block>,
    refs: &References,
    depth: usize,
    list_item: bool,
    codecs: &[crate::builder::RegisteredInline<'_>],
) -> Result<Vec<builder::NodeBuilder<'static, BlockKind>>, MarkdownError> {
    crate::error::check_depth(depth)?;
    blocks
        .into_iter()
        .enumerate()
        .map(|(index, block)| {
            Ok(match block {
                Block::Paragraph(text) => builder::paragraph(build_inlines(inlines::parse_with(
                    &text,
                    refs,
                    depth,
                    list_item && index == 0,
                    codecs,
                )?)),
                Block::Heading(level, text) => builder::text_block(
                    kind::Heading { level },
                    build_inlines(inlines::parse_with(&text, refs, depth, false, codecs)?),
                ),
                Block::Quote(blocks) => builder::block(
                    kind::BlockQuote,
                    build_blocks(blocks, refs, depth + 1, false, codecs)?,
                ),
                Block::List { kind, tight, items } => {
                    let mut children = Vec::with_capacity(items.len());
                    for item in items {
                        children.push(builder::block(
                            kind::ListItem,
                            build_blocks(item, refs, depth + 1, true, codecs)?,
                        ));
                    }
                    builder::block(kind::List { kind, tight }, children)
                }
                Block::Code { info, body } => builder::block(
                    kind::CodeBlock {
                        language: info,
                        code: body,
                    },
                    [],
                ),
                Block::Html(html) => builder::block(kind::BlockHtml(html), []),
                Block::Rule => builder::block(kind::ThematicBreak, []),
                Block::Extension(id, data, children) => builder::block(
                    kind::ExtensionBlock {
                        id: id.into(),
                        data,
                    },
                    build_blocks(children, refs, depth + 1, false, codecs)?,
                ),
            })
        })
        .collect()
}

fn build_inlines(nodes: Vec<Inline>) -> Vec<builder::NodeBuilder<'static, InlineKind>> {
    nodes
        .into_iter()
        .map(|node| {
            let (kind, children): (InlineKind, _) = match node {
                Inline::Text(s) => (kind::Text(s).into(), vec![]),
                Inline::Extension(atom) => (atom.value.into(), vec![]),
                Inline::Html(s) => (kind::InlineHtml(s).into(), vec![]),
                Inline::Code(s) => (kind::Code(s).into(), vec![]),
                Inline::SoftBreak => (kind::SoftBreak.into(), vec![]),
                Inline::HardBreak => (kind::HardBreak.into(), vec![]),
                Inline::Strong(nodes) => (kind::Strong.into(), nodes.into_nodes()),
                Inline::Emphasis(nodes) => (kind::Emphasis.into(), nodes.into_nodes()),
                Inline::Link(LinkTarget { url, title }, nodes) => {
                    (kind::Link { url, title }.into(), nodes.into_nodes())
                }
                Inline::Image(LinkTarget { url, title }, nodes) => {
                    (kind::Image { url, title }.into(), nodes.into_nodes())
                }
            };
            builder::inline(kind, build_inlines(children))
        })
        .collect()
}
