mod children;
mod inlines;

use crate::{Markdown, MarkdownError, error::check_depth, heading::LEVELS};
use children::equivalent;
use std::fmt::Write;
use stratalith_document::kind;
use stratalith_document::{BlockSpan, Document, ListKind, Node, NodeId, NodeKind};

/// Emits canonical Markdown using LF line endings. Returns an error for Core
/// states whose content or structure cannot be preserved by the rendering,
/// such as empty code spans. Adjacent text nodes are one run of literal text.
pub fn serialize(doc: &Document) -> Result<String, MarkdownError> {
    Markdown::COMMONMARK.serialize(doc)
}

pub(crate) fn serialize_with(
    doc: &Document,
    markdown: &Markdown<'_>,
) -> Result<String, MarkdownError> {
    let mut output = markdown.serialize_fragment(doc)?;
    if output.is_empty()
        && let [root] = doc.blocks()
        && doc.node(*root).is_some_and(|node| {
            matches!(node.kind(), NodeKind::Paragraph(_)) && node.children().is_empty()
        })
    {
        return Ok(output);
    }
    if !output.is_empty() {
        output.push('\n');
    }
    // Editor-created trees can contain boundaries Markdown cannot express
    // (e.g. an empty paragraph between two paragraphs). Check before saving.
    let parsed = markdown.parse(&output)?;
    if !equivalent(doc, &parsed) {
        return Err(MarkdownError::Unrepresentable(
            "Markdown cannot preserve this document's content or node boundaries",
        ));
    }
    Ok(output)
}

/// Formats selected content without appending a document terminator or requiring
/// a standalone parse to reconstruct every clipped node boundary.
///
/// ```
/// use stratalith_markdown::{parse, serialize_fragment};
///
/// let fragment = parse("😀**O**").unwrap();
///
/// let markdown = serialize_fragment(&fragment).unwrap();
///
/// assert_eq!(markdown, "😀**O**");
/// ```
pub fn serialize_fragment(doc: &Document) -> Result<String, MarkdownError> {
    Markdown::COMMONMARK.serialize_fragment(doc)
}

pub(crate) fn serialize_fragment_with(
    doc: &Document,
    markdown: &Markdown<'_>,
) -> Result<String, MarkdownError> {
    Renderer(doc, markdown, false).blocks(doc.blocks(), "\n\n", 0)
}

/// Formats a selection for the clipboard. A selection inside one code block
/// copies its literal text so it can be pasted back into code without fences.
pub fn serialize_selection(doc: &Document, selection: BlockSpan) -> Result<String, MarkdownError> {
    Markdown::COMMONMARK.serialize_selection(doc, selection)
}

pub(crate) fn serialize_selection_with(
    doc: &Document,
    selection: BlockSpan,
    markdown: &Markdown<'_>,
) -> Result<String, MarkdownError> {
    let fragment = doc.extract(selection).map_err(MarkdownError::Position)?;
    let mut current = doc.node(selection.anchor().block);
    while let Some(node) = current {
        if let NodeKind::ExtensionBlock(value) = node.kind()
            && doc
                .find_ancestor_or_self(selection.focus().block, |other| other.id() == node.id())
                .is_ok()
            && let Some(codec) = markdown.extensions().find(|codec| codec.id() == value.id)
            && let Some(result) = codec.copy(doc, selection)
        {
            return result;
        }
        current = node.parent().and_then(|id| doc.node(id));
    }
    if selection.anchor().block == selection.focus().block {
        if let Some(code) = fragment.walk().find_map(|node| match node.kind() {
            NodeKind::CodeBlock(kind::CodeBlock { code, .. }) => Some(code),
            _ => None,
        }) {
            return Ok(code.clone());
        }
        if fragment
            .walk()
            .any(|node| matches!(node.kind(), NodeKind::ExtensionBlock(_)))
            && let Some(paragraph) = fragment
                .walk()
                .find(|node| matches!(node.kind(), NodeKind::Paragraph(_)))
        {
            let mut output = String::new();
            Renderer(&fragment, markdown, true).write_inlines(
                &mut output,
                paragraph.children(),
                None,
                0,
            )?;
            return Ok(output);
        }
    }
    Renderer(&fragment, markdown, true).blocks(fragment.blocks(), "\n\n", 0)
}

struct Renderer<'a, 'rules>(&'a Document, &'a Markdown<'rules>, bool);

fn escaped(s: &str, punctuation: &str) -> String {
    let mut out = String::new();
    for (offset, c) in s.char_indices() {
        let at_edge = offset == 0 || offset + c.len_utf8() == s.len();
        if c.is_ascii_control() || (at_edge && c.is_whitespace()) {
            write!(out, "&#{};", u32::from(c)).unwrap();
            continue;
        }
        if punctuation.contains(c) {
            out.push('\\');
        }
        out.push(c);
    }
    out
}

fn fence_width(s: &str, marker: char, minimum: usize) -> usize {
    let longest = s.split(|c| c != marker).map(str::len).max().unwrap_or(0);
    minimum.max(longest + 1)
}

impl Renderer<'_, '_> {
    fn node(&self, id: NodeId) -> &Node {
        self.0.node(id).expect("linked document node")
    }

    fn protect_paragraph(&self, output: &mut String, start: usize) {
        if self.1.extensions().next().is_none() {
            return;
        }
        let mut previous = None;
        let mut offset = start;
        let mut escapes = Vec::new();
        for line in output[start..].split('\n') {
            if self
                .1
                .extensions()
                .any(|codec| codec.start(previous, line).is_some())
                && let Some(marker) = line.find(|ch: char| ch.is_ascii_punctuation())
            {
                escapes.push(offset + marker);
            }
            offset += line.len() + 1;
            previous = Some(line);
        }
        for offset in escapes.into_iter().rev() {
            output.insert(offset, '\\');
        }
    }

    fn blocks(
        &self,
        ids: &[NodeId],
        separator: &str,
        depth: usize,
    ) -> Result<String, MarkdownError> {
        check_depth(depth)?;
        let mut output = String::new();
        let mut alternate = false;
        for (index, &id) in ids.iter().enumerate() {
            if index != 0 {
                output.push_str(separator);
            }
            let node = self.node(id);
            let children = node.children();
            let kind = node.kind();
            match kind {
                NodeKind::Paragraph(_) => {
                    let start = output.len();
                    self.write_inlines(&mut output, children, None, depth)?;
                    self.protect_paragraph(&mut output, start);
                }
                NodeKind::Heading(kind::Heading { level }) => {
                    let n = LEVELS.iter().position(|v| v == level).unwrap() + 1;
                    let mut text = String::new();
                    self.write_inlines(&mut text, children, None, depth)?;
                    let marker = self
                        .1
                        .extensions()
                        .find_map(|codec| codec.heading_marker(*level));
                    if n <= 2
                        && (text.contains('\n') || marker.is_none())
                        && self
                            .1
                            .blocks
                            .iter()
                            .any(|rule| matches!(rule, crate::BlockRule::SetextHeading))
                    {
                        output.push_str(&text);
                        output.push_str(if n == 1 { "\n===" } else { "\n---" });
                    } else {
                        output.push_str(&marker.ok_or(MarkdownError::Unrepresentable(
                            "No rule can write this heading",
                        ))?);
                        output.push(' ');
                        output.push_str(&text);
                    }
                }
                NodeKind::ThematicBreak(_) => output.push_str(
                    self.1
                        .extensions()
                        .find_map(|codec| codec.thematic_break())
                        .ok_or(MarkdownError::Unrepresentable(
                            "No rule can write a thematic break",
                        ))?,
                ),
                NodeKind::CodeBlock(kind::CodeBlock { language, code }) => {
                    let info = language.as_deref().unwrap_or_default();
                    let mark = if info.contains('`') { '~' } else { '`' };
                    let fence = mark.to_string().repeat(fence_width(code, mark, 3));
                    let newline = if code.is_empty() || code.ends_with('\n') {
                        ""
                    } else {
                        "\n"
                    };
                    let info = escaped(info, "&\\");
                    let space = if info.starts_with(mark) { " " } else { "" };
                    write!(output, "{fence}{space}{info}\n{code}{newline}{fence}").unwrap();
                }
                NodeKind::BlockQuote(_) => {
                    let body = self.blocks(children, "\n\n", depth + 1)?;
                    output.push_str("> ");
                    for (index, line) in body.split('\n').enumerate() {
                        if index > 0 {
                            output.push_str("\n> ");
                        }
                        output.push_str(line);
                    }
                }
                NodeKind::List(kind::List { kind, tight }) => {
                    self.write_list(&mut output, children, *kind, *tight, alternate, depth + 1)?
                }
                NodeKind::BlockHtml(kind::BlockHtml(html)) => {
                    output.push_str(html.strip_suffix('\n').unwrap_or(html))
                }
                NodeKind::ExtensionBlock(kind::ExtensionBlock { id, .. }) => {
                    let codec = self
                        .1
                        .extensions()
                        .find(|codec| codec.id() == id)
                        .ok_or_else(|| MarkdownError::MissingExtension(id.clone()))?;
                    let rendered = codec.write(
                        self.0,
                        node,
                        &crate::BlockWriter {
                            clipboard: self.2,
                            blocks: &|children| self.blocks(children, "\n\n", depth + 1),
                            inlines: &|children| {
                                let mut inline = String::new();
                                self.write_inlines(&mut inline, children, None, depth + 1)?;
                                Ok(inline)
                            },
                        },
                    )?;
                    output.push_str(&rendered);
                }
                NodeKind::ListItem(_) => unreachable!("list renders its items"),
                NodeKind::Text(_)
                | NodeKind::Code(_)
                | NodeKind::SoftBreak(_)
                | NodeKind::HardBreak(_)
                | NodeKind::ExtensionInline(_)
                | NodeKind::InlineHtml(_)
                | NodeKind::Strong(_)
                | NodeKind::Emphasis(_)
                | NodeKind::Link(_)
                | NodeKind::Image(_) => unreachable!("expected a block"),
            };
            alternate = matches!(kind, NodeKind::List(_)) && !alternate;
        }
        Ok(output)
    }

    fn write_list(
        &self,
        out: &mut String,
        items: &[NodeId],
        kind: ListKind,
        tight: bool,
        alternate: bool,
        depth: usize,
    ) -> Result<(), MarkdownError> {
        let separator = if tight { "\n" } else { "\n\n" };
        for (index, &item) in items.iter().enumerate() {
            if index > 0 {
                out.push_str(separator);
            }
            let marker = match kind {
                ListKind::Bullet => if alternate { "+" } else { "-" }.to_owned(),
                ListKind::Ordered { start } => {
                    let number = u64::from(start).saturating_add(index as u64);
                    // CommonMark accepts at most nine digits. Only the first marker sets the start.
                    let number = if index > 0 && number > 999_999_999 {
                        1
                    } else {
                        number
                    };
                    format!("{number}{}", if alternate { ')' } else { '.' })
                }
            };
            let indent = " ".repeat(marker.len() + 1);
            out.push_str(&marker);
            out.push(' ');
            let body = self.blocks(self.node(item).children(), separator, depth)?;
            let mut lines = body.split('\n');
            out.push_str(lines.next().unwrap());
            for line in lines {
                out.push('\n');
                if !line.is_empty() {
                    out.push_str(&indent);
                    out.push_str(line);
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use stratalith_document::HeadingLevel;
    use stratalith_document::builder::{block, document, paragraph, text, text_block};
    use stratalith_document::kind;

    #[test]
    fn numbers_ordered_list_items_and_aligns_their_continuation_lines() {
        let markdown = "9. first\n10. second\n    - nested\n11. third";
        let doc = crate::parse(markdown).unwrap();

        assert_eq!(serialize_fragment(&doc).unwrap(), markdown);
        assert_eq!(serialize(&doc).unwrap(), format!("{markdown}\n"));
    }

    #[test]
    fn keeps_ordered_list_markers_within_commonmark_digit_limit() {
        let markdown = "999999998. first\n999999999. second\n1. third";
        let doc = crate::parse(markdown).unwrap();

        assert_eq!(serialize(&doc).unwrap(), format!("{markdown}\n"));
    }

    #[test]
    fn serializes_editor_created_nodes_with_literal_markup() {
        let doc = document([text_block(
            kind::Heading {
                level: HeadingLevel::H4,
            },
            [text("a * b")],
        )])
        .unwrap();

        let markdown = serialize(&doc).unwrap();

        assert_eq!(markdown, "#### a \\* b\n");
    }

    #[test]
    fn serializes_editor_created_html_verbatim() {
        let html = "<section>\n";
        let doc = document([block(kind::BlockHtml(html.into()), [])]).unwrap();

        let markdown = serialize(&doc).unwrap();

        assert_eq!(markdown, html);
    }

    #[test]
    fn refuses_to_drop_an_empty_paragraph_between_blocks() {
        let doc = document([
            text_block(kind::Paragraph, [text("first")]),
            block(kind::Paragraph, []),
            text_block(kind::Paragraph, [text("last")]),
        ])
        .unwrap();

        let result = serialize(&doc);

        assert!(matches!(result, Err(MarkdownError::Unrepresentable(_))));
    }

    #[stratalith_macros::stratest]
    #[case::ordered_list_marker_and_cjk("1. \u{4e00}\u{4e8c}")]
    #[case::leading_spaces("  leading")]
    #[case::trailing_spaces("trailing  ")]
    #[case::emphasis_markers_and_cjk("*\u{4e00}\u{4e8c}*")]
    #[case::emoji_and_backslash("😀\\x")]
    fn splitting_editor_text_nodes_does_not_change_markdown(#[case] value: &str) {
        let whole = document([paragraph([text(value)])]).unwrap();
        let unsplit_markdown = serialize(&whole).unwrap();
        let splits: Vec<_> = value
            .char_indices()
            .map(|(offset, _)| offset)
            .chain(std::iter::once(value.len()))
            .map(|offset| {
                let split = document([paragraph([
                    text(""),
                    text(&value[..offset]),
                    text(""),
                    text(&value[offset..]),
                    text(""),
                ])])
                .unwrap();
                (offset, split)
            })
            .collect();
        let expected: Vec<_> = splits
            .iter()
            .map(|(offset, _)| (*offset, unsplit_markdown.clone()))
            .collect();

        let actual: Vec<_> = splits
            .into_iter()
            .map(|(offset, split)| {
                let markdown = serialize(&split)
                    .unwrap_or_else(|error| panic!("{value:?} split at {offset}: {error}"));
                (offset, markdown)
            })
            .collect();

        assert_eq!(actual, expected, "{value:?} at each character boundary");
    }
}
