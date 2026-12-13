mod blocks;
mod inlines;
mod syntax;

pub use blocks::{BlockParser, BlockState, Context as BlockContext, Line, Step};
pub use inlines::{Delimiter, InlineInput, ResolvedSpan, Span};
pub use syntax::{Block, Inline, InlineSequence, LinkTarget, References};

use crate::{Markdown, MarkdownError};
use stratalith_document::Document;

/// Allocates fresh document-local node IDs. Deeply nested input returns
/// [`MarkdownError::NestingLimit`] to bound parser stack usage.
pub fn parse(markdown: &str) -> Result<Document, MarkdownError> {
    Markdown::COMMONMARK.parse(markdown)
}

pub(crate) fn parse_with(
    markdown: &str,
    options: &Markdown<'_>,
) -> Result<Document, MarkdownError> {
    let source = normalize_line_endings_and_nul(markdown);
    blocks::parse(&source, &options.blocks)?.into_document(&options.inlines)
}

#[cfg_attr(test, derive(Debug, PartialEq))]
pub struct ParsedAtom {
    pub value: stratalith_document::kind::ExtensionInline,
    pub start: usize,
}

pub(crate) fn parse_inline_shortcut(
    source: &str,
    rules: &[crate::InlineRule<'_>],
) -> Result<Option<ParsedAtom>, MarkdownError> {
    Ok(
        match inlines::parse_with(source, &References::default(), 0, rules)?.pop() {
            Some(syntax::Inline::Extension(value)) => Some(value),
            _ => None,
        },
    )
}

fn normalize_line_endings_and_nul(source: &str) -> std::borrow::Cow<'_, str> {
    if source.contains(['\r', '\0']) {
        source
            .replace("\r\n", "\n")
            .replace('\r', "\n")
            .replace('\0', "�")
            .into()
    } else {
        source.into()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use stratalith_document::builder::{
        block, document, emphasis, inline, paragraph, strong, text, text_block,
    };
    use stratalith_document::kind;
    use stratalith_document::{HeadingLevel, ListKind, NodeKind};

    fn tree(doc: &Document) -> Vec<(&NodeKind, usize)> {
        doc.walk().map(|n| (n.kind(), n.children().len())).collect()
    }

    #[test]
    fn parses_nested_block_and_inline_kinds() {
        let source = "## Heading\n\n3. [**red *blue***](book \"Book\")\n   - `white`\n4. next";
        let link = inline(
            kind::Link {
                url: "book".into(),
                title: Some("Book".into()),
            },
            [strong([text("red "), emphasis([text("blue")])])],
        );
        let nested_list = block(
            kind::List {
                kind: ListKind::Bullet,
                tight: true,
            },
            [block(
                kind::ListItem,
                [paragraph([inline(kind::Code("white".into()), [])])],
            )],
        );
        let expected_doc = document([
            text_block(
                kind::Heading {
                    level: HeadingLevel::H2,
                },
                [text("Heading")],
            ),
            block(
                kind::List {
                    kind: ListKind::Ordered { start: 3 },
                    tight: true,
                },
                [
                    block(kind::ListItem, [paragraph([link]), nested_list]),
                    block(kind::ListItem, [paragraph([text("next")])]),
                ],
            ),
        ])
        .unwrap();
        let expected = tree(&expected_doc);

        let parsed = parse(source).unwrap();

        assert_eq!(tree(&parsed), expected);
    }

    #[test]
    fn blank_line_in_fenced_code_keeps_its_list_tight() {
        let source = "- ~~~\n  a\n\n  b\n  ~~~";
        let expected = NodeKind::from(kind::List {
            kind: ListKind::Bullet,
            tight: true,
        });

        let doc = parse(source).unwrap();

        assert_eq!(doc.node(doc.blocks()[0]).unwrap().kind(), &expected);
    }

    #[test]
    fn deeply_nested_quotes_return_a_parse_error() {
        let source = format!("{}word", "> ".repeat(129));

        let result = parse(&source);

        assert!(matches!(result, Err(MarkdownError::NestingLimit)));
    }

    fn images_inside_emphasis(count: usize) -> String {
        format!("*{}x{}*", "![".repeat(count), "](p)".repeat(count))
    }

    #[test]
    fn serializes_emphasis_and_images_at_the_shared_nesting_limit() {
        let source = images_inside_emphasis(127);
        let doc = parse(&source).unwrap();

        let result = crate::serialize(&doc);

        assert!(result.is_ok());
    }

    #[test]
    fn rejects_emphasis_and_images_over_the_shared_nesting_limit() {
        let source = images_inside_emphasis(128);

        let result = parse(&source);

        assert!(matches!(result, Err(MarkdownError::NestingLimit)));
    }
}
