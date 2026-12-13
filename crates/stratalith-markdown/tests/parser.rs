#![cfg(feature = "commonmark")]

use stratalith_document::Document;
use stratalith_document::builder::{
    block, document, emphasis, inline, paragraph, strong, text, text_block,
};
use stratalith_document::kind;
use stratalith_document::{HeadingLevel, ListKind, NodeKind};
use stratalith_markdown::*;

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

    let result = serialize(&doc);

    assert!(result.is_ok());
}

#[test]
fn rejects_emphasis_and_images_over_the_shared_nesting_limit() {
    let source = images_inside_emphasis(128);

    let result = parse(&source);

    assert!(matches!(result, Err(MarkdownError::NestingLimit)));
}

fn partly_closed_emphasis(width: usize) -> String {
    // Two of the three asterisks close around 'a'. One remains open.
    format!("***a** {}b", "_".repeat(width))
}

#[test]
fn partly_closed_emphasis_allows_remaining_markers_at_the_nesting_limit() {
    let source = partly_closed_emphasis(127);

    let result = parse(&source);

    assert!(result.is_ok());
}

#[test]
fn partly_closed_emphasis_rejects_remaining_markers_over_the_nesting_limit() {
    let source = partly_closed_emphasis(128);

    let result = parse(&source);

    assert!(matches!(result, Err(MarkdownError::NestingLimit)));
}

#[test]
fn unmatched_opener_leaves_later_matching_widths_available() {
    let source = "``` x `one` and ``two``";
    let expected = document([paragraph([
        text("``` x "),
        inline(kind::Code("one".into()), []),
        text(" and "),
        inline(kind::Code("two".into()), []),
    ])])
    .unwrap();

    let doc = parse(source).unwrap();

    assert_eq!(tree(&doc), tree(&expected));
}

#[test]
fn code_span_in_link_label_keeps_delimiters_literal() {
    let source = "[**a `]*`**](page)";
    let expected = document([paragraph([inline(
        kind::Link {
            url: "page".into(),
            title: None,
        },
        [strong([text("a "), inline(kind::Code("]*".into()), [])])],
    )])])
    .unwrap();

    let doc = parse(source).unwrap();

    assert_eq!(tree(&doc), tree(&expected));
}

#[test]
fn inner_link_closes_before_outer_literal_brackets() {
    let source = "[outer [inner](b)](a)";
    let expected = document([paragraph([
        text("[outer "),
        inline(
            kind::Link {
                url: "b".into(),
                title: None,
            },
            [text("inner")],
        ),
        text("](a)"),
    ])])
    .unwrap();

    let doc = parse(source).unwrap();

    assert_eq!(tree(&doc), tree(&expected));
}

#[test]
fn collects_inline_source_only_in_text_blocks() {
    let source = ["> - **label**", ">   ~~~md", ">   **literal**", ">   ~~~"].join("\n");
    let md = Markdown::from_rules(COMMONMARK_BLOCKS, &[]).unwrap();
    let expected = document([block(
        kind::BlockQuote,
        [block(
            kind::List {
                kind: ListKind::Bullet,
                tight: true,
            },
            [block(
                kind::ListItem,
                [
                    paragraph([text("**label**")]),
                    block(
                        kind::CodeBlock {
                            language: Some("md".into()),
                            code: "**literal**\n".into(),
                        },
                        [],
                    ),
                ],
            )],
        )],
    )])
    .unwrap();

    let doc = md.parse(&source).unwrap();

    assert_eq!(tree(&doc), tree(&expected));
}
