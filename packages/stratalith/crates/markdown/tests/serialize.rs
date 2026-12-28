#![cfg(feature = "commonmark")]

use stratalith_document::HeadingLevel;
use stratalith_document::builder::{block, document, paragraph, text, text_block};
use stratalith_document::kind;
use stratalith_markdown::*;

#[test]
fn numbers_ordered_list_items_and_aligns_their_continuation_lines() {
    let markdown = "9. first\n10. second\n    - nested\n11. third";
    let doc = parse(markdown).unwrap();

    let fragment = serialize_fragment(&doc).unwrap();
    let output = serialize(&doc).unwrap();

    assert_eq!(fragment, markdown);
    assert_eq!(output, format!("{markdown}\n"));
}

#[test]
fn keeps_ordered_list_markers_within_commonmark_digit_limit() {
    let markdown = "999999998. first\n999999999. second\n1. third";
    let doc = parse(markdown).unwrap();

    let output = serialize(&doc).unwrap();

    assert_eq!(output, format!("{markdown}\n"));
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
