#![cfg(feature = "commonmark")]

use stratalith_document::builder::{block, document, paragraph, text, text_block};
use stratalith_document::kind;
use stratalith_document::{HeadingLevel, ListKind};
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
fn writes_a_single_item_left_in_a_loose_list() {
    let list = kind::List {
        kind: ListKind::Ordered { start: 7 },
        tight: false,
    };
    let item = block(kind::ListItem, [paragraph([text("remaining")])]);
    let doc = document([block(list, [item])]).unwrap();

    let output = serialize(&doc).unwrap();

    assert_eq!(output, "7. remaining\n");
}

#[test]
fn separates_paragraphs_of_an_item_previously_moved_into_a_tight_list() {
    let list = kind::List {
        kind: ListKind::Bullet,
        tight: true,
    };
    let moved = block(
        kind::ListItem,
        [paragraph([text("first")]), paragraph([text("more")])],
    );
    let other = block(kind::ListItem, [paragraph([text("second")])]);
    let doc = document([block(list, [moved, other])]).unwrap();

    let output = serialize(&doc).unwrap();

    assert_eq!(output, "- first\n\n  more\n\n- second\n");
}

#[test]
fn separates_an_empty_nested_marker_from_its_parent_label() {
    let bullets = kind::List {
        kind: ListKind::Bullet,
        tight: true,
    };
    let empty = block(kind::ListItem, [paragraph([])]);
    let nested = block(bullets.clone(), [empty]);
    let parent = block(kind::ListItem, [paragraph([text("parent")]), nested]);
    let doc = document([block(bullets, [parent])]).unwrap();

    let output = serialize(&doc).unwrap();

    assert_eq!(output, "- parent\n\n  - \n");
}

#[test]
fn preserves_the_sublist_when_its_parent_has_an_empty_editable_label() {
    let bullets = kind::List {
        kind: ListKind::Bullet,
        tight: true,
    };
    let item = block(kind::ListItem, [paragraph([text("child")])]);
    let nested = block(bullets.clone(), [item]);
    let parent = block(kind::ListItem, [paragraph([]), nested]);
    let doc = document([block(bullets, [parent])]).unwrap();

    let output = serialize(&doc).unwrap();

    assert_eq!(output, "- - child\n");
}

#[test]
fn ordered_sublist_starting_at_seven_cannot_interrupt_a_paragraph() {
    let bullets = kind::List {
        kind: ListKind::Bullet,
        tight: true,
    };
    let numbers = kind::List {
        kind: ListKind::Ordered { start: 7 },
        tight: true,
    };
    let item = block(kind::ListItem, [paragraph([text("child")])]);
    let nested = block(numbers, [item]);
    let parent = block(kind::ListItem, [paragraph([text("parent")]), nested]);
    let doc = document([block(bullets, [parent])]).unwrap();

    let output = serialize(&doc).unwrap();

    assert_eq!(output, "- parent\n\n  7. child\n");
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
fn keeps_the_final_editor_line_after_moving_its_preceding_list() {
    let doc = document([paragraph([text("last")]), paragraph([])]).unwrap();

    let output = serialize(&doc).unwrap();

    assert_eq!(output, "last\n\n\n");
}

#[test]
fn writes_typed_code_before_the_closing_fence() {
    let code = kind::CodeBlock {
        language: Some("txt".to_owned()),
        code: "> こんにちは".to_owned(),
    };
    let doc = document([block(code, [])]).unwrap();

    let output = serialize(&doc).unwrap();

    assert_eq!(output, "```txt\n> こんにちは\n```\n");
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
