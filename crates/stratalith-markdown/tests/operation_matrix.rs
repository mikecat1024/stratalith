#![cfg(feature = "commonmark")]

use stratalith_core::{Affinity, BlockSpan, Command, Document, EditorEngine, TextBlockPosition};
use stratalith_document::{InlineFormat, NodeKind, TextBlock};
use stratalith_macros::stratest;
use stratalith_markdown::{parse, paste_command, serialize, serialize_selection};

fn position(document: &Document, block: usize, offset: usize) -> TextBlockPosition {
    TextBlockPosition {
        block: document
            .walk()
            .filter(|node| node.kind().is_text_block())
            .nth(block)
            .unwrap()
            .id(),
        offset,
        affinity: Affinity::Downstream,
    }
}

#[stratest]
#[case::ordered("1. parent\n   1. child\n      1. hogehoge", 2, "hogehoge")]
#[case::bullet("- parent\n  - child\n    - **hogehoge**", 2, "**hogehoge**")]
#[case::subtree(
    "1. parent\n   1. child\n      1. hogehoge",
    1,
    "1. child\n   1. hogehoge"
)]
#[case::whole(
    "1. parent\n   1. child\n      1. hogehoge",
    0,
    "1. parent\n   1. child\n      1. hogehoge"
)]
fn copy_only_selected_list_levels(
    #[case] source: &str,
    #[case] first: usize,
    #[case] expected: &str,
) {
    let document = parse(source).unwrap();
    let span = BlockSpan::new(position(&document, first, 0), position(&document, 2, 8));

    let copied = serialize_selection(&document, span).unwrap();

    assert_eq!(copied, expected);
}

#[derive(Debug, PartialEq)]
struct EditorState {
    tree: Vec<(NodeKind, usize)>,
    endpoints: [(usize, usize, Affinity); 2],
}

fn snapshot(editor: &EditorEngine) -> EditorState {
    let document = editor.document();
    let selection = editor.view().selection_positions();
    let endpoints = [selection.anchor(), selection.focus()].map(|point| {
        (
            document
                .walk()
                .position(|node| node.id() == point.block)
                .unwrap(),
            point.offset,
            point.affinity,
        )
    });
    let tree = document
        .walk()
        .map(|node| (node.kind().clone(), node.children().len()))
        .collect();
    EditorState { tree, endpoints }
}

#[stratest]
#[case::paragraph("a😀z")]
#[case::heading_1("# a😀z")]
#[case::heading_2("## a😀z")]
#[case::heading_3("### a😀z")]
#[case::heading_4("#### a😀z")]
#[case::heading_5("##### a😀z")]
#[case::heading_6("###### a😀z")]
#[case::setext_heading("a😀z\n---")]
#[case::quote("> a😀z")]
#[case::nested_quote("> > a😀z")]
#[case::bullet("- a😀z\n- next")]
#[case::ordered("7. a😀z\n8. next")]
#[case::nested_list("- outer\n  1. a😀z\n  2. next")]
#[case::loose_list("1. a😀z\n\n2. next")]
#[case::empty_list_item("-")]
#[case::rule("***")]
#[case::block_html("<section>raw</section>")]
#[case::fenced_code("```rs\na😀z\n```")]
#[case::indented_code("    a😀z")]
#[case::strong("**a😀z**")]
#[case::emphasis("*a😀z*")]
#[case::nested_emphasis("***a😀z***")]
#[case::inline_code("`a😀z`")]
#[case::soft_break("a\nz")]
#[case::hard_break("a\\\nz")]
#[case::inline_html("a<i>😀</i>z")]
#[case::link("[a😀z](https://example.com)")]
#[case::image("a![😀](photo.png)z")]
#[case::autolink("<https://example.com>")]
#[case::entities_and_escapes("a&amp;\\*z")]
fn edit_every_selection(#[case] markdown: &str) {
    let document = parse(&format!("Before\n\n{markdown}\n\nAfter")).unwrap();
    serialize(&document).expect("the imported Markdown must be exportable");
    let blocks: Vec<_> = document
        .walk()
        .filter_map(|node| TextBlock::new(&document, node.id()).ok())
        .map(|block| block.cursor_len())
        .collect();
    let positions: Vec<_> = blocks
        .iter()
        .enumerate()
        .flat_map(|(index, &len)| (0..=len).map(move |offset| (index, offset)))
        .map(|(index, offset)| position(&document, index, offset))
        .collect();
    let selections = positions.iter().flat_map(|&anchor| {
        positions
            .iter()
            .map(move |&focus| BlockSpan::new(anchor, focus))
    });

    for span in selections {
        let clipboard = serialize_selection(&document, span).unwrap();
        for operation in [
            "type",
            "link",
            "set link",
            "remove link",
            "bold",
            "italic",
            "inline code",
            "replace",
            "cut",
            "paste selection",
            "paste text",
            "paste inline",
            "paste blocks",
            "enter",
            "hard break",
            "clear document",
            "backspace",
            "delete",
            "indent",
            "outdent",
        ] {
            let context = || format!("{markdown:?}, {operation}, {span:?}");
            let mut editor = EditorEngine::new(document.clone(), span).unwrap();
            let target = editor.selection();
            let paste = |text| paste_command(&editor, target, text).unwrap();
            let command = match operation {
                "type" => Some(Command::InsertText("猫".into())),
                "link" => Some(Command::InsertText("https://example.org".into())),
                "set link" => Some(Command::SetLink(Some("https://example.org".into()))),
                "remove link" => Some(Command::SetLink(None)),
                "bold" => Some(Command::ToggleFormat(InlineFormat::Strong)),
                "italic" => Some(Command::ToggleFormat(InlineFormat::Emphasis)),
                "inline code" => Some(Command::ToggleFormat(InlineFormat::Code)),
                "replace" => Some(Command::ReplaceRange {
                    target,
                    text: "😀".into(),
                }),
                "cut" => Some(Command::ReplaceRange {
                    target,
                    text: String::new(),
                }),
                "paste selection" => paste(&clipboard),
                "paste text" => paste("猫"),
                "paste inline" => paste("**猫**"),
                "paste blocks" => paste("> 猫\n\n- item"),
                "enter" => Some(Command::Enter),
                "hard break" => Some(Command::InsertHardBreak),
                "clear document" => Some(Command::ClearDocument),
                "backspace" => Some(Command::Backspace),
                "delete" => Some(Command::Delete),
                "indent" => Some(Command::IndentListItem),
                "outdent" => Some(Command::OutdentListItem),
                _ => unreachable!(),
            };
            let Some(command) = command else {
                continue;
            };
            let before = snapshot(&editor);

            let committed = editor
                .execute(command, target, None)
                .unwrap_or_else(|error| panic!("{}: {error}", context()));

            let changed = !committed.is_empty();
            let after = snapshot(&editor);
            if changed {
                let reopened = EditorEngine::from_snapshot(&editor.snapshot()).unwrap();
                assert_eq!(snapshot(&reopened), after, "{}: restore draft", context());
                editor
                    .execute(Command::Undo, editor.selection(), None)
                    .unwrap();
                assert_eq!(snapshot(&editor), before, "{}: undo", context());
                editor
                    .execute(Command::Redo, editor.selection(), None)
                    .unwrap();
                assert_eq!(snapshot(&editor), after, "{}: redo", context());
            } else {
                assert_eq!(after, before, "{}: no-op", context());
            }
        }
    }
}

#[stratest]
#[case::rule("***")]
#[case::raw_html("<section>raw</section>")]
fn delete_adjacent_atomic_block(#[case] markdown: &str) {
    let document = parse(&format!("Before\n\n{markdown}\n\nAfter")).unwrap();
    for (point, command) in [
        (position(&document, 0, 6), Command::Delete),
        (position(&document, 1, 0), Command::Backspace),
    ] {
        let mut editor = EditorEngine::new(document.clone(), BlockSpan::caret(point)).unwrap();
        let before = snapshot(&editor);

        editor.execute(command, editor.selection(), None).unwrap();

        assert_eq!(
            stratalith_markdown::serialize(editor.document()).unwrap(),
            "Before\n\nAfter\n"
        );
        assert_eq!(editor.view().selection_positions(), BlockSpan::caret(point));
        editor
            .execute(Command::Undo, editor.selection(), None)
            .unwrap();
        assert_eq!(snapshot(&editor), before);
    }
}
