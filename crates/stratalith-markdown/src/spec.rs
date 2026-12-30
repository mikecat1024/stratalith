use super::*;
use stratalith_document::{Document, NodeKind};

include!(concat!(env!("OUT_DIR"), "/markdown_cases.rs"));

fn tree(doc: &Document) -> Vec<(&NodeKind, usize)> {
    doc.walk().map(|n| (n.kind(), n.children().len())).collect()
}

#[stratalith_macros::stratest]
#[case::entity_whitespace_in_emphasis("*&nbsp;word&nbsp;*")]
#[case::line_endings_in_link("[label](<a&#10;b> \"title&#13;\")")]
#[case::entities_in_fence_info("~~~&#32;rust&#10;example&#32;\ncode\n~~~")]
#[case::empty_document("")]
#[case::empty_heading("##")]
#[case::heading_with_cjk_and_crlf("###### \u{4e00}\u{4e8c}\u{4e09} ###\r\n\r\n---")]
#[case::nested_emphasis("__Hello *world*__ and ***both*** and **_nested_**")]
#[case::soft_and_hard_breaks("before\nsecond  \nthird\\\nfourth")]
#[case::escapes_and_literal_markers(r"\# word \*literal\* \[unclosed and foo_bar_baz")]
#[case::image_and_link("![*alt*](<a b> \"caption\") and [read](path_(v1))")]
#[case::literal_fenced_code("~~~rust ignore\n\n```\n**literal**\n~~~")]
#[case::nested_lists_in_quote("> ++\n>\n> 12) a\n>     - b\n> 13) c")]
#[case::loose_list_and_paragraph("- first\n\n  second paragraph\n\n- next\n\nend")]
#[case::adjacent_lists("* first\n+ separate\n1. ordered\n2. next")]
#[case::code_spans_with_backticks_and_spaces("`` `a` `` `   ` end")]
#[case::unclosed_link_and_emphasis("text [incomplete]( x **open")]
#[case::list_with_link_rule_and_sublist("3. [`]`](page)\n   - ***\n   - nested")]
#[case::loose_nested_list("- one\n  - a\n\n  - b\n- two")]
#[case::list_with_blank_line_in_fenced_code("- ~~~\n  a\n\n  b\n  ~~~\n- next")]
#[case::quote_with_loose_list_and_separate_quote("> - first\n>\n>   second\n\n> separate")]
fn parsed_documents_survive_canonical_serialization(#[case] source: &str) {
    let doc = parse(source).unwrap();
    let expected = tree(&doc);

    let serialized = serialize(&doc).unwrap();
    let reparsed = parse(&serialized).unwrap();

    assert_eq!(tree(&reparsed), expected, "{source:?} -> {serialized:?}");
}

fn check_inline_boundaries(source: &str) {
    let original = parse(source).unwrap();
    let expected = tree(&original);

    let output = serialize(&original).unwrap_or_else(|error| panic!("{source:?}: {error}"));
    let reparsed = parse(&output).unwrap();

    assert_eq!(tree(&reparsed), expected, "{source:?} -> {output:?}");
}

mod editor_lists {
    use super::*;
    use stratalith_core::{
        Affinity, BlockSpan, Command, EditorEngine, Selection, TextBlockPosition,
    };

    fn open(source: &str) -> EditorEngine {
        let doc = parse(source).unwrap();
        let first = doc.walk().find(|node| node.kind().is_text_block()).unwrap();
        let at = TextBlockPosition {
            block: first.id(),
            offset: 0,
            affinity: Affinity::Downstream,
        };
        EditorEngine::new(doc, BlockSpan::caret(at)).unwrap()
    }

    #[test]
    fn backspace_at_paragraph_start_removes_preceding_empty_bullet() {
        let doc = parse("# 見出し\n\n-\n\n次の段落").unwrap();
        let start = BlockSpan::caret(TextBlockPosition {
            block: doc.blocks()[2],
            offset: 0,
            affinity: Affinity::Downstream,
        });
        let mut editor = EditorEngine::new(doc, start).unwrap();

        editor
            .execute(Command::Backspace, editor.selection(), None)
            .unwrap();

        assert_eq!(
            serialize_fragment(editor.document()).unwrap(),
            "# 見出し\n\n次の段落"
        );
        assert_eq!(editor.view().selection_positions(), start);
    }

    #[test]
    fn backspace_removes_only_the_empty_last_bullet_and_undo_restores_it() {
        let doc = parse("- keep\n-\n\nnext").unwrap();
        let start = BlockSpan::caret(TextBlockPosition {
            block: doc.blocks()[1],
            offset: 0,
            affinity: Affinity::Downstream,
        });
        let mut editor = EditorEngine::new(doc, start).unwrap();
        let before = editor.view_bytes();

        editor
            .execute(Command::Backspace, editor.selection(), None)
            .unwrap();
        let after = serialize_fragment(editor.document()).unwrap();
        editor
            .execute(Command::Undo, editor.selection(), None)
            .unwrap();

        assert_eq!(after, "- keep\n\nnext");
        assert_eq!(editor.view_bytes(), before);
    }

    #[test]
    fn pasting_nested_lists_joins_items_without_flattening_their_children() {
        let mut editor = open("draft");
        let root = editor.document().blocks()[0];
        let selection = editor.view().track_blocks(root, root).unwrap();
        let source = "- 親項目\n  - 項目 A\n  + 項目 B\n    - 子項目\n  * 項目 C";
        let command = paste_command(&editor, selection, source).unwrap().unwrap();

        editor.execute(command, selection, None).unwrap();

        assert_eq!(
            serialize_fragment(editor.document()).unwrap(),
            "- 親項目\n  - 項目 A\n  - 項目 B\n    - 子項目\n  - 項目 C"
        );
    }

    #[test]
    fn reopening_a_draft_maps_the_selected_list_to_the_merged_block() {
        let doc = parse("- A\n+ B\n\n+ C").unwrap();
        let index = doc
            .walk()
            .filter(|n| n.kind().is_block())
            .position(|node| node.id() == doc.blocks()[1])
            .unwrap() as u32;
        let mut bytes: Vec<_> = [index, 0, index, 0, 4]
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect();
        bytes.extend(stratalith_document::binary::encode(&doc));

        let editor = EditorEngine::from_snapshot(&bytes).unwrap();

        assert_eq!(
            serialize_fragment(editor.document()).unwrap(),
            "- A\n\n- B\n\n- C"
        );
        let Selection::Block(range) = editor.selection() else {
            panic!("expected block selection")
        };
        assert_eq!(
            editor.view().resolve_blocks(range).unwrap(),
            [editor.document().blocks()[0]; 2]
        );
    }

    #[test]
    fn moving_a_list_next_to_another_joins_them_in_one_undo_step() {
        let mut editor = open("- A\n\ngap\n\n- B");
        let root = editor.document().blocks()[2];
        let selection = editor.view().track_blocks(root, root).unwrap();

        editor
            .execute(Command::MoveBlocksTo(1), selection, None)
            .unwrap();
        let moved = serialize_fragment(editor.document()).unwrap();
        let selected = editor.view_bytes();
        editor
            .execute(Command::Undo, editor.selection(), None)
            .unwrap();
        let undone = serialize_fragment(editor.document()).unwrap();
        editor
            .execute(Command::Redo, editor.selection(), None)
            .unwrap();

        assert_eq!(moved, "- A\n- B\n\ngap");
        assert_eq!(undone, "- A\n\ngap\n\n- B");
        assert_eq!(editor.view_bytes(), selected);
    }

    #[test]
    fn paragraphs_and_ordered_lists_keep_bullet_lists_separate() {
        let source = "- A\n\ngap\n\n- B\n1. C\n2) D\n- E";

        let editor = open(source);

        assert_eq!(editor.document().blocks().len(), 6);
    }
}
