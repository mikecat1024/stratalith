use super::*;

#[stratalith_macros::stratest]
#[case::backspace(Command::Backspace, "ao", 1)]
#[case::delete(Command::Delete, "a😀", 2)]
fn directional_deletion_at_a_caret_removes_one_scalar(
    #[case] command: Command,
    #[case] expected: &str,
    #[case] offset: usize,
) {
    let mut id = None;
    let doc = document([paragraph([text("a😀o").capture(&mut id)])]).unwrap();
    let at = block_position(doc.blocks()[0], 2);
    let mut editor = editor_at(doc, at);

    editor.execute(command, editor.selection(), None).unwrap();

    assert_text(&editor, id.unwrap(), expected);
    assert_eq!(
        editor.view().selection_positions(),
        BlockSpan::caret(TextBlockPosition { offset, ..at })
    );
}

#[stratalith_macros::stratest]
#[case::backspace(Command::Backspace)]
#[case::delete(Command::Delete)]
fn directional_deletion_removes_the_entire_selection(#[case] command: Command) {
    let mut id = None;
    let doc = document([paragraph([text("a😀ob").capture(&mut id)])]).unwrap();
    let block = doc.blocks()[0];
    let mut editor = EditorEngine::new(
        doc,
        BlockSpan::new(block_position(block, 3), block_position(block, 1)),
    )
    .unwrap();

    editor.execute(command, editor.selection(), None).unwrap();

    assert_text(&editor, id.unwrap(), "ab");
    assert_eq!(
        editor.view().selection_positions(),
        BlockSpan::caret(block_position(block, 1))
    );
}

#[stratalith_macros::stratest]
#[case::backspace(Command::Backspace, 1, 0)]
#[case::delete(Command::Delete, 0, 1)]
fn directional_deletion_joins_sibling_paragraphs_at_the_boundary(
    #[case] command: Command,
    #[case] paragraph_index: usize,
    #[case] offset: usize,
) {
    let mut node = None;
    let doc = document([block(
        kind::BlockQuote,
        [
            paragraph([text("L").capture(&mut node)]),
            paragraph([text("R")]),
        ],
    )])
    .unwrap();
    let parent = doc.blocks()[0];
    let siblings = doc.node(parent).unwrap().children();
    let left = siblings[0];
    let at = block_position(siblings[paragraph_index], offset);
    let mut editor = editor_at(doc, at);

    editor.execute(command, editor.selection(), None).unwrap();

    assert_eq!(editor.document.node(parent).unwrap().children(), &[left]);
    assert_text(&editor, node.unwrap(), "LR");
    assert_eq!(
        editor.view().selection_positions(),
        BlockSpan::caret(block_position(left, 1))
    );
}

#[test]
fn enter_across_paragraph_and_code_preserves_the_unselected_text() {
    let doc = document([
        paragraph([text("ab")]),
        block(
            kind::CodeBlock {
                language: None,
                code: "cd".into(),
            },
            [],
        ),
    ])
    .unwrap();
    let at = block_position(doc.blocks()[0], 1);
    let range = BlockSpan::new(at, block_position(doc.blocks()[1], 1));
    let mut editor = EditorEngine::new(doc, range).unwrap();
    let before = editor.document().clone();

    editor
        .execute(Command::Enter, editor.selection(), None)
        .unwrap();
    let [prefix, inserted, suffix] = editor.document().blocks() else {
        panic!("expected a paragraph break before the surviving code block");
    };
    assert_eq!(
        editor.document().text_content(*prefix).as_deref(),
        Some("a")
    );
    assert!(matches!(
        editor.document().node(*suffix).unwrap().kind(),
        NodeKind::CodeBlock(kind::CodeBlock { code, .. }) if code == "d"
    ));
    assert_eq!(editor.view().selection_positions().focus().block, *inserted);
    let after = editor.document().clone();

    editor
        .execute(Command::Undo, editor.selection(), None)
        .unwrap();
    assert_eq!(tree(editor.document()), tree(&before));
    assert_eq!(editor.view().selection_positions(), range);
    editor
        .execute(Command::Redo, editor.selection(), None)
        .unwrap();
    assert_eq!(tree(editor.document()), tree(&after));
}

#[test]
fn enter_inside_code_inserts_a_newline_in_the_same_block() {
    let code = kind::CodeBlock {
        language: Some("rs".into()),
        code: "€😀".into(),
    };
    let doc = document([block(code, [])]).unwrap();
    let at = block_position(doc.blocks()[0], 1);
    let mut editor = editor_at(doc, at);

    editor
        .execute(Command::Enter, editor.selection(), None)
        .unwrap();

    assert_eq!(editor.document.blocks(), &[at.block]);
    assert_eq!(
        editor.document.node(at.block).unwrap().kind(),
        &NodeKind::CodeBlock(kind::CodeBlock {
            language: Some("rs".into()),
            code: "€\n😀".into(),
        }),
    );
    assert_eq!(
        editor.view().selection_positions(),
        BlockSpan::caret(block_position(at.block, 2))
    );
}

#[stratalith_macros::stratest]
#[case::start(0)]
#[case::middle(1)]
#[case::end(2)]
fn backspace_rejoins_a_just_split_list_item(#[case] offset: usize) {
    let mut original = None;
    let list = kind::List {
        kind: crate::ListKind::Ordered { start: 3 },
        tight: true,
    };
    let doc = document([block(
        list,
        [
            block(
                kind::ListItem,
                [paragraph([text("前後")]).capture(&mut original)],
            ),
            block(kind::ListItem, [paragraph([text("末")])]),
        ],
    )])
    .unwrap();
    let at = block_position(original.unwrap(), offset);
    let mut editor = editor_at(doc.clone(), at);

    editor
        .execute(Command::Enter, editor.selection(), None)
        .unwrap();
    let split = editor.document().clone();
    editor
        .execute(Command::Backspace, editor.selection(), None)
        .unwrap();
    let joined = editor.document().clone();
    let position = editor.view().selection_positions();
    editor
        .execute(Command::Undo, editor.selection(), None)
        .unwrap();

    assert_eq!(tree(&joined), tree(&doc));
    assert_eq!(position, BlockSpan::caret(at));
    assert_eq!(tree(editor.document()), tree(&split));
}

#[stratalith_macros::stratest]
#[case::inside_format(1)]
#[case::between_distinct_formats(2)]
#[case::inside_code(3)]
#[case::between_adjacent_code_spans(4)]
fn rejoining_a_list_preserves_inline_boundaries(#[case] offset: usize) {
    use crate::builder::inline;
    let mut original = None;
    let doc = document([block(
        kind::List {
            kind: crate::ListKind::Bullet,
            tight: true,
        },
        [block(
            kind::ListItem,
            [paragraph([
                strong([inline(kind::Emphasis, [text("前後")])]),
                inline(kind::Code("ab".into()), []),
                inline(kind::Code("cd".into()), []),
            ])
            .capture(&mut original)],
        )],
    )])
    .unwrap();
    let at = block_position(original.unwrap(), offset);
    let mut editor = editor_at(doc.clone(), at);

    editor
        .execute(Command::Enter, editor.selection(), None)
        .unwrap();
    editor
        .execute(Command::Backspace, editor.selection(), None)
        .unwrap();

    assert_eq!(tree(editor.document()), tree(&doc));
    assert_eq!(editor.view().selection_positions(), BlockSpan::caret(at));
}

#[test]
fn enter_in_a_list_tracks_the_new_paragraph_across_different_preview_and_live_ids() {
    let mut original = None;
    let list = kind::List {
        kind: crate::ListKind::Bullet,
        tight: true,
    };
    let doc = document([block(
        list,
        [block(
            kind::ListItem,
            [paragraph([text("abcd")]).capture(&mut original)],
        )],
    )])
    .unwrap();
    let at = block_position(original.unwrap(), 2);
    let mut editor = editor_at(doc, at);
    // The command allocates the new paragraph before its list item.
    // The shared tree places the new item first, then its paragraph.
    let (_, changes) = Transaction::new([Edit::SplitBlock {
        at,
        placement: stratalith_document::SplitPlacement::NewListItem,
    }])
    .stage(editor.document())
    .unwrap();
    let preview_caret = changes.map_selection(BlockSpan::caret(at)).unwrap().focus();

    editor
        .execute(Command::Enter, editor.selection(), None)
        .unwrap();
    let committed = editor.view().selection_positions().focus();
    type_text(&mut editor, "X", None);

    assert_ne!(preview_caret.block, committed.block);
    assert_eq!(committed.offset, 0);
    assert_eq!(
        editor.document().text_content(committed.block).as_deref(),
        Some("Xcd")
    );
    assert_eq!(
        editor.document().text_content(at.block).as_deref(),
        Some("ab")
    );
}
