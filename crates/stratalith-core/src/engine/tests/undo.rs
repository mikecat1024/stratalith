use super::*;

#[test]
fn restoring_blocks_keeps_neighbors_and_round_trips_through_undo_and_sync() {
    let doc = document([
        paragraph([text("before")]),
        paragraph([text("edited")]),
        paragraph([text("after")]),
    ])
    .unwrap();
    let (mut editor, mut peer) = shared_pair(doc.clone());
    let initial = editor
        .view()
        .track_blocks(doc.blocks()[2], doc.blocks()[1])
        .unwrap();
    let fragment = document([
        block(kind::BlockQuote, [paragraph([strong([text("原稿")])])]),
        paragraph([]),
        block(kind::ThematicBreak, []),
    ])
    .unwrap();

    let changes = editor
        .execute(
            Command::ReplaceBlocks {
                range: 1..2,
                fragment,
            },
            initial,
            None,
        )
        .unwrap();

    assert_eq!(changes.len(), 1);
    let restored = editor.document().clone();
    assert_eq!(restored.blocks().len(), 5);
    assert_eq!(restored.blocks()[0], doc.blocks()[0]);
    assert_eq!(restored.blocks()[4], doc.blocks()[2]);
    assert_eq!(
        restored.text_content(restored.blocks()[1]).as_deref(),
        Some("原稿")
    );
    assert!(
        restored
            .node(restored.blocks()[3])
            .unwrap()
            .is_kind(kind::ThematicBreak)
    );
    receive(&mut peer, &editor);
    assert_eq!(tree(peer.document()), tree(&restored));
    editor
        .execute(Command::Undo, editor.selection(), None)
        .unwrap();
    assert_eq!(tree(editor.document()), tree(&doc));
    assert_eq!(editor.selection(), initial);
    receive(&mut peer, &editor);
    assert_eq!(tree(peer.document()), tree(&doc));
    editor
        .execute(Command::Redo, editor.selection(), None)
        .unwrap();
    assert_eq!(tree(editor.document()), tree(&restored));
}

#[test]
fn restoring_blocks_at_a_gap_and_deleting_the_last_paragraph_keep_a_caret() {
    let mut editor = empty_editor();
    type_text(&mut editor, "B", None);
    let fragment = document([paragraph([text("A")])]).unwrap();

    editor
        .execute(
            Command::ReplaceBlocks {
                range: 0..0,
                fragment,
            },
            editor.selection(),
            None,
        )
        .unwrap();

    assert_eq!(editor.document().blocks().len(), 2);
    assert_eq!(
        editor
            .document()
            .text_content(editor.document().blocks()[0])
            .as_deref(),
        Some("A")
    );
    editor
        .execute(
            Command::ReplaceBlocks {
                range: 0..2,
                fragment: Document::new(),
            },
            editor.selection(),
            None,
        )
        .unwrap();
    assert_eq!(editor.document().blocks().len(), 1);
    type_text(&mut editor, "C", None);
    assert_eq!(
        editor
            .document()
            .text_content(editor.document().blocks()[0])
            .as_deref(),
        Some("C")
    );
}

#[test]
fn restoring_blocks_rejects_invalid_ranges_and_respects_structure_checks() {
    let mut editor = empty_editor();
    let saved = editor.snapshot();
    let replace = |range| Command::ReplaceBlocks {
        range,
        fragment: document([paragraph([text("invalid")])]).unwrap(),
    };

    let invalid = editor.execute(replace(0..2), editor.selection(), None);

    assert!(invalid.is_err());
    let rejected = editor
        .execute_with_structure_check(replace(0..1), editor.selection(), None, |_, _| false)
        .unwrap();
    assert!(rejected.is_empty());
    assert_eq!(editor.snapshot(), saved);
}

#[test]
fn replacing_a_backward_cross_paragraph_selection_is_one_undo_step() {
    let (mut a, mut b) = (None, None);
    let doc = document([
        paragraph([text("abc").capture(&mut a)]),
        paragraph([text("def").capture(&mut b)]),
    ])
    .unwrap();
    let (a, b) = (a.unwrap(), b.unwrap());
    let (left, right) = (doc.blocks()[0], doc.blocks()[1]);
    let selection = BlockSpan::new(block_position(right, 2), block_position(left, 1));
    let mut editor = editor_at(doc, block_position(left, 0));

    editor
        .execute(
            Command::InsertText("😀".into()),
            editor.view().track_selection(selection).unwrap(),
            None,
        )
        .unwrap();
    assert_eq!(editor.document.blocks(), &[left]);
    assert_text(&editor, a, "a😀f");
    assert_eq!(editor.view().selection_positions().focus().offset, 2);

    editor
        .execute(Command::Undo, editor.selection(), None)
        .unwrap();
    assert_eq!(editor.document.blocks(), &[left, right]);
    assert_text(&editor, a, "abc");
    assert_text(&editor, b, "def");
    assert_eq!(editor.view().selection_positions(), selection);
}

#[test]
fn enter_replaces_the_selection_and_redo_restores_the_split_ids() {
    let mut id = None;
    let doc = document([paragraph([text("abcd").capture(&mut id)])]).unwrap();
    let left = doc.blocks()[0];
    let selection = BlockSpan::new(block_position(left, 1), block_position(left, 3));
    let mut editor = EditorEngine::new(doc, selection).unwrap();
    editor
        .execute(Command::Enter, editor.selection(), None)
        .unwrap();
    let right = editor.document.blocks()[1];
    let suffix = editor.document.node(right).unwrap().children()[0];

    editor
        .execute(Command::Undo, editor.selection(), None)
        .unwrap();
    assert_text(&editor, id.unwrap(), "abcd");
    assert_eq!(editor.view().selection_positions(), selection);

    editor
        .execute(Command::Redo, editor.selection(), None)
        .unwrap();
    assert_eq!(editor.document.blocks(), &[left, right]);
    assert_text(&editor, id.unwrap(), "a");
    assert_text(&editor, suffix, "d");
    assert_eq!(
        editor.view().selection_positions(),
        BlockSpan::caret(block_position(right, 0))
    );
}

#[test]
fn a_new_edit_after_undo_discards_redo_without_reusing_abandoned_ids() {
    let doc = document([paragraph([])]).unwrap();
    let at = block_position(doc.blocks()[0], 0);
    let mut editor = editor_at(doc, at);
    editor
        .execute(Command::Enter, editor.selection(), None)
        .unwrap();
    let abandoned = editor.view().selection_positions().focus();
    editor
        .execute(Command::Undo, editor.selection(), None)
        .unwrap();

    editor
        .execute(Command::Enter, editor.selection(), None)
        .unwrap();
    let stale = editor.view().track_selection(BlockSpan::caret(abandoned));
    let redone = editor
        .execute(Command::Redo, editor.selection(), None)
        .unwrap();

    assert!(matches!(stale, Err(PositionError::NodeNotFound(id)) if id == abandoned.block));
    assert!(redone.is_empty());
    assert_ne!(
        editor.view().selection_positions().focus().block,
        abandoned.block
    );
}

#[stratalith_macros::stratest]
#[case::backspace_at_document_start(Command::Backspace)]
#[case::delete_at_document_end(Command::Delete)]
#[case::no_op(Command::NoOp)]
#[case::empty_insertion(Command::InsertText(String::new()))]
fn no_op_preserves_redo(#[case] command: Command) {
    let doc = document([paragraph([])]).unwrap();
    let at = block_position(doc.blocks()[0], 0);
    let mut editor = editor_at(doc, at);
    editor
        .execute(Command::InsertText("x".into()), editor.selection(), None)
        .unwrap();
    editor
        .execute(Command::Undo, editor.selection(), None)
        .unwrap();

    let committed = editor.execute(command, editor.selection(), None).unwrap();

    assert!(committed.is_empty());
    assert_eq!(
        tree(editor.document()),
        tree(&document([paragraph([])]).unwrap())
    );
    assert_eq!(editor.view().selection_positions(), BlockSpan::caret(at));

    let redone = editor
        .execute(Command::Redo, editor.selection(), None)
        .unwrap();

    assert_eq!(redone.len(), 1);
    assert_eq!(
        tree(editor.document()),
        tree(&document([paragraph([text("x")])]).unwrap())
    );
    assert_eq!(
        editor.view().selection_positions(),
        BlockSpan::caret(TextBlockPosition {
            offset: 1,
            affinity: Affinity::Upstream,
            ..at
        })
    );
}

#[test]
fn failed_split_after_range_deletion_preserves_document_selection_and_redo() {
    let mut id = None;
    let doc = document([text_block(
        kind::Heading {
            level: HeadingLevel::H1,
        },
        [text("abc").capture(&mut id)],
    )])
    .unwrap();
    let block = doc.blocks()[0];
    let selection = BlockSpan::new(block_position(block, 0), block_position(block, 2));
    let mut editor = EditorEngine::new(doc, selection).unwrap();
    editor
        .execute(Command::Delete, editor.selection(), None)
        .unwrap();
    editor
        .execute(Command::Undo, editor.selection(), None)
        .unwrap();

    let other_range = BlockSpan::new(selection.anchor(), block_position(block, 1));
    let transaction = Transaction::new([
        Edit::Delete(other_range),
        Edit::SplitParagraph(other_range.anchor()),
    ]);

    let split = EditStep::stage_transaction(
        editor.document(),
        transaction,
        other_range.anchor(),
        Affinity::Downstream,
        None,
    );

    assert!(matches!(split, Err(EditError::ExpectedParagraph(id)) if id == block));
    assert_text(&editor, id.unwrap(), "abc");
    assert_eq!(editor.view().selection_positions(), selection);
    let redone = editor
        .execute(Command::Redo, editor.selection(), None)
        .unwrap();

    assert_eq!(redone.len(), 1);
    assert_text(&editor, id.unwrap(), "c");
}
