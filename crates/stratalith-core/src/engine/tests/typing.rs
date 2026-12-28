use super::*;

#[test]
fn typing_groups_use_the_gap_since_the_last_insertion() {
    let doc = document([paragraph([])]).unwrap();
    let at = block_position(doc.blocks()[0], 0);
    let mut editor = editor_at(doc, at);

    for (text, millis) in [("a", 0), ("b", 500), ("c", 1000), ("d", 1501)] {
        editor
            .execute(
                Command::InsertText(text.into()),
                editor.selection(),
                Some(Duration::from_millis(millis)),
            )
            .unwrap();
    }
    editor
        .execute(Command::Undo, editor.selection(), None)
        .unwrap();

    let after_first_undo = editor.document().clone();
    let grouped_operations = editor
        .execute(Command::Undo, editor.selection(), None)
        .unwrap()
        .len();
    let remaining_operations = editor
        .execute(Command::Undo, editor.selection(), None)
        .unwrap()
        .len();

    assert_eq!(
        tree(&after_first_undo),
        tree(&document([paragraph([text("abc")])]).unwrap())
    );
    assert_eq!(grouped_operations, 1);
    assert_eq!(
        tree(editor.document()),
        tree(&document([paragraph([])]).unwrap())
    );
    assert_eq!(remaining_operations, 0);
}

#[test]
fn untimed_typing_is_separate_from_both_neighbors() {
    let mut id = None;
    let doc = document([paragraph([text("x").capture(&mut id)])]).unwrap();
    let at = block_position(doc.blocks()[0], 1);
    let mut editor = editor_at(doc, at);
    let id = id.unwrap();

    for (text, time) in [
        ("a", Some(Duration::ZERO)),
        ("b", None),
        ("c", Some(Duration::ZERO)),
    ] {
        editor
            .execute(Command::InsertText(text.into()), editor.selection(), time)
            .unwrap();
    }
    editor
        .execute(Command::Undo, editor.selection(), None)
        .unwrap();
    let after_first_undo = editor.view().selection_positions();
    editor
        .execute(Command::Undo, editor.selection(), None)
        .unwrap();

    assert_eq!(after_first_undo.focus().offset, 3);
    assert_text(&editor, id, "xa");
}

#[test]
fn consecutive_typing_at_a_formatting_boundary_stays_in_one_context_and_undo_step() {
    let mut bold_text = None;
    let doc = document([paragraph([
        strong([text("a").capture(&mut bold_text)]),
        text("b"),
    ])])
    .unwrap();
    let at = TextBlockPosition {
        affinity: Affinity::Upstream,
        ..block_position(doc.blocks()[0], 1)
    };
    let mut editor = editor_at(doc, at);
    let now = Some(Duration::ZERO);
    editor
        .execute(Command::InsertText("€".into()), editor.selection(), now)
        .unwrap();
    editor.set_selection(editor.selection()).unwrap();
    editor
        .execute(Command::InsertText("😀".into()), editor.selection(), now)
        .unwrap();
    let typed = editor.view().selection_positions();

    editor
        .execute(Command::Undo, editor.selection(), None)
        .unwrap();
    let before = editor.view().selection_positions();
    let remaining_operations = editor
        .execute(Command::Undo, editor.selection(), None)
        .unwrap()
        .len();
    editor
        .execute(Command::Redo, editor.selection(), None)
        .unwrap();

    assert_eq!(remaining_operations, 0);
    assert_eq!(before, BlockSpan::caret(at));
    assert_eq!(
        typed,
        BlockSpan::caret(TextBlockPosition { offset: 3, ..at })
    );
    assert_eq!(editor.view().selection_positions(), typed);
    assert_text(&editor, bold_text.unwrap(), "a€😀");
}

#[test]
fn moving_the_caret_separates_typing_groups_and_redo_restores_the_edit_caret() {
    let doc = document([paragraph([])]).unwrap();
    let at = block_position(doc.blocks()[0], 0);
    let mut editor = editor_at(doc, at);
    let now = Some(Duration::ZERO);
    editor
        .execute(Command::InsertText("a".into()), editor.selection(), now)
        .unwrap();
    let id = editor.document.node(at.block).unwrap().children()[0];
    let after_a = editor.view().selection_positions();
    editor
        .set_selection(editor.view().track_selection(BlockSpan::caret(at)).unwrap())
        .unwrap();
    editor
        .set_selection(editor.view().track_selection(after_a).unwrap())
        .unwrap();
    editor
        .execute(Command::InsertText("b".into()), editor.selection(), now)
        .unwrap();
    let typed = editor.view().selection_positions();
    editor
        .set_selection(editor.view().track_selection(BlockSpan::caret(at)).unwrap())
        .unwrap();

    editor
        .execute(Command::Undo, editor.selection(), None)
        .unwrap();
    assert_text(&editor, id, "a");
    assert_eq!(editor.view().selection_positions(), after_a);

    editor
        .execute(Command::Redo, editor.selection(), None)
        .unwrap();
    assert_text(&editor, id, "ab");
    assert_eq!(editor.view().selection_positions(), typed);
}
