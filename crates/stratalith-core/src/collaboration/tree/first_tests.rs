use super::*;
use crate::builder::{document, paragraph};
use crate::collaboration::{ElementId, ElementSpan};
use crate::{Affinity, BlockSpan, Command, EditorEngine, EditorError, Selection};

fn empty_editor() -> (EditorEngine, TextBlockPosition) {
    let doc = document([paragraph([])]).unwrap();
    let start = TextBlockPosition {
        block: doc.blocks()[0],
        offset: 0,
        affinity: Affinity::Downstream,
    };
    let editor = EditorEngine::new(doc, BlockSpan::caret(start)).unwrap();
    (editor, start)
}

#[test]
fn first_unicode_patch_and_history_keep_the_original_text_ids() {
    let (mut editor, start) = empty_editor();
    let empty = editor.snapshot().unwrap();
    let before = editor.selection();
    assert!(editor.operations().is_empty());

    let body = "あ".repeat(1023) + "猫🌱e\u{301}";
    editor
        .execute(Command::InsertText(body.clone()), before, None)
        .unwrap();
    let [patch] = editor.operations() else {
        panic!("expected a single initial operation");
    };
    let insertion = patch.id;
    assert_eq!((insertion.sequence, insertion.operation), (1, 0));
    assert!(patch.dependencies.is_empty());
    assert_eq!(
        patch.edit,
        DocumentEdit::Patch(vec![
            NodeEdit::Place {
                node: FIRST_TEXT,
                parent: Some(ROOT_PARAGRAPH),
                after: None,
            },
            NodeEdit::Kind {
                node: FIRST_TEXT,
                kind: kind::Text(String::new()).into(),
            },
            NodeEdit::Text {
                node: FIRST_TEXT,
                edit: TextEdit::Replace {
                    insert_after: None,
                    deletes: vec![],
                    text: body.clone(),
                },
            },
        ])
    );

    let filled = editor.snapshot().unwrap();
    let after = editor.selection();
    let leaf = editor.document().node(start.block).unwrap().children()[0];
    assert_eq!(editor.view().selection_positions().focus().offset, 1027);
    let at = |offset| TextBlockPosition { offset, ..start };
    let across = BlockSpan::new(at(1023), at(1025));
    let tracked = editor.view().track_selection(across).unwrap();
    for (command, undone, snapshot, selection) in [
        (Command::Undo, true, empty, before),
        (Command::Redo, false, filled, after),
    ] {
        let [change] = editor.execute(command, editor.selection(), None).unwrap() else {
            panic!("expected one history operation");
        };
        assert_eq!(
            change.edit,
            DocumentEdit::SetUndone {
                targets: vec![insertion],
                undone,
            }
        );
        assert_eq!(editor.snapshot().unwrap(), snapshot);
        assert_eq!(editor.selection(), selection);
        assert_eq!(editor.document().node(leaf).is_none(), undone);
    }
    assert_eq!(editor.document().text_content(leaf), Some(body));
    assert_eq!(editor.view().resolve_selection(tracked).unwrap(), across);

    erase_and_check_ids(&mut editor, tracked, insertion, 1023, 1024);
}

#[test]
fn repeated_first_undo_redo_restores_saved_selections_after_user_moves() {
    use Affinity::{Downstream, Upstream};

    let (mut editor, start) = empty_editor();
    let at = |offset, affinity| TextBlockPosition {
        offset,
        affinity,
        ..start
    };
    let empty = BlockSpan::new(at(0, Upstream), at(0, Downstream));
    let before = editor.view().track_selection(empty).unwrap();
    editor.set_selection(before).unwrap();

    // The base letter and combining mark fall in different 1024-scalar runs.
    let body = "猫".repeat(1023) + "e\u{301}🌱";
    let end = body.chars().count();
    editor
        .execute(Command::InsertText(body), before, None)
        .unwrap();
    let after = editor.selection();
    let caret = BlockSpan::caret(at(end, Upstream));
    let expanded = BlockSpan::new(at(0, Upstream), at(end, Downstream));
    assert_eq!(editor.view().selection_positions(), caret);
    assert_eq!(editor.view().resolve_selection(before).unwrap(), expanded);

    let saved = [
        BlockSpan::new(at(end, Downstream), at(0, Upstream)),
        BlockSpan::new(at(1025, Upstream), at(1023, Downstream)),
        BlockSpan::new(at(1024, Downstream), at(1024, Upstream)),
    ]
    .map(|span| (span, editor.view().track_selection(span).unwrap()));

    for (span, moved) in saved {
        editor.set_selection(moved).unwrap();
        assert_eq!(editor.view().selection_positions(), span);
        editor.execute(Command::Undo, moved, None).unwrap();
        assert_eq!(editor.selection(), before);
        assert_eq!(editor.view().selection_positions(), empty);
        for (range, handle) in saved {
            let collapsed =
                BlockSpan::new(at(0, range.anchor().affinity), at(0, range.focus().affinity));
            assert_eq!(editor.view().resolve_selection(handle).unwrap(), collapsed);
        }

        editor.set_selection(moved).unwrap();
        editor.execute(Command::Redo, moved, None).unwrap();
        assert_eq!(editor.selection(), after);
        assert_eq!(editor.view().selection_positions(), caret);
        assert_eq!(editor.view().resolve_selection(before).unwrap(), expanded);
        for (range, handle) in saved {
            assert_eq!(editor.view().resolve_selection(handle).unwrap(), range);
        }
    }
}

// The outgoing deletion exposes both the anchor and the original element IDs.
fn erase_and_check_ids(
    editor: &mut EditorEngine,
    tracked: Selection,
    insertion: OperationId,
    first: u32,
    last: u32,
) {
    let erase = Command::ReplaceRange {
        target: tracked,
        text: String::new(),
    };
    let changes = editor.execute(erase, editor.selection(), None).unwrap();
    assert_eq!(changes.len(), 1);
    let scalar = |character| ElementId { insertion, character };
    assert_eq!(
        changes[0].edit,
        DocumentEdit::Patch(vec![NodeEdit::Text {
            node: FIRST_TEXT,
            edit: TextEdit::Replace {
                insert_after: Some(scalar(first - 1)),
                deletes: vec![ElementSpan {
                    first: scalar(first),
                    last,
                }],
                text: String::new(),
            },
        }])
    );
}

#[test]
fn concurrent_history_deliveries_converge_after_retry_and_duplicates() {
    use ApplyOutcome::{Applied, Duplicate};

    let body = "猫🌱e\u{301}";
    // Fork the same private history before assigning distinct writer IDs.
    let branch = |writer, redo| {
        let (mut editor, _) = empty_editor();
        editor
            .execute(Command::InsertText(body.into()), editor.selection(), None)
            .unwrap();
        editor.start_sharing([writer; 16]).unwrap();
        editor
            .execute(Command::Undo, editor.selection(), None)
            .unwrap();
        if redo {
            editor
                .execute(Command::Redo, editor.selection(), None)
                .unwrap();
        }
        editor.operations().to_vec()
    };
    let a = branch(1, true);
    let b = branch(2, false);
    let (patch, undo, redo, concurrent) = (&a[0], &a[1], &a[2], &b[1]);
    assert_eq!(patch, &b[0]);
    assert_eq!(undo.dependencies, concurrent.dependencies);
    assert_eq!(undo.id.sequence, concurrent.id.sequence);
    assert_ne!(undo.id.writer, concurrent.id.writer);

    let receive = |writer, retry| {
        let (mut editor, start) = empty_editor();
        editor.start_sharing([writer; 16]).unwrap();
        assert_eq!(editor.apply_remote(patch).unwrap(), Applied);
        let at = |offset| TextBlockPosition { offset, ..start };
        let range = BlockSpan::new(at(4), at(1));
        let tracked = editor.view().track_selection(range).unwrap();
        editor.set_selection(tracked).unwrap();
        let original = editor.snapshot().unwrap();
        let deliveries = if retry {
            assert!(matches!(
                editor.apply_remote(redo),
                Err(EditorError::SharedOperation(ApplyError::MissingDependency(id))) if id == undo.id
            ));
            assert_eq!(editor.operations(), std::slice::from_ref(patch));
            assert_eq!(editor.snapshot().unwrap(), original);
            [
                (concurrent, Applied, ""),
                (undo, Applied, ""),
                (undo, Duplicate, ""),
                (redo, Applied, body),
            ]
        } else {
            [
                (undo, Applied, ""),
                (redo, Applied, body),
                (concurrent, Applied, body),
                (redo, Duplicate, body),
            ]
        };
        for (op, expected, visible) in deliveries {
            assert_eq!(editor.apply_remote(op).unwrap(), expected);
            let doc = editor.document();
            assert_eq!(doc.text_content(start.block).as_deref(), Some(visible));
            editor.view().selection_positions().validate(doc).unwrap();
        }
        assert_eq!(editor.operations().len(), 4);
        assert_eq!(editor.view().selection_positions(), range);
        let final_state = editor.snapshot().unwrap();
        assert_eq!(final_state, original);
        erase_and_check_ids(&mut editor, tracked, patch.id, 1, 3);
        final_state
    };
    assert_eq!(receive(3, false), receive(4, true));
}
