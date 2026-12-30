use super::*;

#[test]
fn local_and_shared_edits_use_the_same_replica_document_update() {
    let mut local = empty_editor();
    let (mut author, mut reader) = shared_pair(document([paragraph([])]).unwrap());
    let commands: [fn() -> Command; 4] = [
        || Command::InsertText("旅".into()),
        || Command::Enter,
        || Command::Undo,
        || Command::Redo,
    ];

    for (index, command) in commands.into_iter().enumerate() {
        let local_selection = local.selection();
        let shared_selection = author.selection();

        let local_operations = local.execute(command(), local_selection, None).unwrap();
        let shared_operations = author.execute(command(), shared_selection, None).unwrap();
        let outcomes: Vec<_> = shared_operations
            .iter()
            .map(|operation| reader.apply_remote(operation).unwrap())
            .collect();

        assert!(!local_operations.is_empty(), "local command {index}");
        assert!(!shared_operations.is_empty(), "shared command {index}");
        assert!(
            outcomes
                .iter()
                .all(|outcome| *outcome == ApplyOutcome::Applied)
        );
        for (mode, editor, operations) in [
            ("local", &local, local.operations()),
            ("shared author", &author, author.operations()),
            ("shared reader", &reader, author.operations()),
        ] {
            let committed: Vec<_> = operations.iter().map(|operation| operation.id).collect();
            assert_eq!(
                editor.replica.document_updates, committed,
                "{mode}, command {index}"
            );
        }
    }
}

#[test]
fn remote_redo_restores_the_receivers_local_block_id() {
    let mut author = empty_editor();
    let mut peer = empty_editor();
    author.start_sharing([1; 16]).unwrap();
    peer.start_sharing([2; 16]).unwrap();
    author
        .execute(Command::Enter, author.selection(), None)
        .unwrap();
    receive(&mut peer, &author);
    let right = peer.document.blocks()[1];
    author
        .execute(Command::Undo, author.selection(), None)
        .unwrap();
    receive(&mut peer, &author);

    author
        .execute(Command::Redo, author.selection(), None)
        .unwrap();
    receive(&mut peer, &author);

    assert_eq!(peer.document.blocks()[1], right);
}

#[test]
fn undo_after_sharing_keeps_peer_append_and_redo_restores_original_text() {
    let mut alice = empty_editor();
    type_text(&mut alice, "猫", Some(Duration::ZERO));
    type_text(&mut alice, "🌱", Some(Duration::from_millis(100)));
    alice.start_sharing([1; 16]).unwrap();
    let mut bob = empty_editor();
    bob.start_sharing([2; 16]).unwrap();
    receive(&mut bob, &alice);
    type_text(&mut bob, "!", None);
    receive(&mut alice, &bob);

    alice
        .execute(Command::Undo, alice.selection(), None)
        .unwrap();
    receive(&mut bob, &alice);

    assert_eq!(
        tree(alice.document()),
        tree(&document([paragraph([text("!")])]).unwrap())
    );
    assert_eq!(tree(alice.document()), tree(bob.document()));

    alice
        .execute(Command::Redo, alice.selection(), None)
        .unwrap();
    receive(&mut bob, &alice);

    assert_eq!(
        tree(alice.document()),
        tree(&document([paragraph([text("猫🌱!")])]).unwrap())
    );
    assert_eq!(tree(alice.document()), tree(bob.document()));
}

#[test]
fn concurrent_heading_conversion_and_rich_text_edit_survive_exchange_and_undo() {
    let doc = document([paragraph([text("#")]), paragraph([strong([text("猫")])])]).unwrap();
    let at = block_position(doc.blocks()[0], 1);
    let mut alice = editor_at(doc, at);
    alice.start_sharing([1; 16]).unwrap();
    let mut bob = empty_editor();
    bob.start_sharing([2; 16]).unwrap();
    receive(&mut bob, &alice);
    let bold = bob.document().blocks()[1];
    bob.set_selection(
        bob.view()
            .track_selection(BlockSpan::caret(TextBlockPosition {
                affinity: Affinity::Upstream,
                ..block_position(bold, 1)
            }))
            .unwrap(),
    )
    .unwrap();

    type_text(&mut alice, " ", None);
    type_text(&mut bob, "犬", None);
    receive(&mut alice, &bob);
    receive(&mut bob, &alice);

    assert_eq!(tree(alice.document()), tree(bob.document()));
    assert_eq!(
        bob.document()
            .node(bob.document().blocks()[0])
            .unwrap()
            .kind(),
        &NodeKind::Heading(kind::Heading {
            level: HeadingLevel::H1
        })
    );
    let strong = bob.document().node(bold).unwrap().children()[0];
    assert_text(
        &bob,
        bob.document().node(strong).unwrap().children()[0],
        "猫犬",
    );

    alice
        .execute(Command::Undo, alice.selection(), None)
        .unwrap();
    receive(&mut bob, &alice);

    assert_eq!(tree(alice.document()), tree(bob.document()));
    assert_eq!(
        bob.document()
            .node(bob.document().blocks()[0])
            .unwrap()
            .kind(),
        &NodeKind::Paragraph(kind::Paragraph)
    );
    assert_text(
        &bob,
        bob.document().node(strong).unwrap().children()[0],
        "猫犬",
    );
}

#[test]
fn split_after_missing_seed_can_be_retried_and_replayed() {
    let mut alice = empty_editor();
    alice.start_sharing([1; 16]).unwrap();
    type_text(&mut alice, "ab", None);
    let middle = BlockSpan::caret(block_position(alice.document.blocks()[0], 1));
    alice
        .execute(
            Command::Enter,
            alice.view().track_selection(middle).unwrap(),
            None,
        )
        .unwrap();
    let mut bob = empty_editor();
    bob.start_sharing([2; 16]).unwrap();
    let split = &alice.operations()[1];

    let premature = bob.apply_remote(split);
    receive(&mut bob, &alice);
    let duplicate = bob.apply_remote(split).unwrap();

    assert!(matches!(
        premature,
        Err(EditorError::SharedOperation(
            crate::collaboration::ApplyError::MissingDependency(_)
        ))
    ));
    assert_eq!(duplicate, ApplyOutcome::Duplicate);
    assert_eq!(tree(alice.document()), tree(bob.document()));
    assert_eq!(bob.document().blocks().len(), 2);
}
#[test]
fn concurrent_sibling_insertions_remain_separate_after_selective_undo() {
    let mut alice = empty_editor();
    let mut bob = empty_editor();
    alice.start_sharing([1; 16]).unwrap();
    bob.start_sharing([2; 16]).unwrap();
    alice
        .execute(Command::Enter, alice.selection(), None)
        .unwrap();
    bob.execute(Command::Enter, bob.selection(), None).unwrap();
    type_text(&mut alice, "A", None);
    type_text(&mut bob, "B", None);

    receive(&mut alice, &bob);
    receive(&mut bob, &alice);

    assert_eq!(tree(alice.document()), tree(bob.document()));
    assert_eq!(alice.document().blocks().len(), 3);

    alice
        .execute(Command::Undo, alice.selection(), None)
        .unwrap();
    alice
        .execute(Command::Undo, alice.selection(), None)
        .unwrap();
    receive(&mut bob, &alice);

    assert_eq!(tree(alice.document()), tree(bob.document()));
    assert_eq!(
        tree(bob.document()),
        tree(&document([paragraph([]), paragraph([text("B")])]).unwrap())
    );
}

#[test]
fn rich_text_deletion_at_a_repeated_scalar_preserves_the_concurrent_insertion_site() {
    let doc = document([text_block(
        kind::Heading {
            level: HeadingLevel::H2,
        },
        [text("aaa")],
    )])
    .unwrap();
    let at = block_position(doc.blocks()[0], 0);
    let mut alice = editor_at(doc, at);
    let mut bob = empty_editor();
    alice.start_sharing([1; 16]).unwrap();
    bob.start_sharing([2; 16]).unwrap();
    receive(&mut bob, &alice);
    let right = block_position(bob.document().blocks()[0], 2);
    bob.set_selection(bob.view().track_selection(BlockSpan::caret(right)).unwrap())
        .unwrap();

    alice
        .execute(Command::Delete, alice.selection(), None)
        .unwrap();
    type_text(&mut bob, "猫", None);
    receive(&mut alice, &bob);
    receive(&mut bob, &alice);

    assert_eq!(tree(alice.document()), tree(bob.document()));
    let heading = bob.document().blocks()[0];
    assert_text(
        &bob,
        bob.document().node(heading).unwrap().children()[0],
        "a猫a",
    );
}
#[test]
fn hidden_first_leaf_keeps_its_identity_across_remote_redo() {
    let (mut alice, mut bob) = shared_pair(document([paragraph([])]).unwrap());
    type_text(&mut alice, "猫", None);
    let root = alice.document().blocks()[0];
    let original = alice.document().node(root).unwrap().children()[0];
    alice
        .execute(Command::Undo, alice.selection(), None)
        .unwrap();

    // Both updates reach Bob while the original paragraph is hidden.
    let paragraph = bob.document().blocks()[0];
    let target = bob.selection();
    let heading = kind::Heading {
        level: HeadingLevel::H1,
    };
    let fragment = document([text_block(heading, [text("Title")])]).unwrap();
    bob.execute(Command::Paste { target, fragment }, target, None)
        .unwrap();
    receive(&mut bob, &alice);
    assert!(bob.document().node(paragraph).is_none());
    bob.execute(Command::Undo, bob.selection(), None).unwrap();
    type_text(&mut bob, "犬", None);
    receive(&mut alice, &bob);
    let other = alice.document().node(root).unwrap().children()[0];
    assert_ne!(original, other);
    assert!(alice.document().node(original).is_none());

    alice
        .execute(Command::Redo, alice.selection(), None)
        .unwrap();
    receive(&mut bob, &alice);
    assert_text(&alice, original, "猫");
    assert_text(&alice, other, "犬");
    assert_eq!(tree(alice.document()), tree(bob.document()));
}

#[cfg(feature = "collaboration")]
#[test]
fn rejected_replay_restores_receipts_selection_and_open_undo_group() {
    use crate::collaboration::{execute, open_session, receive_batch};
    use deltalith_protocol::TargetId;
    let target = TargetId([4; 16]);
    let mut writer = open_session(empty_editor(), target);
    let mut reader = open_session(empty_editor(), target);
    type_text(&mut reader.replica, "a", Some(Duration::ZERO));
    let before = reader.replica.snapshot();
    let subscription = reader.subscribe();
    let mut deltas = Vec::new();
    for command in [Command::Enter, Command::InsertText("x".into())] {
        let cursor = writer.replica.selection();
        deltas.extend(
            execute(&mut writer, command, cursor, None)
                .unwrap()
                .outgoing,
        );
    }
    let mut broken = deltas.clone();
    broken[1].payload.truncate(2);
    let cursor = reader.replica.selection();

    let rejected = receive_batch(&mut reader, broken, cursor);
    let after = reader.replica.snapshot();
    let receipts = reader.subscribe();
    type_text(&mut reader.replica, "b", Some(Duration::from_millis(50)));
    reader
        .replica
        .execute(Command::Undo, reader.replica.selection(), None)
        .unwrap();
    let undone = reader.replica.view_bytes();
    let cursor = reader.replica.selection();
    let applied = receive_batch(&mut reader, deltas, cursor).unwrap();

    assert!(rejected.is_err());
    assert_eq!(after, before);
    assert_eq!(receipts, subscription);
    assert_eq!(undone, empty_editor().view_bytes());
    assert_eq!(applied, 2);
}
