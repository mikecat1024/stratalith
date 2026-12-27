use super::*;

#[test]
fn saved_command_target_resolves_in_the_paragraph_created_by_a_peer() {
    let (mut alice, mut bob) = shared_pair(document([paragraph([text("abcd")])]).unwrap());
    let left = bob.document().blocks()[0];
    let saved = bob
        .view()
        .track_selection(BlockSpan::new(
            block_position(left, 4),
            block_position(left, 3),
        ))
        .unwrap();
    let before = bob.view().resolve_selection(saved).unwrap().focus();
    let command = Command::ReplaceRange {
        target: saved,
        text: "X".into(),
    };
    let split = alice
        .view()
        .track_selection(BlockSpan::caret(block_position(
            alice.document().blocks()[0],
            2,
        )))
        .unwrap();

    alice.execute(Command::Enter, split, None).unwrap();
    receive(&mut bob, &alice);
    let right = bob.document().blocks()[1];
    let view = bob.view();
    let span = view.resolve_selection(saved).unwrap();
    let [start, end] = span.ordered_endpoints(bob.document()).unwrap();
    let fragment = bob.document().extract(span).unwrap();
    let focus = span.focus();
    bob.execute(command, bob.selection(), None).unwrap();

    assert_eq!(before, block_position(left, 3));
    assert_eq!(
        (start, end),
        (block_position(right, 1), block_position(right, 2))
    );
    assert_eq!(focus, start);
    assert_eq!(
        fragment.text_content(fragment.blocks()[0]).as_deref(),
        Some("d")
    );
    assert_eq!(
        tree(bob.document()),
        tree(&document([paragraph([text("ab")]), paragraph([text("cX")])]).unwrap())
    );
}

#[test]
fn typing_at_a_remote_caret_follows_its_character_into_the_split_paragraph() {
    let (mut alice, mut bob) = shared_pair(document([paragraph([text("abcd")])]).unwrap());
    let caret = BlockSpan::caret(block_position(bob.document().blocks()[0], 3));
    bob.set_selection(bob.view().track_selection(caret).unwrap())
        .unwrap();
    let cut = BlockSpan::caret(block_position(alice.document().blocks()[0], 2));

    alice
        .execute(
            Command::Enter,
            alice.view().track_selection(cut).unwrap(),
            None,
        )
        .unwrap();
    receive(&mut bob, &alice);
    type_text(&mut bob, "X", None);
    receive(&mut alice, &bob);

    assert_eq!(
        tree(bob.document()),
        tree(&document([paragraph([text("ab")]), paragraph([text("cXd")])]).unwrap())
    );
    assert_eq!(tree(alice.document()), tree(bob.document()));
}

#[test]
fn backward_selection_follows_a_remote_split_and_its_undo_and_redo() {
    let (mut alice, mut bob) =
        shared_pair(document([paragraph([strong([text("猫🐈🐈犬")])])]).unwrap());
    let left = bob.document().blocks()[0];
    let before = BlockSpan::new(
        TextBlockPosition {
            affinity: Affinity::Upstream,
            ..block_position(left, 3)
        },
        block_position(left, 1),
    );
    bob.set_selection(bob.view().track_selection(before).unwrap())
        .unwrap();
    let cut = BlockSpan::caret(block_position(alice.document().blocks()[0], 2));

    alice
        .execute(
            Command::Enter,
            alice.view().track_selection(cut).unwrap(),
            None,
        )
        .unwrap();
    receive(&mut bob, &alice);
    let split = bob.view().selection_positions();
    let split_block = bob.document().blocks()[1];
    alice
        .execute(Command::Undo, alice.selection(), None)
        .unwrap();
    receive(&mut bob, &alice);
    let restored = bob.view().selection_positions();
    alice
        .execute(Command::Redo, alice.selection(), None)
        .unwrap();
    receive(&mut bob, &alice);

    assert_eq!(
        split,
        BlockSpan::new(
            TextBlockPosition {
                block: split_block,
                offset: 1,
                ..before.anchor()
            },
            before.focus()
        )
    );
    assert_eq!(restored, before);
    assert_eq!(
        bob.view().selection_positions(),
        BlockSpan::new(
            TextBlockPosition {
                block: bob.document().blocks()[1],
                offset: 1,
                ..before.anchor()
            },
            before.focus()
        )
    );
}

#[test]
fn caret_set_on_the_split_copy_follows_undo_to_the_original_character() {
    let (mut alice, mut bob) = shared_pair(document([paragraph([text("abcd")])]).unwrap());
    let cut = BlockSpan::caret(block_position(alice.document().blocks()[0], 2));
    alice
        .execute(
            Command::Enter,
            alice.view().track_selection(cut).unwrap(),
            None,
        )
        .unwrap();
    receive(&mut bob, &alice);
    bob.set_selection(
        bob.view()
            .track_selection(BlockSpan::caret(block_position(
                bob.document().blocks()[1],
                1,
            )))
            .unwrap(),
    )
    .unwrap();

    alice
        .execute(Command::Undo, alice.selection(), None)
        .unwrap();
    receive(&mut bob, &alice);

    assert_eq!(
        bob.view().selection_positions(),
        BlockSpan::caret(block_position(bob.document().blocks()[0], 3))
    );
}

#[test]
fn join_maps_the_start_of_a_removed_leaf_to_the_join_boundary() {
    let (mut alice, mut bob) =
        shared_pair(document([paragraph([text("aa")]), paragraph([text("aa")])]).unwrap());
    let right = TextBlockPosition {
        affinity: Affinity::Upstream,
        ..block_position(bob.document().blocks()[1], 0)
    };
    bob.set_selection(bob.view().track_selection(BlockSpan::caret(right)).unwrap())
        .unwrap();
    let end = BlockSpan::caret(block_position(alice.document().blocks()[0], 2));

    alice
        .execute(
            Command::Delete,
            alice.view().track_selection(end).unwrap(),
            None,
        )
        .unwrap();
    receive(&mut bob, &alice);

    assert_eq!(
        bob.view().selection_positions(),
        BlockSpan::caret(TextBlockPosition {
            block: bob.document().blocks()[0],
            offset: 2,
            ..right
        })
    );
}
#[test]
fn join_of_equal_text_tracks_the_surviving_copy_across_a_replaced_range() {
    let (mut alice, mut bob) =
        shared_pair(document([paragraph([text("aaaa")]), paragraph([text("aa")])]).unwrap());
    bob.set_selection(
        bob.view()
            .track_selection(BlockSpan::caret(block_position(
                bob.document().blocks()[1],
                1,
            )))
            .unwrap(),
    )
    .unwrap();
    let target = BlockSpan::new(
        block_position(alice.document().blocks()[0], 2),
        block_position(alice.document().blocks()[1], 0),
    );

    alice
        .execute(
            Command::Delete,
            alice.view().track_selection(target).unwrap(),
            None,
        )
        .unwrap();
    receive(&mut bob, &alice);

    assert_eq!(
        tree(bob.document()),
        tree(&document([paragraph([text("aaaa")])]).unwrap())
    );
    assert_eq!(
        bob.view().selection_positions(),
        BlockSpan::caret(block_position(bob.document().blocks()[0], 3))
    );
}

#[test]
fn undo_restores_the_saved_character_after_a_peer_split() {
    let (mut alice, mut bob) =
        shared_pair(document([paragraph([text("abcd")]), paragraph([])]).unwrap());
    let before = BlockSpan::caret(block_position(bob.document().blocks()[0], 3));
    let target = BlockSpan::caret(block_position(bob.document().blocks()[1], 0));
    bob.execute(
        Command::ReplaceRange {
            target: bob.view().track_selection(target).unwrap(),
            text: "X".into(),
        },
        bob.view().track_selection(before).unwrap(),
        None,
    )
    .unwrap();
    receive(&mut alice, &bob);
    let cut = BlockSpan::caret(block_position(alice.document().blocks()[0], 2));
    alice
        .execute(
            Command::Enter,
            alice.view().track_selection(cut).unwrap(),
            None,
        )
        .unwrap();
    receive(&mut bob, &alice);

    bob.execute(Command::Undo, bob.selection(), None).unwrap();

    assert_eq!(
        tree(bob.document()),
        tree(
            &document([
                paragraph([text("ab")]),
                paragraph([text("cd")]),
                paragraph([])
            ])
            .unwrap()
        )
    );
    assert_eq!(
        bob.view().selection_positions(),
        BlockSpan::caret(block_position(bob.document().blocks()[1], 1))
    );
}

#[test]
fn hard_break_boundary_moves_with_the_inline_node() {
    use crate::builder::inline;
    let (mut alice, mut bob) = shared_pair(
        document([paragraph([
            text("ab"),
            inline(kind::HardBreak, []),
            text("cd"),
        ])])
        .unwrap(),
    );
    bob.set_selection(
        bob.view()
            .track_selection(BlockSpan::caret(block_position(
                bob.document().blocks()[0],
                2,
            )))
            .unwrap(),
    )
    .unwrap();
    let cut = BlockSpan::caret(block_position(alice.document().blocks()[0], 1));

    alice
        .execute(
            Command::Enter,
            alice.view().track_selection(cut).unwrap(),
            None,
        )
        .unwrap();
    receive(&mut bob, &alice);

    assert_eq!(
        bob.view().selection_positions(),
        BlockSpan::caret(block_position(bob.document().blocks()[1], 1))
    );
}

#[test]
fn empty_paragraph_boundaries_keep_both_affinities_as_text_arrives() {
    let (mut alice, mut bob) = shared_pair(document([paragraph([])]).unwrap());
    let start = block_position(bob.document().blocks()[0], 0);
    let before = TextBlockPosition {
        affinity: Affinity::Upstream,
        ..start
    };
    bob.set_selection(
        bob.view()
            .track_selection(BlockSpan::new(start, before))
            .unwrap(),
    )
    .unwrap();

    type_text(&mut alice, "🌱", None);
    receive(&mut bob, &alice);

    assert_eq!(
        bob.view().selection_positions(),
        BlockSpan::new(TextBlockPosition { offset: 1, ..start }, before)
    );
}
