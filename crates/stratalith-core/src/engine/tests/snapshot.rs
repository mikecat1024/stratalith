use super::*;

#[test]
fn preview_crosses_page_boundaries_without_touching_the_open_document() {
    let mut editor = empty_editor();
    for _ in 0..540 {
        type_text(&mut editor, "猫", None);
    }
    let editor = EditorEngine::from_snapshot(&editor.snapshot()).unwrap();
    let saved = editor.snapshot();

    for count in [0, 1, 255, 256, 257, 511, 512, 513, 540] {
        let earlier = editor.document_at(count).unwrap();

        assert_eq!(
            earlier.text_content(earlier.blocks()[0]).unwrap(),
            "猫".repeat(count)
        );
    }
    assert!(editor.document_at(541).is_err());
    assert_eq!(editor.replica.log.decoded_pages(), 0);
    assert_eq!(editor.snapshot(), saved);
}

#[test]
fn preview_includes_remote_edits_and_undo_without_consuming_redo() {
    let mut editor = empty_editor();
    let mut peer = empty_editor();
    type_text(&mut peer, "first", None);
    receive(&mut editor, &peer);
    let before = editor.operation_count();
    let initial = editor.document().clone();
    editor
        .execute(Command::Enter, editor.selection(), None)
        .unwrap();
    let split = editor.operation_count();
    let separated = editor.document().clone();
    editor
        .execute(Command::Undo, editor.selection(), None)
        .unwrap();

    let first = editor.document_at(before).unwrap();
    let second = editor.document_at(split).unwrap();
    let undone = editor.document_at(editor.operation_count()).unwrap();

    assert_eq!(tree(&first), tree(&initial));
    assert_eq!(tree(&second), tree(&separated));
    assert_eq!(tree(&undone), tree(&initial));
    editor
        .execute(Command::Redo, editor.selection(), None)
        .unwrap();
    assert_eq!(tree(editor.document()), tree(&separated));
}

#[test]
fn deep_snapshot_reopens_with_its_selection() {
    let mut doc = Document::new();
    let mut parent = None;
    let mut ids = doc.unissued_node_ids();
    let kinds = std::iter::repeat_n(NodeKind::from(kind::BlockQuote), 512)
        .chain([kind::Paragraph.into(), kind::Text("底🌱".into()).into()]);
    let edits = kinds.map(|kind| {
        let id = ids.next().unwrap();
        let edit = Edit::InsertNode {
            id,
            parent,
            index: 0,
            kind,
        };
        parent = Some(id);
        edit
    });
    Transaction::new(edits).apply(&mut doc, None).unwrap();
    let block = doc.walk().nth(512).unwrap().id();
    let editor = editor_at(doc, block_position(block, 1));
    let bytes = editor.snapshot();

    let restored = EditorEngine::from_snapshot(&bytes).unwrap();

    assert_eq!(tree(restored.document()), tree(editor.document()));
    assert_eq!(restored.view().selection_positions().focus().offset, 1);
    assert_eq!(restored.snapshot(), bytes);
}

#[test]
fn truncated_snapshot_is_rejected() {
    let bytes = empty_editor().snapshot();

    let result = EditorEngine::from_snapshot(&bytes[..bytes.len() - 1]);

    assert!(result.is_err());
}

#[test]
fn reopened_log_preserves_old_ids_and_forks_under_a_fresh_writer() {
    let mut original = empty_editor();
    type_text(&mut original, "first", None);
    type_text(&mut original, "removed", None);
    original
        .execute(Command::Undo, original.selection(), None)
        .unwrap();
    let mut reopened = EditorEngine::from_snapshot(&original.snapshot()).unwrap();

    let prefix = original.operations().len();

    type_text(&mut reopened, "!", None);
    type_text(&mut original, "?", None);
    receive(&mut original, &reopened);
    receive(&mut reopened, &original);

    assert_eq!(
        reopened.operations()[..prefix],
        original.operations()[..prefix]
    );
    assert_ne!(
        reopened.operations()[prefix].id.writer,
        original.operations()[prefix].id.writer
    );
    assert_eq!(tree(reopened.document()), tree(original.document()));
}

#[test]
fn reopened_log_accepts_only_missing_peer_edits() {
    let mut local = empty_editor();
    type_text(&mut local, "旅", None);
    local.start_sharing([1; 16]).unwrap();
    let mut peer = empty_editor();
    peer.start_sharing([2; 16]).unwrap();
    receive(&mut peer, &local);
    type_text(&mut peer, "🌱", None);
    receive(&mut local, &peer);
    let saved = local.snapshot();
    type_text(&mut peer, "!", None);

    let mut reopened = EditorEngine::from_snapshot(&saved).unwrap();
    reopened.start_sharing([3; 16]).unwrap();
    receive(&mut reopened, &peer);

    assert_eq!(reopened.operations(), peer.operations());
    assert_eq!(tree(reopened.document()), tree(peer.document()));
}

#[test]
fn legacy_draft_migrates_to_a_replayable_log() {
    let mut editor = empty_editor();
    type_text(&mut editor, "旧", None);
    let legacy = editor.view_bytes();

    let imported = EditorEngine::from_snapshot(&legacy).unwrap();
    let reopened = EditorEngine::from_snapshot(&imported.snapshot()).unwrap();

    assert_eq!(reopened.view_bytes(), legacy);
    assert_eq!(reopened.operations(), imported.operations());
}

#[test]
fn truncated_last_operation_is_rejected() {
    let mut editor = empty_editor();
    type_text(&mut editor, "partial", None);
    let mut bytes = editor.snapshot();
    bytes.pop();

    let result = EditorEngine::from_snapshot(&bytes);

    assert!(result.is_err());
}

#[test]
fn grouped_typing_survives_incremental_save_undo_and_redo() {
    let mut editor = empty_editor();
    type_text(&mut editor, "猫", Some(Duration::ZERO));
    let mut saved = editor.snapshot();
    let count = editor.operations().len();
    type_text(&mut editor, "🌱", Some(Duration::from_millis(100)));
    let update = editor.snapshot_since(count).unwrap();
    saved[..28].copy_from_slice(&update[..28]);
    saved.extend(&update[28..]);

    let mut reopened = EditorEngine::from_snapshot(&saved).unwrap();
    let updates = reopened.replica.document_updates.clone();
    reopened
        .execute(Command::Undo, reopened.selection(), None)
        .unwrap();
    let mut undone = EditorEngine::from_snapshot(&reopened.snapshot()).unwrap();
    undone
        .execute(Command::Redo, undone.selection(), None)
        .unwrap();
    let restored = EditorEngine::from_snapshot(&undone.snapshot()).unwrap();

    assert_eq!(updates, [editor.operations()[count].id]);
    assert_eq!(reopened.view_bytes(), empty_editor().view_bytes());
    assert_eq!(restored.view_bytes(), editor.view_bytes());
}

#[test]
fn undo_after_reopening_leaves_peer_edits_intact() {
    let (mut local, mut peer) = shared_pair(document([paragraph([])]).unwrap());
    type_text(&mut local, "A", None);
    type_text(&mut peer, "B", None);
    receive(&mut local, &peer);
    let mut reopened = EditorEngine::from_snapshot(&local.snapshot()).unwrap();

    reopened
        .execute(Command::Undo, reopened.selection(), None)
        .unwrap();
    let history_exhausted = reopened
        .execute(Command::Undo, reopened.selection(), None)
        .unwrap()
        .is_empty();
    let expected = peer.document().clone();
    receive(&mut peer, &reopened);

    assert!(history_exhausted);
    assert_eq!(tree(reopened.document()), tree(&expected));
    assert_eq!(tree(peer.document()), tree(&expected));
}

#[test]
fn legacy_operations_reopen_without_inventing_local_history() {
    let mut editor = empty_editor();
    type_text(&mut editor, &"draft".repeat(500), None);
    let mut legacy = editor.snapshot()[..28].to_vec();
    legacy[3] = 1;
    for op in editor.operations() {
        let bytes = op.to_bytes();
        legacy.extend(u32::try_from(bytes.len()).unwrap().to_le_bytes());
        legacy.extend(bytes);
    }

    let mut restored = EditorEngine::from_snapshot(&legacy).unwrap();
    let no_history = restored
        .execute(Command::Undo, restored.selection(), None)
        .unwrap()
        .is_empty();
    let compressed = restored.snapshot();
    let migrated = EditorEngine::from_snapshot(&compressed).unwrap();

    assert!(no_history);
    assert!(compressed.len() < legacy.len());
    assert_eq!(migrated.operations(), editor.operations());
    assert_eq!(migrated.view_bytes(), editor.view_bytes());
}

#[test]
fn version_three_migrates_with_undo_and_redo() {
    let mut editor = empty_editor();
    type_text(&mut editor, "one", None);
    type_text(&mut editor, "🌱", None);
    editor
        .execute(Command::Undo, editor.selection(), None)
        .unwrap();
    let mut bytes = editor.snapshot()[..28].to_vec();
    bytes[3] = 3;
    editor.write_archive(&mut bytes, None).unwrap();

    let migrated = EditorEngine::from_snapshot(&bytes).unwrap();
    let mut restored = EditorEngine::from_snapshot(&migrated.snapshot()).unwrap();
    restored
        .execute(Command::Redo, restored.selection(), None)
        .unwrap();

    assert_eq!(migrated.operations(), editor.operations());
    assert_eq!(migrated.view_bytes(), editor.view_bytes());
    assert_eq!(
        restored
            .document()
            .text_content(restored.document.blocks()[0])
            .unwrap(),
        "one🌱"
    );
}

#[test]
fn compressed_appends_preserve_wire_bytes_across_a_fork_and_delete() {
    let mut editor = empty_editor();
    for ch in "a🌱日".chars().cycle().take(520) {
        type_text(&mut editor, &ch.to_string(), None);
    }
    let saved = editor.snapshot();
    let mut peer = EditorEngine::from_snapshot(&saved).unwrap();
    type_text(&mut peer, "peer", None);

    let mut reopened = EditorEngine::from_snapshot(&saved).unwrap();
    reopened
        .execute(Command::Backspace, reopened.selection(), None)
        .unwrap();
    receive(&mut reopened, &peer);
    receive(&mut peer, &reopened);
    let restored = EditorEngine::from_snapshot(&reopened.snapshot()).unwrap();

    assert_eq!(editor.operations(), &restored.operations()[..520]);
    assert_eq!(tree(restored.document()), tree(peer.document()));
    assert_eq!(restored.view_bytes(), reopened.view_bytes());
}

fn version_two(editor: &EditorEngine) -> Vec<u8> {
    let mut bytes = editor.snapshot()[..28].to_vec();
    bytes[3] = 2;
    for op in editor.operations() {
        let frame = super::super::snapshot::encode_record(op, editor.journal.get(&op.id));
        bytes.extend((frame.len() as u32).to_le_bytes());
        bytes.extend(frame);
    }
    bytes
}

#[test]
fn version_two_migration_keeps_split_runs_hidden_text_and_selection() {
    let mut editor = empty_editor();
    type_text(&mut editor, "a🌱bc", None);
    let block = editor.document.blocks()[0];
    let span = BlockSpan::new(block_position(block, 3), block_position(block, 1));
    let range = editor.view().track_selection(span).unwrap();
    editor
        .execute(Command::InsertText("猫".into()), range, None)
        .unwrap();
    let old = version_two(&editor);

    let migrated = EditorEngine::from_snapshot(&old).unwrap();
    let mut restored = EditorEngine::from_snapshot(&migrated.snapshot()).unwrap();
    let updates = restored.replica.document_updates.len();
    restored
        .execute(Command::Undo, restored.selection(), None)
        .unwrap();
    let again = EditorEngine::from_snapshot(&restored.snapshot()).unwrap();
    let selection = again.view().selection_positions();

    assert_eq!(updates, 0);
    assert_eq!(
        again
            .document()
            .text_content(again.document.blocks()[0])
            .as_deref(),
        Some("a🌱bc")
    );
    assert_eq!(selection.anchor().offset, 3);
    assert_eq!(selection.focus().offset, 1);
}

#[cfg(feature = "collaboration")]
#[test]
fn concurrent_saves_retain_both_undo_stacks_and_one_common_prefix() {
    let mut a = empty_editor();
    type_text(&mut a, "base", None);
    let mut b = EditorEngine::from_snapshot(&a.snapshot()).unwrap();
    type_text(&mut a, "A", None);
    type_text(&mut b, "B", None);
    let saved = b.merge_local_snapshot(&a.snapshot()).unwrap();
    type_text(&mut b, "C", None);

    let merged = b.merge_local_snapshot(&saved).unwrap();
    let mut reopened = EditorEngine::from_snapshot(&merged).unwrap();
    let mut contents = Vec::new();
    for _ in 0..4 {
        reopened
            .execute(Command::Undo, reopened.selection(), None)
            .unwrap();
        contents.push(
            reopened
                .document()
                .text_content(reopened.document.blocks()[0])
                .unwrap(),
        );
    }

    assert_eq!(contents[1..], ["baseA", "base", ""]);
    assert_eq!(reopened.history.applied(), 0);
}

#[test]
#[ignore = "release-mode checkpoint measurement"]
fn measure_checkpoint_restore() {
    use std::time::Instant;
    let mut editor = empty_editor();
    type_text(&mut editor, &"x".repeat(100_000), None);
    for i in 0..2000 {
        type_text(&mut editor, "a", Some(Duration::from_millis(i * 50)));
    }
    let old = version_two(&editor);
    let checkpoint = editor.snapshot();

    for bytes in [&old, &checkpoint] {
        let start = Instant::now();

        let restored = EditorEngine::from_snapshot(bytes).unwrap();
        let elapsed = start.elapsed();

        eprintln!(
            "v{} {} bytes, {:?}, {} updates",
            bytes[3],
            bytes.len(),
            elapsed,
            restored.replica.document_updates.len()
        );
        assert_eq!(restored.view_bytes(), editor.view_bytes());
        assert_eq!(restored.operations(), editor.operations());
    }
}

#[cfg(feature = "collaboration")]
#[test]
fn merging_an_older_save_does_not_revive_a_discarded_redo_branch() {
    let mut a = empty_editor();
    type_text(&mut a, "old", None);
    let old = a.snapshot();
    a.execute(Command::Undo, a.selection(), None).unwrap();
    type_text(&mut a, "new", None);

    let saved = a.merge_local_snapshot(&old).unwrap();
    let mut reopened = EditorEngine::from_snapshot(&saved).unwrap();
    let redo = reopened
        .execute(Command::Redo, reopened.selection(), None)
        .unwrap();

    assert!(redo.is_empty());
}

#[test]
fn repeated_reopens_keep_a_constant_dependency_size() {
    let mut editor = empty_editor();
    type_text(&mut editor, "a", None);
    let mut sizes = Vec::new();

    for _ in 0..64 {
        editor = EditorEngine::from_snapshot(&editor.snapshot()).unwrap();
        type_text(&mut editor, "a", None);
        sizes.push(editor.operations().last().unwrap().to_bytes().len());
    }

    assert!(sizes.iter().all(|size| *size == sizes[0]));
    assert_eq!(editor.operations().len(), 65);
}

#[cfg(feature = "collaboration")]
#[test]
fn a_branched_checkpoint_shares_the_prefix_and_accepts_local_undo_frames() {
    let mut a = empty_editor();
    type_text(&mut a, &"本".repeat(8192), None);
    let mut b = EditorEngine::from_snapshot(&a.snapshot()).unwrap();
    type_text(&mut a, "A", None);
    type_text(&mut b, "B", None);
    let mut saved = b.merge_local_snapshot(&a.snapshot()).unwrap();
    let size = saved.len();
    let count = b.operations().len();

    b.execute(Command::Undo, b.selection(), None).unwrap();
    let suffix = b.snapshot_since(count).unwrap();
    saved[4..28].copy_from_slice(&suffix[4..28]);
    saved.extend(&suffix[28..]);
    let mut joined = EditorEngine::from_snapshot(&saved).unwrap();
    let content = joined
        .document()
        .text_content(joined.document.blocks()[0])
        .unwrap();
    joined
        .execute(Command::Redo, joined.selection(), None)
        .unwrap();
    let reopened = EditorEngine::from_snapshot(&joined.snapshot()).unwrap();

    assert!(size < a.snapshot().len() + 512);
    assert_eq!(content, format!("{}A", "本".repeat(8192)));
    assert_eq!(reopened.operations().len(), 5);
    assert_eq!(
        reopened
            .document()
            .text_content(reopened.document.blocks()[0])
            .unwrap()
            .chars()
            .count(),
        8194
    );
}

#[cfg(feature = "collaboration")]
#[test]
fn opening_a_session_and_typing_leave_unrequested_pages_compressed() {
    use crate::collaboration::open_session;
    use deltalith_protocol::TargetId;
    let mut editor = empty_editor();
    for i in 0..768 {
        type_text(&mut editor, "あ", Some(Duration::from_millis(i)));
    }
    let saved = editor.snapshot();
    let restored = EditorEngine::from_snapshot(&saved).unwrap();

    let mut session = open_session(restored, TargetId([4; 16]));
    let _receipts = session.subscribe();
    type_text(&mut session.replica, "い", None);
    let before = session.replica.replica.log.decoded_pages();
    let requested = session.replica.operation_at(300).unwrap().to_bytes();
    let after = session.replica.replica.log.decoded_pages();

    assert_eq!(before, 0);
    assert_eq!(after, 1);
    assert_eq!(requested, editor.operation_at(300).unwrap().to_bytes());
}

#[cfg(feature = "collaboration")]
#[test]
#[ignore = "release-mode storage and restore benchmark"]
fn million_operation_checkpoint() {
    measure_million(false);
    measure_million(true);
}

#[cfg(feature = "collaboration")]
fn measure_million(varied: bool) {
    use crate::collaboration::{archive, open_session};
    use deltalith_protocol::TargetId;
    use std::time::Instant;
    const N: usize = 1_000_000;
    // Contrast a highly repetitive sample with a low-repetition CJK workload.
    let alphabet: Vec<_> = if varied {
        let mut state = 123456789u32;
        (0..N)
            .map(|_| {
                state = state.wrapping_mul(1664525).wrapping_add(1013904223);
                char::from_u32(0x4e00 + (state >> 18)).unwrap()
            })
            .collect()
    } else {
        "今日は天気が良いので、近くの公園へ散歩に行きました。"
            .chars()
            .collect()
    };
    let mut editor = empty_editor();
    editor.start_sharing(*b"TestSession-7429").unwrap();
    let before = editor.selection();
    type_text(&mut editor, "今", None);
    let first = editor.operation_at(0).unwrap().clone();
    // Generate a causal log directly. Building one million intermediate
    // rendered documents would measure layout and typing instead of restore.
    let mut saved = editor.snapshot()[..28].to_vec();
    saved[8..12].copy_from_slice(&(N as u32).to_le_bytes());
    saved[16..20].copy_from_slice(&(N as u32).to_le_bytes());
    saved[24..28].copy_from_slice(&(N as u32).to_le_bytes());
    saved.extend((N as u32).to_le_bytes());
    let make = |i: usize| {
        if i == 0 {
            return first.clone();
        }
        DocumentOperation::append_scalar(
            OperationId {
                sequence: i as u64 + 1,
                ..first.id
            },
            alphabet[i % alphabet.len()],
        )
    };
    let start = Instant::now();
    for offset in (0..N).step_by(archive::WIDTH) {
        let rows: Vec<_> = (offset..N.min(offset + archive::WIDTH)).map(make).collect();
        let encoded = archive::encode_operations(&rows);
        saved.extend((encoded.len() as u32).to_le_bytes());
        saved.extend(encoded);
    }
    saved.extend(1u32.to_le_bytes());
    saved.push(0);
    saved.extend([0; 8]);
    let mut source = EditorEngine::from_snapshot(&saved).unwrap();
    source.history.record(EditGroup {
        rows: GroupRows(std::iter::once(0..N).collect()),
        before,
        after: source.selection(),
        last_typing_at: None,
        list_split_depth: None,
    });
    let build = start.elapsed();
    let start = Instant::now();
    let checkpoint = source.snapshot();
    let save = start.elapsed();
    drop(source);

    let start = Instant::now();
    let restored = EditorEngine::from_snapshot(&checkpoint).unwrap();
    let restore = start.elapsed();
    let start = Instant::now();
    let session = open_session(restored, TargetId([7; 16]));
    let _subscribe = session.subscribe();
    let subscribe = start.elapsed();
    let restored = &session.replica;
    let loaded = restored.replica.log.decoded_pages();
    let start = Instant::now();
    let sample = restored.operation_at(512_345).unwrap();
    let lookup = start.elapsed();

    eprintln!(
        "varied={varied} operations={N} bytes={} fixture={build:?} save={save:?} restore={restore:?} subscribe={subscribe:?} lookup={lookup:?} loaded={loaded}",
        checkpoint.len()
    );
    assert_eq!(restored.operation_count(), N);
    assert_eq!(restored.history.applied(), 1);
    assert_eq!(restored.view().selection_positions().focus().offset, N);
    assert_eq!(loaded, 0);
    assert_eq!(*sample, make(512_345));
    assert_eq!(restored.replica.log.decoded_pages(), 1);
    assert_eq!(restored.snapshot(), checkpoint);
    if !varied {
        check_shared_prefix(&checkpoint, 1);
    }
}

#[cfg(feature = "collaboration")]
#[test]
fn merging_forks_retains_immutable_undo_pages_and_each_new_edit() {
    let mut base = empty_editor();
    for _ in 0..777 {
        type_text(&mut base, "あ", None);
    }
    let saved = base.snapshot();

    check_shared_prefix(&saved, 777);
}

#[cfg(feature = "collaboration")]
fn check_shared_prefix(saved: &[u8], groups: usize) {
    let mut left = EditorEngine::from_snapshot(saved).unwrap();
    let mut right = EditorEngine::from_snapshot(saved).unwrap();
    let original = left.view_bytes();
    type_text(&mut left, "左", None);
    type_text(&mut right, "右", None);
    let branch = right.snapshot();

    let combined = left.merge_local_snapshot(&branch).unwrap();
    let loaded = left.replica.log.decoded_pages();
    let mut restored = EditorEngine::from_snapshot(&combined).unwrap();
    let length = restored.operation_count();
    for _ in 0..2 {
        restored
            .execute(Command::Undo, restored.selection(), None)
            .unwrap();
    }

    eprintln!(
        "fork operations={length} common_groups={groups} extra_bytes={}",
        combined.len() as i64 - branch.len() as i64
    );
    assert_eq!(loaded, 0);
    assert!(combined.len() < branch.len() + 2048);
    assert_eq!(restored.history.applied(), groups);
    assert_eq!(&restored.view_bytes()[20..], &original[20..]);
}

#[test]
fn undo_pages_survive_crossing_boundaries_reopening_and_abandoning_redo() {
    let mut editor = empty_editor();
    for _ in 0..518 {
        type_text(&mut editor, "a", None);
    }
    let mut reopened = EditorEngine::from_snapshot(&editor.snapshot()).unwrap();

    for _ in 0..263 {
        reopened
            .execute(Command::Undo, reopened.selection(), None)
            .unwrap();
    }
    let at_255 = reopened.snapshot();
    let mut restored = EditorEngine::from_snapshot(&at_255).unwrap();
    for _ in 0..258 {
        restored
            .execute(Command::Redo, restored.selection(), None)
            .unwrap();
    }
    let after_redo = restored.history.applied();
    restored
        .execute(Command::Undo, restored.selection(), None)
        .unwrap();
    type_text(&mut restored, "!", None);
    let mut final_editor = EditorEngine::from_snapshot(&restored.snapshot()).unwrap();
    let redo = final_editor
        .execute(Command::Redo, final_editor.selection(), None)
        .unwrap()
        .len();

    assert_eq!(reopened.history.applied(), 255);
    assert_eq!(after_redo, 513);
    assert_eq!(redo, 0);
    assert_eq!(final_editor.history.applied(), 513);
    let block = final_editor.document.blocks()[0];
    assert_eq!(
        final_editor.document.text_content(block).unwrap(),
        format!("{}!", "a".repeat(512))
    );
}

#[cfg(feature = "collaboration")]
#[test]
#[ignore = "release-mode mixed offline history benchmark"]
fn million_mixed_operations() {
    measure_offline_history(37_037);
}

#[cfg(feature = "collaboration")]
#[test]
fn offline_history_restores_interleaved_writers_and_local_groups() {
    measure_offline_history(137);
}

#[cfg(feature = "collaboration")]
fn measure_offline_history(cycles: usize) {
    use crate::collaboration::{archive, open_session};
    use deltalith_protocol::TargetId;
    use std::time::Instant;

    let mut editor = empty_editor();
    editor.start_sharing(*b"TestSession-7429").unwrap();
    type_text(&mut editor, "初", None);
    let first = editor.operation_at(0).unwrap().clone();
    let count = 1 + 27 * cycles;
    let make = |row| {
        if row == 0 {
            first.clone()
        } else {
            DocumentOperation::offline_cycle(first.id, row)
        }
    };
    let start = Instant::now();
    let mut bytes = editor.snapshot()[..24].to_vec();
    for _ in 0..2 {
        bytes.extend((count as u32).to_le_bytes());
    }
    for start in (0..count).step_by(archive::WIDTH) {
        let rows: Vec<_> = (start..count.min(start + archive::WIDTH))
            .map(make)
            .collect();
        let encoded = archive::encode_operations(&rows);
        bytes.extend((encoded.len() as u32).to_le_bytes());
        bytes.extend(encoded);
    }
    bytes.extend(1u32.to_le_bytes());
    bytes.push(0);
    bytes.extend([0; 8]);
    let mut source = EditorEngine::from_snapshot(&bytes).unwrap();
    drop(bytes);
    // Only writer 1's own typing and deletion groups belong on this stack.
    let mut before = editor.selection();
    for start in (1..count).step_by(27) {
        let typed = after_scalar(&source, start + 5);
        let deleted = after_scalar(&source, start + 4);
        for (range, after) in [(start..start + 6, typed), (start + 6..start + 7, deleted)] {
            source.history.record(EditGroup {
                rows: GroupRows(std::iter::once(range).collect()),
                before,
                after,
                last_typing_at: None,
                list_split_depth: None,
            });
            before = after;
        }
    }
    let built = start.elapsed();
    let start = Instant::now();
    let saved = source.snapshot();
    let save = start.elapsed();
    let view = source.view_bytes();
    drop(source);

    let start = Instant::now();
    let restored = EditorEngine::from_snapshot(&saved).unwrap();
    let restore = start.elapsed();
    let start = Instant::now();
    let session = open_session(restored, TargetId([42; 16]));
    let _subscribe = session.subscribe();
    let subscribe = start.elapsed();
    let mut restored = session.replica;
    let loaded = restored.replica.log.decoded_pages();
    let groups = restored.history.applied();
    let block = restored.document.blocks()[0];
    let visible =
        |editor: &EditorEngine| editor.document.text_content(block).unwrap().chars().count();
    let length = visible(&restored);
    let start = Instant::now();
    restored
        .execute(Command::Undo, restored.selection(), None)
        .unwrap();
    let undo = start.elapsed();
    let after = visible(&restored);
    restored
        .execute(Command::Redo, restored.selection(), None)
        .unwrap();

    eprintln!(
        "mixed operations={count} groups={groups} bytes={} fixture={built:?} save={save:?} restore={restore:?} subscribe={subscribe:?} undo={undo:?} loaded={loaded}",
        saved.len()
    );
    assert_eq!(length, 1 + 15 * cycles);
    assert_eq!(after, length + 1);
    assert_eq!(restored.view_bytes()[20..], view[20..]);
    assert_eq!(restored.operation_count(), count + 2);
    assert_eq!(groups, 2 * cycles);
    assert_eq!(loaded, 0);
    for row in [0, 255, 256, count / 2, count - 1] {
        assert_eq!(*restored.operation_at(row).unwrap(), make(row));
    }
}

#[cfg(feature = "collaboration")]
fn after_scalar(editor: &EditorEngine, row: usize) -> Selection {
    use crate::collaboration::operation_format::{write_element_id, write_operation_id};
    use deltalith_replica::text::ElementId;
    use stratalith_codec::{Reader, Writer};

    let mut data = Writer::default();
    data.write_u8(0);
    let root = OperationId {
        writer: [0; 16],
        sequence: 0,
        operation: 0,
    };
    for _ in 0..2 {
        write_operation_id(&mut data, root);
        data.write_u8(0);
        data.write_u8(1);
        write_operation_id(
            &mut data,
            OperationId {
                operation: 1,
                ..root
            },
        );
        write_element_id(
            &mut data,
            ElementId {
                insertion: editor.replica.log.id_at(row),
                character: 0,
            },
        );
        data.write_u8(0);
        data.write_u8(1);
    }
    Selection::read_anchors(&editor.replica, &mut Reader::new(&data.into_bytes())).unwrap()
}

fn frame_prefix(input: &mut &[u8]) -> Vec<u8> {
    let length = u32::from_le_bytes(input[..4].try_into().unwrap()) as usize;
    let (frame, next) = input.split_at(4 + length);
    *input = next;
    frame.to_vec()
}

#[test]
fn streaming_recovery_requires_the_correct_history_window_and_allows_retry() {
    let mut editor = empty_editor();
    for _ in 0..513 {
        type_text(&mut editor, "a", None);
    }
    let saved = editor.snapshot();
    let mut metadata = saved[..32].to_vec();
    let mut body = &saved[32..];
    let pages = (0..3).map(|_| frame_prefix(&mut body)).collect::<Vec<_>>();
    metadata.extend(frame_prefix(&mut body));
    metadata.extend(&body[..8]);
    body = &body[8..];
    let groups = (0..3).map(|_| frame_prefix(&mut body)).collect::<Vec<_>>();
    let mut reader = CheckpointReader::new(&metadata).unwrap();
    for page in &pages {
        reader.push(page).unwrap();
    }
    let mut loaded = reader.finish(2, &groups[2], &[]).unwrap();

    let before = loaded.snapshot_since(0);
    let update = loaded.checkpoint_update(513).unwrap();
    loaded
        .execute(Command::Undo, loaded.selection(), None)
        .unwrap();
    let required = loaded.required_undo_page(false);
    let blocked = loaded
        .execute(Command::Undo, loaded.selection(), None)
        .map(|ops| ops.len());
    let truncated = loaded.load_undo_page(1, &groups[1][..10]);
    let overlap = loaded.load_undo_page(1, &groups[2]);
    let cursor = loaded.history.applied();
    loaded.load_undo_page(1, &groups[1]).unwrap();
    loaded
        .execute(Command::Undo, loaded.selection(), None)
        .unwrap();
    loaded.load_undo_page(0, &groups[0]).unwrap();
    let standalone = EditorEngine::from_snapshot(&loaded.snapshot()).unwrap();

    assert!(before.is_none());
    assert_eq!(&update[..8], &[2, 0, 0, 0, 3, 0, 0, 0]);
    assert_eq!(required, Some(1));
    assert!(matches!(blocked, Err(EditorError::MissingUndoPage(1))));
    assert!(truncated.is_err());
    assert!(overlap.is_err());
    assert_eq!(cursor, 512);
    assert_eq!(standalone.history.applied(), 511);
    assert_eq!(standalone.view_bytes(), loaded.view_bytes());
}

#[test]
fn incremental_save_crosses_sealed_pages_without_expanding_the_archive() {
    let mut editor = empty_editor();
    type_text(&mut editor, "a", None);
    let mut saved = editor.snapshot();
    for _ in 0..850 {
        type_text(&mut editor, "猫", None);
    }

    let update = editor.snapshot_since(1).unwrap();
    saved[..28].copy_from_slice(&update[..28]);
    saved.extend(&update[28..]);
    let reopened = EditorEngine::from_snapshot(&saved).unwrap();

    assert_eq!(editor.replica.log.decoded_pages(), 0);
    assert_eq!(reopened.view_bytes(), editor.view_bytes());
    assert_eq!(reopened.history.applied(), 851);
    assert!(editor.snapshot_since(852).is_none());
}

#[test]
fn checkpoint_acknowledgement_keeps_edits_made_during_the_write() {
    let mut editor = empty_editor();
    for _ in 0..512 {
        type_text(&mut editor, "a", None);
    }
    let mut saved = editor.snapshot();
    type_text(&mut editor, "b", None);

    editor.checkpoint_saved(512);
    let journal = editor.journal.len();
    let tail = editor.snapshot_since(512).unwrap();
    saved[..28].copy_from_slice(&tail[..28]);
    saved.extend(&tail[28..]);
    let reopened = EditorEngine::from_snapshot(&saved).unwrap();
    let before = editor.view_bytes();
    editor.checkpoint_saved(513);
    editor
        .execute(Command::Undo, editor.selection(), None)
        .unwrap();
    let only_cursor = editor.checkpoint_update(513).unwrap();
    type_text(&mut editor, "c", None);
    let branch = editor.checkpoint_update(513).unwrap();

    assert_eq!(journal, 1);
    assert_eq!(reopened.view_bytes(), before);
    assert!(editor.snapshot_since(512).is_none());
    assert_eq!(&only_cursor[..8], &[2, 0, 0, 0, 3, 0, 0, 0]);
    assert_eq!(&branch[..8], &[2, 0, 0, 0, 2, 0, 0, 0]);
}
