use super::*;
use std::collections::BTreeMap;
use crate::{EditError, EditorError};
use stratalith_document::DocumentError;
use stratalith_document::builder::{document, paragraph, text};

const fn id(writer: u8, sequence: u64) -> OperationId {
    OperationId {
        writer: [writer; 16],
        sequence,
        operation: 0,
    }
}

const PATCH: OperationId = id(1, 1);
const SPLICE: OperationId = id(1, 2);

fn edited() -> (Replica, ProjectedDocument<OperationId>) {
    let mut replica = Replica::try_new().unwrap();
    let doc = document([paragraph([])]).unwrap();
    assert!(replica.ids.bind(doc.blocks()[0], ROOT_PARAGRAPH));
    let mut doc = replica.ids.project(doc).unwrap();
    let after = document([paragraph([text("猫")]), paragraph([text("🌱")])]).unwrap();
    let (patch, _) = replica
        .prepare_local_patch(
            PATCH,
            MappedDocument::new(&doc, &replica.ids),
            &after,
            None,
            None,
        )
        .unwrap();
    replica.apply(&mut doc, &patch).unwrap();
    let splice = replica.prepare_local_splice(
        SPLICE,
        replica.ids.local_id(FIRST_TEXT).unwrap(),
        TextSplice {
            range: 0..1,
            insert: "犬".into(),
        },
    ).unwrap();
    replica.apply(&mut doc, &splice).unwrap();
    (replica, doc)
}

fn set(id: OperationId, targets: &[OperationId], undone: bool) -> DocumentOperation {
    DocumentOperation {
        id,
        dependencies: vec![SPLICE],
        edit: DocumentEdit::SetUndone {
            targets: targets.to_vec(),
            undone,
        },
    }
}

fn blocks(doc: &Document) -> Vec<String> {
    doc.blocks()
        .iter()
        .map(|&b| doc.text_content(b).unwrap())
        .collect()
}

fn state(r: &Replica, d: &ProjectedDocument<OperationId>) -> impl std::fmt::Debug + PartialEq + use<> {
    let assigned: BTreeMap<_, _> = r.known_nodes.iter().copied()
        .chain([ROOT_PARAGRAPH, FIRST_TEXT, CARET_PARAGRAPH])
        .map(|key| (key, d.assigned(&key)))
        .collect();
    let texts: Vec<_> = r
        .effects.texts
        .iter()
        .map(|(&id, text)| (id, text.text(), text.operations().to_vec()))
        .collect();
    (
        d.walk()
            .map(|n| (n.id(), n.parent(), n.kind().clone()))
            .collect::<Vec<_>>(),
        (r.session, r.operations().to_vec()),
        r.heads.clone(),
        r.document_updates.clone(),
        r.known_nodes.clone(),
        r.structural_ops.clone(),
        r.ids.clone(),
        (assigned, d.unissued_node_ids().next()),
        texts,
        r.effects.undone.is_undone(&PATCH),
        r.effects.undone.is_undone(&SPLICE),
    )
}

#[test]
fn invalid_local_splices_leave_the_operation_id_available_for_retry() {
    let (mut replica, mut doc) = edited();
    let before = state(&replica, &doc);
    let candidate = id(1, 3);
    let unbound = doc.unissued_node_ids().next().unwrap();
    let paragraph = doc.blocks()[0];
    let leaf = replica.ids.local_id(FIRST_TEXT).unwrap();
    assert_eq!(replica.ids.shared_id(unbound), None);
    assert_eq!(replica.ids.shared_id(paragraph), Some(ROOT_PARAGRAPH));
    assert!(!replica.effects.texts.contains_key(&ROOT_PARAGRAPH));
    let prepare = |node, range| {
        replica.prepare_local_splice(candidate, node, TextSplice { range, insert: "狐".into() })
    };

    for (node, start, end) in [
        (unbound, 0, 0),
        (paragraph, 0, 0),
        (leaf, 1, 0),
        (leaf, 0, 2),
        (leaf, usize::MAX, usize::MAX),
    ] {
        assert!(
            matches!(prepare(node, start..end), Err(PositionError::UnrepresentableDocument)),
            "node {node:?} at {start}..{end}"
        );
        assert_eq!(state(&replica, &doc), before);
    }

    let retry = prepare(leaf, 0..1).unwrap();
    assert_eq!(state(&replica, &doc), before);
    assert_eq!(retry.id, candidate);
    assert_eq!(retry.dependencies, [SPLICE]);
    assert!(matches!(replica.apply(&mut doc, &retry), Ok(ApplyOutcome::Applied)));
    assert_eq!(blocks(&doc), ["狐", "🌱"]);
    assert_eq!(replica.operations().last(), Some(&retry));
}

#[test]
fn a_rejected_patch_preserves_all_texts_and_allows_a_corrected_retry() {
    use crate::collaboration::ElementId;
    use ApplyError::{ConflictingOperation, MissingDependency};

    let (mut replica, mut doc) = edited();
    let before = state(&replica, &doc);
    let candidate = id(2, 3);
    let second_leaf = doc.node(doc.blocks()[1]).unwrap().children()[0];
    let new = OperationId { operation: 1, ..candidate };
    let replace = |node, value: &str| NodeEdit::Text {
        node,
        edit: replica.effects.texts[&node]
            .prepare_replace(0..1, value.into())
            .unwrap(),
    };
    let first = replace(FIRST_TEXT, "狐");
    let second = replace(replica.ids.required(second_leaf).unwrap(), "🌳");
    let patch = |last| DocumentOperation {
        id: candidate,
        dependencies: vec![SPLICE],
        edit: DocumentEdit::Patch(vec![
            first.clone(),
            second.clone(),
            NodeEdit::Place { node: new, parent: Some(ROOT_PARAGRAPH), after: Some(FIRST_TEXT) },
            NodeEdit::Kind { node: new, kind: kind::Text(String::new()).into() },
            last,
        ]),
    };
    let insert = |node, insert_after| NodeEdit::Text {
        node,
        edit: TextEdit::Replace { insert_after, deletes: vec![], text: "🦋".into() },
    };
    let missing = id(3, 2);
    let unknown = OperationId { operation: 1, ..missing };
    let anchor = Some(ElementId { insertion: missing, character: 0 });
    // Duplicate text nodes must be rejected before checking the invalid anchor.
    for (last, expected) in [
        (insert(FIRST_TEXT, anchor), ConflictingOperation(candidate)),
        (insert(new, anchor), MissingDependency(missing)),
        (insert(unknown, None), MissingDependency(missing)),
    ] {
        assert!(matches!(
            replica.apply(&mut doc, &patch(last)),
            Err(EditorError::SharedOperation(actual)) if actual == expected
        ));
        assert_eq!(state(&replica, &doc), before);
        assert_eq!(doc.assigned(&new), None);
        assert_eq!(doc.assigned(&unknown), None);
    }

    let retry = patch(insert(new, None));
    assert!(matches!(replica.apply(&mut doc, &retry), Ok(ApplyOutcome::Applied)));
    assert_eq!(blocks(&doc), ["狐🦋", "🌳"]);
    assert_eq!(replica.operations().last(), Some(&retry));
    assert!(replica.known_nodes.contains(&new));
    assert_eq!(doc.assigned(&new), replica.ids.local_id(new));
    assert_eq!(replica.document_updates, [PATCH, SPLICE, candidate]);
    assert_eq!(replica.effects.texts.len(), 3);
    for text in replica.effects.texts.values() {
        assert_eq!(text.operations().last().unwrap().id, candidate);
    }
    let committed = state(&replica, &doc);
    assert!(matches!(replica.apply(&mut doc, &retry), Ok(ApplyOutcome::Duplicate)));
    assert_eq!(state(&replica, &doc), committed);
}

#[test]
fn exhausted_ids_leave_the_patch_and_its_relocation_available_for_retry() {
    let (mut replica, mut doc) = edited();
    let source = TextBlockPosition {
        block: doc.blocks()[0],
        offset: 0,
        affinity: crate::Affinity::Downstream,
    };
    let mapped = MappedDocument::new(&doc, &replica.ids);
    let endpoint = Endpoint {
        session: replica.session,
        anchor: replica.anchor_for_position(mapped, source),
        affinity: source.affinity,
    };
    let after = document([
        paragraph([text("狐")]),
        paragraph([text("🌱")]),
        paragraph([text("犬")]),
    ]).unwrap();
    let dest = TextBlockPosition { block: after.blocks()[2], ..source };
    let (op, ids) = replica
        .prepare_local_patch(id(2, 3), mapped, &after, None, Some((source, dest)))
        .unwrap();
    let leaf = after.node(dest.block).unwrap().children()[0];
    let added = [ids.required(dest.block).unwrap(), ids.required(leaf).unwrap()];
    let before = state(&replica, &doc);
    for available in [0, 1] {
        let fresh = doc.unissued_node_ids().take(available);
        assert!(matches!(
            replica.apply_with_ids(&mut doc, &op, fresh),
            Err(EditorError::Edit(EditError::Document(DocumentError::NodeIdExhausted)))
        ));
        assert_eq!(state(&replica, &doc), before);
        assert_eq!(replica.log.get(&op.id), None);
        assert_eq!(replica.resolve_endpoint(&doc, endpoint), (source.block, 0));
        for key in added {
            assert_eq!(doc.assigned(&key), None);
        }
    }

    let mut fresh = doc.unissued_node_ids();
    assert!(matches!(replica.apply(&mut doc, &op), Ok(ApplyOutcome::Applied)));
    assert_eq!(blocks(&doc), ["狐", "🌱", "犬"]);
    assert_eq!(replica.resolve_endpoint(&doc, endpoint), (doc.blocks()[2], 0));
    assert_eq!(replica.log.get(&op.id), Some(&op));
    assert_eq!(replica.document_updates, [PATCH, SPLICE, op.id]);
    for key in added {
        assert_eq!(doc.assigned(&key), fresh.next());
        assert_eq!(replica.ids.local_id(key), doc.assigned(&key));
    }
    assert_eq!(doc.unissued_node_ids().next(), fresh.next());
}

#[test]
fn conflicting_projection_ids_leave_the_same_patch_available_for_retry() {
    let (mut replica, mut doc) = edited();
    let live = doc.blocks()[0];
    let hidden = doc.blocks()[1];
    let hidden_key = replica.ids.required(hidden).unwrap();
    let undo = set(id(2, 3), &[PATCH, SPLICE], true);
    replica.apply(&mut doc, &undo).unwrap();
    assert_eq!(doc.blocks(), &[live]);
    assert_eq!(doc.assigned(&hidden_key), Some(hidden));
    assert_eq!(replica.ids.local_id(hidden_key), None);

    let candidate = id(3, 4);
    let first = OperationId { operation: 1, ..candidate };
    let second = OperationId { operation: 2, ..candidate };
    let op = replica.operation_with_current_dependencies(
        candidate,
        DocumentEdit::Patch(vec![
            NodeEdit::Remove(ROOT_PARAGRAPH),
            NodeEdit::Kind { node: first, kind: kind::Paragraph.into() },
            NodeEdit::Place { node: first, parent: None, after: None },
            NodeEdit::Kind { node: second, kind: kind::Paragraph.into() },
            NodeEdit::Place { node: second, parent: None, after: Some(first) },
        ]),
    );
    let before = state(&replica, &doc);
    let mut fresh = doc.unissued_node_ids();
    let a = fresh.next().unwrap();
    let b = fresh.next().unwrap();
    for (conflict, supplied) in [
        // Same parent, kind and index as the old root, but a different shared key.
        (live, vec![live, a]),
        // Reject the hidden ID before asking for the second allocation.
        (hidden, vec![hidden]),
        (a, vec![a, a]),
    ] {
        assert!(matches!(
            replica.apply_with_ids(&mut doc, &op, supplied.into_iter()),
            Err(EditorError::Edit(EditError::Document(DocumentError::NodeUnavailable(id))))
                if id == conflict
        ));
        assert_eq!(state(&replica, &doc), before);
        assert_eq!(doc.assigned(&first), None);
        assert_eq!(doc.assigned(&second), None);
    }

    assert!(matches!(
        replica.apply_with_ids(&mut doc, &op, [a, b].into_iter()),
        Ok(ApplyOutcome::Applied)
    ));
    assert_eq!(doc.blocks(), &[a, b]);
    assert_eq!(doc.unissued_node_ids().next(), fresh.next());
    for (key, local) in [(ROOT_PARAGRAPH, live), (hidden_key, hidden), (first, a), (second, b)] {
        assert_eq!(doc.assigned(&key), Some(local));
        assert_eq!(replica.ids.local_id(key), doc.node(local).map(|node| node.id()));
    }
    assert_eq!(replica.operations().last(), Some(&op));
}

#[test]
fn grouped_undo_and_concurrent_redo_order_structure_and_text_together() {
    let (mut replica, mut doc) = edited();
    let original = doc.blocks().to_vec();
    let original_ids = replica.ids.clone();
    let live: Vec<_> = doc.walk().map(|n| (original_ids.required(n.id()).unwrap(), n.id())).collect();
    assert_eq!(blocks(&doc), ["犬", "🌱"]);
    let targets = [PATCH, SPLICE, PATCH];
    let undo = set(id(2, 4), &targets, true);
    let redo = set(id(4, 4), &targets, false);
    let tied = set(id(3, 4), &targets, true);
    let stale = set(id(9, 3), &targets, true);
    assert!(matches!(replica.apply(&mut doc, &undo), Ok(ApplyOutcome::Applied)));
    assert_eq!(blocks(&doc), [""]);
    for &(key, id) in &live {
        assert_eq!(doc.assigned(&key), Some(id));
        assert_eq!(doc.node(id).is_some(), key == ROOT_PARAGRAPH);
    }
    assert!(matches!(replica.apply(&mut doc, &undo), Ok(ApplyOutcome::Duplicate)));
    assert_eq!(replica.document_updates, [PATCH, SPLICE, undo.id]);
    assert_eq!(replica.effects.texts.len(), 2);
    for text in replica.effects.texts.values() {
        assert_eq!(text.text(), "");
        assert_eq!(
            text.operations().iter().filter(|op| op.id == undo.id).count(),
            1
        );
        assert_eq!(
            text.operations().last().unwrap().edit,
            TextEdit::SetUndone {
                targets: targets.to_vec(),
                undone: true
            }
        );
    }
    let next = doc.unissued_node_ids().next();
    for op in [&redo, &tied, &stale] {
        let exhausted = doc.unissued_node_ids().take(0);
        assert!(matches!(
            replica.apply_with_ids(&mut doc, op, exhausted),
            Ok(ApplyOutcome::Applied)
        ));
        assert_eq!(doc.unissued_node_ids().next(), next);
        assert_eq!(doc.blocks(), original);
        assert_eq!(replica.ids, original_ids);
        assert_eq!(blocks(&doc), ["犬", "🌱"]);
        assert!(!replica.effects.undone.is_undone(&PATCH));
        assert!(!replica.effects.undone.is_undone(&SPLICE));
    }
}

#[test]
fn rejected_undo_never_commits_a_valid_prefix_or_consumes_the_id() {
    use ApplyError::{ConflictingOperation, MissingDependency};

    let (mut replica, mut doc) = edited();
    let prior = set(id(2, 3), &[SPLICE], false);
    replica.apply(&mut doc, &prior).unwrap();
    let before = state(&replica, &doc);
    let candidate = id(3, 5);
    let missing = id(4, 4);
    let future = id(4, 6);
    let mut bad_dependency = set(candidate, &[PATCH, prior.id], true);
    bad_dependency.dependencies.push(future);
    let invalid_id = OperationId {
        operation: 1,
        ..candidate
    };
    let bad_header = DocumentOperation {
        id: invalid_id,
        ..bad_dependency.clone()
    };
    let attempt = |targets: &[OperationId]| set(candidate, targets, true);
    for (op, expected) in [
        (bad_header, ConflictingOperation(invalid_id)),
        (bad_dependency, MissingDependency(future)),
        (attempt(&[PATCH, missing, prior.id]), MissingDependency(missing)),
        (attempt(&[PATCH, prior.id, missing]), ConflictingOperation(candidate)),
        (attempt(&[PATCH, candidate]), ConflictingOperation(candidate)),
        (attempt(&[PATCH, future]), ConflictingOperation(candidate)),
    ] {
        assert!(matches!(
            replica.apply(&mut doc, &op),
            Err(EditorError::SharedOperation(actual)) if actual == expected
        ));
        assert_eq!(state(&replica, &doc), before);
    }

    let retry = attempt(&[SPLICE]);
    assert!(matches!(replica.apply(&mut doc, &retry), Ok(ApplyOutcome::Applied)));
    assert_eq!(blocks(&doc), ["猫", "🌱"]);
    for (&node, text) in &replica.effects.texts {
        if node != FIRST_TEXT {
            assert_eq!(text.operations().len(), 1);
        }
    }
    let committed = state(&replica, &doc);
    let conflict = set(candidate, &[missing], false);
    assert!(matches!(
        replica.apply(&mut doc, &conflict),
        Err(EditorError::SharedOperation(ConflictingOperation(actual))) if actual == candidate
    ));
    assert_eq!(state(&replica, &doc), committed);
}

#[test]
fn duplicate_delivery_compares_the_entire_patch_and_ordered_group() {
    let (mut replica, mut doc) = edited();
    let patch = replica.operations()[0].clone();
    let mut reordered = patch.clone();
    let DocumentEdit::Patch(edits) = &mut reordered.edit else {
        panic!("expected the initial patch");
    };
    let after = edits.iter_mut().find_map(|edit| match edit {
        NodeEdit::Place { after: slot @ Some(_), .. } => Some(slot),
        _ => None,
    }).expect("second paragraph follows the first");
    *after = None;

    let undo = set(id(2, 3), &[PATCH, SPLICE, PATCH], true);
    assert!(matches!(replica.apply(&mut doc, &undo), Ok(ApplyOutcome::Applied)));
    let heads = replica.heads.clone();
    let records = replica.operations().to_vec();
    let blocks_before = doc.blocks().to_vec();
    let text_before = blocks(&doc);
    for retry in [&patch, &undo] {
        assert!(matches!(replica.apply(&mut doc, retry), Ok(ApplyOutcome::Duplicate)));
    }
    let mut changed_dependencies = undo.clone();
    changed_dependencies.dependencies.push(PATCH);
    for conflict in [
        reordered,
        changed_dependencies,
        set(undo.id, &[PATCH, PATCH, SPLICE], true),
        set(undo.id, &[PATCH, SPLICE], true),
        set(undo.id, &[PATCH, SPLICE, PATCH], false),
    ] {
        assert!(matches!(
            replica.apply(&mut doc, &conflict),
            Err(EditorError::SharedOperation(ApplyError::ConflictingOperation(actual)))
                if actual == conflict.id
        ));
    }
    assert_eq!(doc.blocks(), blocks_before);
    assert_eq!(blocks(&doc), text_before);
    assert_eq!(replica.operations(), records);
    assert_eq!(replica.heads, heads);
    assert_eq!(replica.document_updates, [PATCH, SPLICE, undo.id]);
}
