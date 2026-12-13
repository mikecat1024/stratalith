use super::*;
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

fn edited() -> (Replica, Document) {
    let mut replica = Replica::try_new().unwrap();
    let mut doc = document([paragraph([])]).unwrap();
    replica.ids.insert(doc.blocks()[0], ROOT_PARAGRAPH);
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
    );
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

#[test]
fn grouped_undo_and_concurrent_redo_order_structure_and_text_together() {
    let (mut replica, mut doc) = edited();
    let original = doc.blocks().to_vec();
    assert_eq!(blocks(&doc), ["犬", "🌱"]);
    let targets = [PATCH, SPLICE, PATCH];
    let undo = set(id(2, 4), &targets, true);
    let redo = set(id(4, 4), &targets, false);
    let tied = set(id(3, 4), &targets, true);
    let stale = set(id(9, 3), &targets, true);
    assert_eq!(replica.apply(&mut doc, &undo), Ok(ApplyOutcome::Applied));
    assert_eq!(blocks(&doc), [""]);
    assert_eq!(replica.apply(&mut doc, &undo), Ok(ApplyOutcome::Duplicate));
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
    for op in [&redo, &tied, &stale] {
        assert_eq!(replica.apply(&mut doc, op), Ok(ApplyOutcome::Applied));
        assert_eq!(doc.blocks(), original);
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
    let state = |r: &Replica, d: &Document| {
        let texts: Vec<_> = r
            .effects.texts
            .iter()
            .map(|(&id, text)| (id, text.text(), text.operations().to_vec()))
            .collect();
        (
            d.walk()
                .map(|n| (n.id(), n.parent(), n.kind().clone()))
                .collect::<Vec<_>>(),
            r.operations().to_vec(),
            r.heads.clone(),
            r.document_updates.clone(),
            texts,
            r.effects.undone.is_undone(&PATCH),
            r.effects.undone.is_undone(&SPLICE),
        )
    };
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
        assert_eq!(replica.apply(&mut doc, &op), Err(expected));
        assert_eq!(state(&replica, &doc), before);
    }

    let retry = attempt(&[SPLICE]);
    assert_eq!(replica.apply(&mut doc, &retry), Ok(ApplyOutcome::Applied));
    assert_eq!(blocks(&doc), ["猫", "🌱"]);
    for (&node, text) in &replica.effects.texts {
        if node != FIRST_TEXT {
            assert_eq!(text.operations().len(), 1);
        }
    }
    let committed = state(&replica, &doc);
    let conflict = set(candidate, &[missing], false);
    assert_eq!(
        replica.apply(&mut doc, &conflict),
        Err(ConflictingOperation(candidate))
    );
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
    assert_eq!(replica.apply(&mut doc, &undo), Ok(ApplyOutcome::Applied));
    let heads = replica.heads.clone();
    let records = replica.operations().to_vec();
    let blocks_before = doc.blocks().to_vec();
    let text_before = blocks(&doc);
    for retry in [&patch, &undo] {
        assert_eq!(replica.apply(&mut doc, retry), Ok(ApplyOutcome::Duplicate));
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
        assert_eq!(
            replica.apply(&mut doc, &conflict),
            Err(ApplyError::ConflictingOperation(conflict.id))
        );
    }
    assert_eq!(doc.blocks(), blocks_before);
    assert_eq!(blocks(&doc), text_before);
    assert_eq!(replica.operations(), records);
    assert_eq!(replica.heads, heads);
    assert_eq!(replica.document_updates, [PATCH, SPLICE, undo.id]);
}
