use super::{
    Destination, DocumentEdit, Edit, MappedDocument, NodeEdit, OperationId, ROOT_PARAGRAPH, Replica,
    kind,
};
use stratalith_document::{
    Document, NodeIdMap, Transaction,
    builder::{block, document, paragraph, strong, text},
};

#[test]
fn sibling_ordinals_and_removal_roots_follow_tree_order_for_every_retained_subset() {
    let empty = Document::new();
    assert_eq!(empty.sibling_indices(), NodeIdMap::new());
    assert!(empty.removals_except(&NodeIdMap::new()).is_empty());
    let mut doc = document([
        paragraph([]),
        paragraph([text("gone")]),
        block(
            kind::BlockQuote,
            [paragraph([text("a"), strong([text("b")])]), paragraph([])],
        ),
        paragraph([]),
    ])
    .unwrap();
    let [moved, gone, quote, last] = [0, 1, 2, 3].map(|i| doc.blocks()[i]);
    let [head, tail] = [0, 1].map(|i| doc.node(quote).unwrap().children()[i]);
    let [word, bold] = [0, 1].map(|i| doc.node(head).unwrap().children()[i]);
    let leaf = doc.node(bold).unwrap().children()[0];
    let fresh = doc.unissued_node_ids().next().unwrap();
    Transaction::new([
        Edit::RemoveNode(gone),
        Edit::RemoveNode(moved),
        Edit::InsertNode {
            id: moved,
            parent: Some(quote),
            index: 1,
            kind: kind::Paragraph.into(),
        },
        Edit::InsertNode {
            id: fresh,
            parent: None,
            index: 0,
            kind: kind::Paragraph.into(),
        },
    ])
    .apply(&mut doc, None)
    .unwrap();

    // Preorder, with the parent's row and the ordinal among its children.
    let shape = [
        (fresh, None, 0),
        (quote, None, 1),
        (head, Some(1), 0),
        (word, Some(2), 0),
        (bold, Some(2), 1),
        (leaf, Some(4), 0),
        (moved, Some(1), 1),
        (tail, Some(1), 2),
        (last, None, 2),
    ];
    let mut indices = NodeIdMap::new();
    for (id, _, index) in shape {
        indices.insert(id, index);
    }
    assert_eq!(doc.sibling_indices(), indices);
    for mask in 0..(1_usize << shape.len()) {
        let kept = |row: usize| mask & (1 << row) != 0;
        let mut retained = NodeIdMap::new();
        retained.insert(gone, ());
        let mut expected = Vec::new();
        for (row, (id, parent, _)) in shape.into_iter().enumerate() {
            if kept(row) {
                retained.insert(id, ());
            } else if parent.is_none_or(kept) {
                expected.push(id);
            }
        }
        let removed: Vec<_> = doc
            .removals_except(&retained)
            .into_iter()
            .map(|edit| match edit {
                Edit::RemoveNode(id) => id,
                _ => panic!("expected only subtree removals"),
            })
            .collect();
        assert_eq!(removed, expected, "retained mask {mask:b}");
    }
}

#[test]
fn replay_moves_a_subtree_reorders_siblings_and_restores_a_hidden_key() {
    let mut replica = Replica::try_new().unwrap();
    let doc = document([paragraph([])]).unwrap();
    let root = doc.blocks()[0];
    assert!(replica.ids.bind(root, ROOT_PARAGRAPH));
    let mut doc = replica.ids.project(doc).unwrap();
    let patch = OperationId {
        writer: [6; 16],
        sequence: 1,
        operation: 0,
    };
    let initial = document([
        paragraph([]),
        block(
            kind::BlockQuote,
            [
                paragraph([]),
                paragraph([text("猫")]),
                paragraph([]),
                paragraph([]),
                paragraph([]),
            ],
        ),
    ])
    .unwrap();
    let (seed, _) = replica
        .prepare_local_patch(
            patch,
            MappedDocument::new(&doc, &replica.ids),
            &initial,
            None,
            None,
        )
        .unwrap();
    replica.apply(&mut doc, &seed).unwrap();
    let quote = doc.blocks()[1];
    let [first, moved, third, changed, hidden] =
        [0, 1, 2, 3, 4].map(|i| doc.node(quote).unwrap().children()[i]);
    let leaf = doc.node(moved).unwrap().children()[0];
    let key = |id| replica.ids.required(id).unwrap();
    let hidden_key = key(hidden);
    let update = OperationId { sequence: 2, ..patch };
    let new_key = OperationId { operation: 1, ..update };
    let new_id = doc.unissued_node_ids().next().unwrap();
    let op = replica.operation_with_current_dependencies(
        update,
        DocumentEdit::Patch(vec![
            NodeEdit::Place { node: key(moved), parent: None, after: Some(ROOT_PARAGRAPH) },
            NodeEdit::Place { node: key(third), parent: Some(key(quote)), after: None },
            NodeEdit::Kind { node: new_key, kind: kind::Paragraph.into() },
            NodeEdit::Place { node: new_key, parent: Some(key(quote)), after: Some(key(third)) },
            NodeEdit::Kind { node: key(changed), kind: kind::ThematicBreak.into() },
            NodeEdit::Remove(hidden_key),
        ]),
    );
    replica.apply_to_replica_state(&op).unwrap();
    let (edits, ids) = replica
        .edits_to_match_replica(&doc, doc.unissued_node_ids())
        .unwrap();
    // The old third sibling stays put. Moving its predecessor cuts the
    // whole subtree once, and its unchanged leaf still needs reinsertion.
    assert_eq!(edits.len(), 9);
    for (edit, expected) in edits.iter().zip([first, moved, changed, hidden]) {
        assert!(matches!(edit, Edit::RemoveNode(id) if *id == expected));
    }
    let insertions = [
        (moved, None, 1),
        (leaf, Some(moved), 0),
        (new_id, Some(quote), 1),
        (first, Some(quote), 2),
        (changed, Some(quote), 3),
    ];
    for (edit, expected) in edits[4..].iter().zip(insertions) {
        let Edit::InsertNode { id, parent, index, .. } = edit else {
            panic!("expected an insertion");
        };
        assert_eq!((*id, *parent, *index), expected);
    }
    let mut target = Destination::begin(&mut doc, false);
    target.install(&mut replica.ids, edits, ids).unwrap();
    target.finish(true);
    assert_eq!(doc.blocks(), &[root, moved, quote]);
    assert_eq!(doc.node(moved).unwrap().children(), &[leaf]);
    assert_eq!(doc.text_content(moved).as_deref(), Some("猫"));
    assert_eq!(doc.node(quote).unwrap().children(), &[third, new_id, first, changed]);
    assert!(doc.node(changed).unwrap().is_kind(kind::ThematicBreak));
    assert_eq!(replica.ids.local_id(hidden_key), None);
    assert_eq!(doc.assigned(&hidden_key), Some(hidden));
    let (again, ids) = replica.edits_to_match_replica(&doc, std::iter::empty()).unwrap();
    assert!(again.is_empty());
    assert_eq!(ids, replica.ids);

    let restore = replica.operation_with_current_dependencies(
        OperationId { sequence: 3, ..patch },
        DocumentEdit::Patch(vec![NodeEdit::Kind {
            node: hidden_key,
            kind: kind::Paragraph.into(),
        }]),
    );
    replica.apply_with_ids(&mut doc, &restore, std::iter::empty()).unwrap();
    assert_eq!(doc.node(quote).unwrap().children(), &[third, new_id, first, changed, hidden]);
    assert_eq!(replica.ids.local_id(hidden_key), Some(hidden));
}
