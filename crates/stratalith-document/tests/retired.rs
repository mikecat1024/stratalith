use stratalith_document::builder::{document, paragraph, strong, text};
use stratalith_document::{
    Affinity, BlockSpan, Document, DocumentError, Edit, EditError, NodeId, NodeKind,
    ProjectedDocument, TextBlockPosition, Transaction, kind,
};

fn tree() -> (Document, [NodeId; 4]) {
    let doc = document([
        paragraph([strong([text("猫🌱")])]),
        paragraph([text("xy")]),
    ])
    .unwrap();
    let root = doc.blocks()[0];
    let other = doc.blocks()[1];
    let mark = doc.node(root).unwrap().children()[0];
    let leaf = doc.node(mark).unwrap().children()[0];
    (doc, [root, mark, leaf, other])
}

fn selection(block: NodeId) -> BlockSpan {
    let at = |offset, affinity| TextBlockPosition {
        block,
        offset,
        affinity,
    };
    BlockSpan::new(at(2, Affinity::Upstream), at(0, Affinity::Downstream))
}

fn contents(doc: &Document) -> Vec<(NodeId, Option<NodeId>, NodeKind)> {
    doc.walk()
        .map(|node| (node.id(), node.parent(), node.kind().clone()))
        .collect()
}

fn insert(id: NodeId, parent: Option<NodeId>, index: usize, kind: impl Into<NodeKind>) -> Edit {
    Edit::InsertNode {
        id,
        parent,
        index,
        kind: kind.into(),
    }
}

#[track_caller]
fn unavailable<T>(result: Result<T, EditError>, id: NodeId) {
    match result {
        Err(EditError::Document(DocumentError::NodeUnavailable(bad))) => assert_eq!(bad, id),
        Err(error) => panic!("unexpected error for {id:?}: {error}"),
        Ok(_) => panic!("accepted unavailable {id:?}"),
    }
}

#[test]
fn a_later_transaction_cannot_reuse_a_removed_root_or_descendant() {
    let (mut doc, [root, mark, leaf, other]) = tree();
    let fresh = doc.unissued_node_ids().next().unwrap();
    let before = selection(other);
    let mut tracked = before;
    Transaction::new([Edit::RemoveNode(root)])
        .apply(&mut doc, Some(&mut tracked))
        .unwrap();
    let remaining = contents(&doc);

    for (id, parent, kind) in [
        (root, None, NodeKind::from(kind::Paragraph)),
        (mark, Some(fresh), kind::Strong.into()),
        (leaf, Some(fresh), kind::Text("猫🌱".into()).into()),
    ] {
        assert!(doc.node(id).is_none());
        let attempt = || {
            Transaction::new([
                insert(fresh, None, 1, kind::Paragraph),
                insert(id, parent, 0, kind.clone()),
            ])
        };
        unavailable(attempt().stage(&doc), id);
        unavailable(attempt().apply(&mut doc, Some(&mut tracked)), id);
        assert_eq!(contents(&doc), remaining);
        assert_eq!(doc.unissued_node_ids().next(), Some(fresh));
        assert_eq!(tracked, before);
    }
}

#[test]
fn the_first_retired_id_takes_priority_over_selection_and_placement_errors() {
    let (mut doc, [root, _, leaf, other]) = tree();
    let before = selection(root);
    Transaction::new([Edit::RemoveNode(root)])
        .apply(&mut doc, None)
        .unwrap();
    let remaining = contents(&doc);
    let fresh = doc.unissued_node_ids().next().unwrap();
    let attempt = || {
        Transaction::new([
            insert(fresh, None, 2, kind::Paragraph),
            insert(leaf, Some(other), 0, kind::Text("猫🌱".into())),
            insert(root, None, 0, kind::Paragraph),
        ])
    };

    let mut invalid = before;
    unavailable(attempt().stage(&doc), leaf);
    unavailable(attempt().apply(&mut doc, Some(&mut invalid)), leaf);
    assert_eq!(invalid, before);
    assert_eq!(contents(&doc), remaining);
    assert_eq!(doc.unissued_node_ids().next(), Some(fresh));
}

#[test]
fn a_move_within_one_transaction_keeps_nested_ids_and_selection() {
    let (mut doc, [root, mark, leaf, other]) = tree();
    let next = doc.unissued_node_ids().next();
    let before = selection(root);
    let mut tracked = before;
    let relocate = || {
        Transaction::new([
            Edit::RemoveNode(root),
            insert(root, None, 1, kind::Paragraph),
            insert(mark, Some(root), 0, kind::Strong),
            insert(leaf, Some(mark), 0, kind::Text("猫🌱".into())),
        ])
    };

    let (staged, changes) = relocate().stage(&doc).unwrap();
    assert_eq!(doc.blocks(), &[root, other]);
    assert_eq!(changes.map_selection(before).unwrap(), before);
    relocate().apply(&mut doc, Some(&mut tracked)).unwrap();
    assert_eq!(tracked, before);
    assert_eq!(contents(&doc), contents(&staged));
    assert_eq!(doc.blocks(), &[other, root]);
    assert_eq!(doc.node(root).unwrap().children(), &[mark]);
    assert_eq!(doc.node(mark).unwrap().children(), &[leaf]);
    assert_eq!(doc.text_content(root).as_deref(), Some("猫🌱"));
    assert_eq!(doc.unissued_node_ids().next(), next);
    assert_eq!(staged.unissued_node_ids().next(), next);
}

#[test]
fn projection_reports_the_first_missing_or_duplicate_key_in_preorder() {
    let mut doc = document([paragraph([]), paragraph([])]).unwrap();
    let (first, second) = (doc.blocks()[0], doc.blocks()[1]);
    let child = doc.unissued_node_ids().next().unwrap();
    Transaction::new([insert(child, Some(first), 0, kind::Text("猫".into()))])
        .apply(&mut doc, None)
        .unwrap();

    for missing in [child, second] {
        let view = ProjectedDocument::new(doc.clone(), |id| (id != missing).then_some('a'));
        assert_eq!(view.err(), Some(DocumentError::NodeUnavailable(child)));
    }
}

#[test]
fn only_the_original_projection_can_restore_a_hidden_id_with_its_key() {
    let doc = document([paragraph([])]).unwrap();
    let id = doc.blocks()[0];
    let fresh = doc.unissued_node_ids().next().unwrap();
    let remove = || Transaction::new([Edit::RemoveNode(id)]);
    let add = |node| Transaction::new([insert(node, None, 0, kind::Paragraph)]);
    let mut view = ProjectedDocument::new(doc, |_| Some('a')).unwrap();
    view.apply(remove(), |_| None).unwrap();

    let mut raw: Document = view.clone();
    unavailable(add(id).stage(&raw), id);
    unavailable(add(id).apply(&mut raw, None), id);
    let mut other = document([paragraph([])]).unwrap();
    remove().apply(&mut other, None).unwrap();
    let mut isolated = ProjectedDocument::new(other, |_| None).unwrap();
    unavailable(isolated.apply(add(id), |_| Some('a')), id);
    assert_eq!(isolated.assigned(&'a'), None);

    unavailable(view.apply(add(id), |_| Some('b')), id);
    unavailable(view.apply(add(fresh), |_| Some('a')), fresh);
    assert!(view.blocks().is_empty());
    assert_eq!(view.assigned(&'a'), Some(id));
    assert_eq!(view.assigned(&'b'), None);
    view.apply(add(id), |_| Some('a')).unwrap();
    assert_eq!(view.blocks(), &[id]);
    assert_eq!(view.unissued_node_ids().next(), Some(fresh));
}

#[test]
fn projection_reserves_keys_and_ids_only_after_all_insertions_succeed() {
    let mut view = ProjectedDocument::new(Document::new(), |_| None).unwrap();
    let mut ids = view.unissued_node_ids();
    let first = ids.next().unwrap();
    let second = ids.next().unwrap();
    let pair = |index| {
        Transaction::new([
            insert(first, None, 0, kind::Paragraph),
            insert(second, None, index, kind::Paragraph),
        ])
    };
    let keys = |id| Some(if id == first { 'a' } else { 'b' });
    unavailable(view.apply(pair(1), |_| Some('a')), second);
    assert!(view.blocks().is_empty());
    assert_eq!(view.assigned(&'a'), None);
    assert_eq!(view.unissued_node_ids().next(), Some(first));
    assert!(matches!(
        view.apply(pair(2), keys),
        Err(EditError::Document(DocumentError::InvalidIndex {
            index: 2,
            len: 1
        }))
    ));
    assert!(view.blocks().is_empty());
    assert_eq!(view.assigned(&'a'), None);
    assert_eq!(view.assigned(&'b'), None);
    assert_eq!(view.unissued_node_ids().next(), Some(first));

    view.apply(pair(1), keys).unwrap();
    assert_eq!(view.blocks(), &[first, second]);
    assert_eq!(view.assigned(&'a'), Some(first));
    assert_eq!(view.assigned(&'b'), Some(second));
    assert_eq!(view.unissued_node_ids().next(), ids.next());
}

#[test]
fn a_fresh_id_can_be_reinserted_in_the_same_transaction_only_after_removal() {
    let mut doc = document([paragraph([])]).unwrap();
    let original = doc.blocks()[0];
    let mut view = ProjectedDocument::new(doc.clone(), |_| Some('a')).unwrap();
    let mut ids = doc.unissued_node_ids();
    let fresh = ids.next().unwrap();
    let next = ids.next();
    let add = |index| insert(fresh, None, index, kind::Paragraph);
    let duplicate = || Transaction::new([add(0), add(1)]);

    unavailable(duplicate().stage(&doc), fresh);
    unavailable(duplicate().apply(&mut doc, None), fresh);
    unavailable(view.apply(duplicate(), |_| Some('b')), fresh);
    for tree in [&doc, &*view] {
        assert_eq!(tree.blocks(), &[original]);
        assert!(tree.node(fresh).is_none());
        assert_eq!(tree.unissued_node_ids().next(), Some(fresh));
    }
    assert_eq!(view.assigned(&'a'), Some(original));
    assert_eq!(view.assigned(&'b'), None);

    let relocate = || Transaction::new([add(0), Edit::RemoveNode(fresh), add(1)]);
    let (staged, _) = relocate().stage(&doc).unwrap();
    relocate().apply(&mut doc, None).unwrap();
    view.apply(relocate(), |_| Some('b')).unwrap();
    for tree in [&staged, &doc, &*view] {
        assert_eq!(tree.blocks(), &[original, fresh]);
        assert_eq!(tree.unissued_node_ids().next(), next);
    }
    assert_eq!(view.assigned(&'b'), Some(fresh));
}
