use super::{
    Destination, DocumentError, Edit, EditError, FIRST_TEXT, NodeId, NodeMap, OperationId,
    Projection, ROOT_PARAGRAPH, kind, replica_write::publish,
};
use stratalith_document::{
    Change,
    builder::{document, paragraph, text},
};

const SECOND: OperationId = OperationId {
    writer: [3; 16],
    sequence: 1,
    operation: 1,
};
const THIRD: OperationId = OperationId {
    operation: 2,
    ..SECOND
};

fn bindings(pairs: &[(NodeId, OperationId)]) -> NodeMap {
    let mut ids = NodeMap::default();
    for &(local, key) in pairs {
        assert!(ids.bind(local, key));
    }
    ids
}

fn seeded() -> (Projection, NodeId, NodeId) {
    let doc = document([paragraph([text("猫")])]).unwrap();
    let root = doc.blocks()[0];
    let leaf = doc.node(root).unwrap().children()[0];
    let ids = bindings(&[(root, ROOT_PARAGRAPH), (leaf, FIRST_TEXT)]);
    (ids.project(doc).unwrap(), root, leaf)
}

fn insert(root: NodeId, id: NodeId, index: usize, value: &str) -> Edit {
    Edit::InsertNode {
        id,
        parent: Some(root),
        index,
        kind: kind::Text(value.into()).into(),
    }
}

fn replace(node: NodeId, value: &str) -> Edit {
    Edit::ReplaceNodeText {
        node,
        text: value.into(),
    }
}

fn check(view: &Projection, root: NodeId, children: &[NodeId], value: &str) {
    assert_eq!(view.blocks(), &[root]);
    assert_eq!(view.assigned(&ROOT_PARAGRAPH), Some(root));
    assert_eq!(view.node(root).unwrap().children(), children);
    assert_eq!(view.text_content(root).as_deref(), Some(value));
    for &child in children {
        assert_eq!(view.node(child).unwrap().parent(), Some(root));
    }
}

#[test]
fn single_writes_restore_a_hidden_leaf_only_with_its_original_key() {
    let (mut doc, root, leaf) = seeded();
    let fresh = doc.unissued_node_ids().next().unwrap();
    let mut target = Destination::begin(&mut doc, false);
    let ids = bindings(&[(leaf, FIRST_TEXT)]);
    let changes = target.write(vec![replace(leaf, "猫🌱")], &ids).unwrap();
    assert!(matches!(
        changes.changes(),
        [Change::Insert { block, offset: 1, len: 1 }] if *block == root
    ));
    assert!(matches!(
        target.write(vec![replace(root, "bad")], &ids),
        Err(EditError::IncompatibleBlockContents)
    ));
    check(target.view(), root, &[leaf], "猫🌱");

    target
        .write(vec![Edit::RemoveNode(leaf)], &NodeMap::default())
        .unwrap();
    for (id, key) in [(leaf, SECOND), (fresh, FIRST_TEXT)] {
        let wrong = bindings(&[(id, key)]);
        assert!(matches!(
            target.write(vec![insert(root, id, 0, "other")], &wrong),
            Err(EditError::Document(DocumentError::NodeUnavailable(bad))) if bad == id
        ));
        check(target.view(), root, &[], "");
        assert!(target.view().node(leaf).is_none());
        assert_eq!(target.view().assigned(&FIRST_TEXT), Some(leaf));
        assert_eq!(target.view().assigned(&SECOND), None);
        assert_eq!(target.view().unissued_node_ids().next(), Some(fresh));
    }
    target.write(vec![insert(root, leaf, 0, "猫")], &ids).unwrap();
    target.finish(true);
    check(&doc, root, &[leaf], "猫");
    assert_eq!(doc.unissued_node_ids().next(), Some(fresh));
}

#[test]
fn missing_binding_rejects_the_entire_mixed_batch_before_retry() {
    let (mut doc, root, leaf) = seeded();
    let mut fresh = doc.unissued_node_ids();
    let a = fresh.next().unwrap();
    let b = fresh.next().unwrap();
    let mut target = Destination::begin(&mut doc, false);
    let mut ids = bindings(&[(a, SECOND)]);
    let edits = || {
        vec![
            replace(leaf, "猫!"),
            insert(root, a, 1, "🌱"),
            insert(root, b, 2, "水"),
        ]
    };
    assert!(matches!(
        target.write(edits(), &ids),
        Err(EditError::Document(DocumentError::NodeUnavailable(id))) if id == b
    ));
    check(target.view(), root, &[leaf], "猫");
    assert_eq!(target.view().assigned(&SECOND), None);
    assert_eq!(target.view().assigned(&THIRD), None);
    assert_eq!(target.view().unissued_node_ids().next(), Some(a));

    assert!(ids.bind(b, THIRD));
    let changes = target.write(edits(), &ids).unwrap();
    assert_eq!(changes.changes().len(), 3);
    for (i, change) in changes.changes().iter().enumerate() {
        assert!(matches!(change, Change::Insert { block, offset, len: 1 }
            if *block == root && *offset == i + 1));
    }
    // A single destination publishes each successful write immediately.
    target.finish(false);
    check(&doc, root, &[leaf, a, b], "猫!🌱水");
    assert_eq!(doc.assigned(&SECOND), Some(a));
    assert_eq!(doc.assigned(&THIRD), Some(b));
    assert_eq!(doc.unissued_node_ids().next(), fresh.next());
}

#[test]
fn publish_installs_the_visible_map_only_after_the_batch_succeeds() {
    let (mut doc, root, leaf) = seeded();
    let mut fresh = doc.unissued_node_ids();
    let next = fresh.next().unwrap();
    let mut active = NodeMap::default();
    let initial = bindings(&[(root, ROOT_PARAGRAPH), (leaf, FIRST_TEXT)]);
    let empty = publish(&mut doc, false, |t| {
        t.install(&mut active, vec![], initial.clone())
    });
    assert!(matches!(empty, Ok(None)));
    assert_eq!(active, initial);
    check(&doc, root, &[leaf], "猫");
    assert_eq!(doc.unissued_node_ids().next(), Some(next));

    let preview = bindings(&[(root, ROOT_PARAGRAPH), (next, SECOND)]);
    let edits = |index| vec![Edit::RemoveNode(leaf), insert(root, next, index, "犬")];
    let failed = publish(&mut doc, false, |t| {
        t.install(&mut active, edits(1), preview.clone())
    });
    assert!(matches!(
        failed,
        Err(EditError::Document(DocumentError::InvalidIndex { index: 1, len: 0 }))
    ));
    assert_eq!(active, initial);
    check(&doc, root, &[leaf], "猫");
    assert_eq!(doc.assigned(&SECOND), None);
    assert_eq!(doc.unissued_node_ids().next(), Some(next));

    let retry = publish(&mut doc, false, |t| {
        t.install(&mut active, edits(0), preview.clone())
    });
    assert!(matches!(retry, Ok(Some(_))));
    assert_eq!(active, preview);
    check(&doc, root, &[next], "犬");
    assert_eq!(active.local_id(FIRST_TEXT), None);
    assert_eq!(doc.assigned(&FIRST_TEXT), Some(leaf));
    assert_eq!(doc.assigned(&SECOND), Some(next));
    assert_eq!(doc.unissued_node_ids().next(), fresh.next());
}

#[test]
fn late_failure_preserves_the_staged_prefix_until_discard_and_allows_a_clean_retry() {
    let (mut doc, root, leaf) = seeded();
    let mut fresh = doc.unissued_node_ids();
    let a = fresh.next().unwrap();
    let b = fresh.next().unwrap();
    let ids = bindings(&[(leaf, FIRST_TEXT), (a, SECOND), (b, THIRD)]);
    let prepare = |target: &mut Destination<'_>| {
        target.write(vec![replace(leaf, "犬")], &ids).unwrap();
        check(target.view(), root, &[leaf], "犬");
        let changes = target
            .write(vec![Edit::RemoveNode(leaf), insert(root, a, 0, "水")], &ids)
            .unwrap();
        assert!(matches!(
            changes.changes(),
            [
                Change::Delete { block: from, start: 0, end: 1 },
                Change::Insert { block: to, offset: 0, len: 1 }
            ] if *from == root && *to == root
        ));
        check(target.view(), root, &[a], "水");
        assert_eq!(target.view().assigned(&SECOND), Some(a));
        assert_eq!(target.view().assigned(&FIRST_TEXT), Some(leaf));
        assert!(target.view().node(leaf).is_none());
    };
    let finish = |index| vec![replace(a, "火"), insert(root, b, index, "🌿")];
    let mut target = Destination::begin(&mut doc, true);
    prepare(&mut target);
    assert!(matches!(
        target.write(finish(2), &ids),
        Err(EditError::Document(DocumentError::InvalidIndex { index: 2, len: 1 }))
    ));
    check(target.view(), root, &[a], "水");
    assert_eq!(target.view().assigned(&THIRD), None);
    assert_eq!(target.view().unissued_node_ids().next(), Some(b));
    target.finish(false);
    check(&doc, root, &[leaf], "猫");
    assert_eq!(doc.assigned(&SECOND), None);
    assert_eq!(doc.assigned(&THIRD), None);
    assert_eq!(doc.unissued_node_ids().next(), Some(a));

    let mut target = Destination::begin(&mut doc, true);
    prepare(&mut target);
    target.write(finish(1), &ids).unwrap();
    check(target.view(), root, &[a, b], "火🌿");
    target.finish(true);
    check(&doc, root, &[a, b], "火🌿");
    assert_eq!(doc.assigned(&SECOND), Some(a));
    assert_eq!(doc.assigned(&THIRD), Some(b));
    assert_eq!(doc.unissued_node_ids().next(), fresh.next());
    let mut target = Destination::begin(&mut doc, false);
    target.write(vec![insert(root, leaf, 1, "犬")], &ids).unwrap();
    target.finish(true);
    check(&doc, root, &[a, leaf, b], "火犬🌿");
}
