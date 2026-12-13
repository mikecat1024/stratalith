use stratalith_document::builder::{document, paragraph, text};
use stratalith_document::{
    Affinity, BlockSpan, Change, DocumentError, Edit, EditError, NodeId, TextBlockPosition,
    Transaction, kind,
};

fn insert(id: NodeId, block: NodeId, value: &str) -> Edit {
    Edit::InsertNode {
        id,
        parent: Some(block),
        index: 0,
        kind: kind::Text(value.into()).into(),
    }
}

#[test]
fn node_preview_and_regular_preview_agree_on_the_tree_and_ordered_changes() {
    let doc = document([paragraph([text("a🌱")]), paragraph([text("猫")])]).unwrap();
    let first = doc.blocks()[0];
    let second = doc.blocks()[1];
    let kept = doc.node(first).unwrap().children()[0];
    let removed = doc.node(second).unwrap().children()[0];
    let mut ids = doc.unissued_node_ids();
    let fresh = ids.next().unwrap();
    let next = ids.next();
    let batch = || Transaction::new([
        Edit::ReplaceNodeText { node: kept, text: "ae\u{301}🌱".into() },
        Edit::RemoveNode(removed),
        insert(fresh, second, "猫🌱"),
    ]);
    let at = |affinity| TextBlockPosition { block: first, offset: 1, affinity };
    let up = at(Affinity::Upstream);
    let down = at(Affinity::Downstream);
    let before = BlockSpan::new(down, up);
    let after = BlockSpan::new(TextBlockPosition { offset: 3, ..down }, up);

    for (tree, changes) in [batch().stage_nodes(&doc).unwrap(), batch().stage(&doc).unwrap()] {
        assert_eq!(tree.blocks(), &[first, second]);
        assert_eq!(tree.node(first).unwrap().children(), &[kept]);
        assert_eq!(tree.node(second).unwrap().children(), &[fresh]);
        assert_eq!(tree.node(fresh).unwrap().parent(), Some(second));
        assert!(tree.node(removed).is_none());
        assert_eq!(tree.unissued_node_ids().next(), next);
        assert_eq!(tree.text_content(first).as_deref(), Some("ae\u{301}🌱"));
        assert_eq!(tree.text_content(second).as_deref(), Some("猫🌱"));
        assert!(matches!(changes.changes(), [
            Change::Insert { block: a, offset: 1, len: 2 },
            Change::Delete { block: b, start: 0, end: 1 },
            Change::Insert { block: c, offset: 0, len: 2 },
        ] if (*a, *b, *c) == (first, second, second)));
        assert_eq!(changes.map_selection(before).unwrap(), after);
    }
    assert_eq!(doc.text_content(first).as_deref(), Some("a🌱"));
    assert_eq!(doc.node(second).unwrap().children(), &[removed]);
    assert_eq!(doc.text_content(second).as_deref(), Some("猫"));
    assert_eq!(doc.unissued_node_ids().next(), Some(fresh));
}

#[test]
fn node_preview_rejects_retired_ids_and_leaves_fresh_ids_available_for_retry() {
    let mut doc = document([paragraph([text("old")])]).unwrap();
    let root = doc.blocks()[0];
    let old = doc.node(root).unwrap().children()[0];
    Transaction::new([Edit::RemoveNode(old)]).apply(&mut doc, None).unwrap();
    let fresh = doc.unissued_node_ids().next().unwrap();
    let attempt = Transaction::new([insert(fresh, root, "new"), insert(old, root, "old")]);
    assert!(matches!(attempt.stage_nodes(&doc),
        Err(EditError::Document(DocumentError::NodeUnavailable(id))) if id == old));
    assert!(doc.node(root).unwrap().children().is_empty());
    assert!(doc.node(old).is_none());
    assert_eq!(doc.unissued_node_ids().next(), Some(fresh));
    let (retry, _) = Transaction::new([insert(fresh, root, "new")]).stage_nodes(&doc).unwrap();
    assert_eq!(retry.node(root).unwrap().children(), &[fresh]);
}

#[test]
fn node_preview_rejects_a_text_command_after_an_insert_without_publishing_the_insert() {
    let doc = document([paragraph([])]).unwrap();
    let block = doc.blocks()[0];
    let fresh = doc.unissued_node_ids().next().unwrap();
    let batch = || Transaction::new([
        insert(fresh, block, "猫"),
        Edit::InsertText {
            at: TextBlockPosition { block, offset: 1, affinity: Affinity::Upstream },
            text: "🌱".into(),
        },
    ]);
    assert!(matches!(batch().stage_nodes(&doc), Err(EditError::IncompatibleBlockContents)));
    assert!(doc.node(block).unwrap().children().is_empty());
    assert!(doc.node(fresh).is_none());
    assert_eq!(doc.unissued_node_ids().next(), Some(fresh));
    let (regular, _) = batch().stage(&doc).unwrap();
    assert_eq!(regular.text_content(block).as_deref(), Some("猫🌱"));
}
