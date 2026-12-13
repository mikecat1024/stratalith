use stratalith_document::builder::{block, document, paragraph, strong, text};
use stratalith_document::{
    Affinity, BeforeEditPosition, BlockSpan, Change, Document, DocumentError, Edit, EditError,
    NodeId, NodeKind, PositionError, ProjectedDocument, TextBlockPosition, Transaction, kind,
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
fn subtree_removals_keep_first_capture_order_and_map_both_endpoints() {
    let (mut a, mut b, mut c) = (None, None, None);
    let mut doc = document([
        block(kind::BlockQuote, [
            paragraph([text("猫")]).capture(&mut a),
            block(kind::BlockQuote, [
                paragraph([]).capture(&mut b),
                paragraph([text("🌱e\u{301}")]).capture(&mut c),
            ]),
        ]),
        paragraph([]),
    ])
    .unwrap();
    let (a, b, c) = (a.unwrap(), b.unwrap(), c.unwrap());
    let (root, last) = (doc.blocks()[0], doc.blocks()[1]);
    let at = |block, offset, affinity| TextBlockPosition { block, offset, affinity };
    let original = BlockSpan::new(at(c, 3, Affinity::Upstream), at(a, 1, Affinity::Downstream));
    let mut selection = original;
    let remove = || [Edit::RemoveNode(b), Edit::RemoveNode(root)];
    let before = contents(&doc);
    let next_id = doc.unissued_node_ids().next();
    let all = Transaction::new(remove().into_iter().chain([Edit::RemoveNode(last)]));
    assert!(matches!(
        all.apply(&mut doc, Some(&mut selection)),
        Err(EditError::Position(PositionError::NoCursorPosition(_)))
    ));
    assert_eq!(contents(&doc), before);
    assert_eq!(doc.unissued_node_ids().next(), next_id);
    assert_eq!(selection, original);

    let fallback = at(last, 0, Affinity::Downstream);
    let expected = BlockSpan::new(at(last, 0, Affinity::Upstream), fallback);
    let (_, preview) = Transaction::new(remove()).stage(&doc).unwrap();
    assert_eq!(preview.map_selection(original).unwrap(), expected);
    let applied = Transaction::new(remove()).apply(&mut doc, Some(&mut selection)).unwrap();
    for records in [preview.changes(), applied.changes()] {
        assert_eq!(records.len(), 3);
        for (record, id) in records.iter().zip([b, a, c]) {
            assert!(matches!(record, Change::RemoveBlock { block, into }
                if *block == id && *into == Some(fallback)));
        }
    }
    assert_eq!(doc.blocks(), &[last]);
    assert_eq!(selection, expected);
    selection.validate(&doc).unwrap();
}

#[test]
fn repeated_restoration_maps_from_the_first_cut_and_preserves_affinity() {
    let original = document([paragraph([text("ab")])]).unwrap();
    let root = original.blocks()[0];
    let leaf = original.node(root).unwrap().children()[0];
    let prefix = original.unissued_node_ids().next().unwrap();
    let edit = || {
        Transaction::new([
            insert(prefix, Some(root), 0, kind::Text("猫".into())),
            Edit::RemoveNode(root),
            insert(root, None, 0, kind::Paragraph),
            insert(leaf, Some(root), 0, kind::Text("temporary".into())),
            Edit::RemoveNode(root),
            insert(root, None, 0, kind::Paragraph),
            insert(leaf, Some(root), 0, kind::Text("猫a🌱b".into())),
        ])
    };
    let (preview, changes) = edit().stage(&original).unwrap();
    assert_eq!(preview.text_content(root).as_deref(), Some("猫a🌱b"));
    assert!(matches!(
        changes.changes(),
        [Change::Insert { block: a, offset: 0, len: 1 },
         Change::Insert { block: b, offset: 2, len: 1 }] if *a == root && *b == root
    ));
    let at = |offset, affinity| TextBlockPosition { block: root, offset, affinity };
    let up = at(1, Affinity::Upstream);
    let down = at(1, Affinity::Downstream);
    let left = at(2, Affinity::Upstream);
    let right = at(3, Affinity::Downstream);
    for (p, expected) in [(up, left), (down, right)] {
        let mapped = changes.get_position_after_edits(BeforeEditPosition::from(p)).unwrap();
        assert_eq!(TextBlockPosition::from(mapped), expected);
    }
    for (a, b, x, y) in [(up, down, left, right), (down, up, right, left)] {
        let mut doc = original.clone();
        let mut span = BlockSpan::new(a, b);
        let expected = BlockSpan::new(x, y);
        assert_eq!(changes.map_selection(span).unwrap(), expected);
        edit().apply(&mut doc, Some(&mut span)).unwrap();
        assert_eq!(span, expected);
        assert_eq!(contents(&doc), contents(&preview));
        span.validate(&doc).unwrap();
    }
}

#[test]
fn replacement_in_another_block_does_not_redirect_a_temporarily_removed_selection() {
    let (mut doc, [root, mark, leaf, other]) = tree();
    let other_leaf = doc.node(other).unwrap().children()[0];
    let edit = || Transaction::new([
        Edit::RemoveNode(root),
        Edit::ReplaceNodeText { node: other_leaf, text: "x🪴y".into() },
        insert(root, None, 1, kind::Paragraph),
        insert(mark, Some(root), 0, kind::Strong),
        insert(leaf, Some(mark), 0, kind::Text("猫🌱".into())),
    ]);
    let original = selection(root);
    let mut tracked = original;
    let caret = TextBlockPosition { block: other, offset: 1, affinity: Affinity::Downstream };
    let expected = TextBlockPosition { offset: 2, ..caret };
    let (staged, preview) = edit().stage(&doc).unwrap();
    let mut in_other = BlockSpan::caret(caret);
    edit().apply(&mut doc.clone(), Some(&mut in_other)).unwrap();
    assert_eq!(in_other, BlockSpan::caret(expected));
    let applied = edit().apply(&mut doc, Some(&mut tracked)).unwrap();
    assert_eq!(contents(&doc), contents(&staged));
    assert_eq!(doc.blocks(), &[other, root]);
    assert_eq!(doc.text_content(other).as_deref(), Some("x🪴y"));
    assert_eq!(doc.text_content(root).as_deref(), Some("猫🌱"));
    assert_eq!(tracked, original);
    for changes in [preview, applied] {
        assert_eq!(changes.map_selection(original).unwrap(), original);
        let mapped = changes.get_position_after_edits(BeforeEditPosition::from(caret)).unwrap();
        assert_eq!(TextBlockPosition::from(mapped), expected);
        assert!(matches!(changes.changes(),
            [Change::Insert { block, offset: 1, len: 1 }] if *block == other));
    }
}

#[test]
fn replacement_after_restoration_maps_only_the_final_unicode_diff() {
    let mut doc = document([paragraph([text("猫🌱")])]).unwrap();
    let root = doc.blocks()[0];
    let leaf = doc.node(root).unwrap().children()[0];
    let edit = || Transaction::new([
        Edit::RemoveNode(root),
        insert(root, None, 0, kind::Paragraph),
        insert(leaf, Some(root), 0, kind::Text("仮".into())),
        Edit::ReplaceNodeText { node: leaf, text: "猫e\u{301}🌱".into() },
    ]);
    let at = |offset, affinity| TextBlockPosition { block: root, offset, affinity };
    let up = at(1, Affinity::Upstream);
    let down = at(1, Affinity::Downstream);
    let original = BlockSpan::new(down, up);
    let expected = BlockSpan::new(at(3, Affinity::Downstream), up);
    let mut tracked = original;
    let (staged, preview) = edit().stage(&doc).unwrap();
    let applied = edit().apply(&mut doc, Some(&mut tracked)).unwrap();
    assert_eq!(contents(&doc), contents(&staged));
    assert_eq!(doc.text_content(root).as_deref(), Some("猫e\u{301}🌱"));
    assert_eq!(tracked, expected);
    for changes in [preview, applied] {
        assert_eq!(changes.map_selection(original).unwrap(), expected);
        for (p, q) in [(down, expected.anchor()), (up, expected.focus())] {
            let mapped = changes.get_position_after_edits(BeforeEditPosition::from(p)).unwrap();
            assert_eq!(TextBlockPosition::from(mapped), q);
        }
        assert!(matches!(changes.changes(),
            [Change::Insert { block, offset: 1, len: 2 }] if *block == root));
    }
}

#[test]
fn a_late_rejected_replacement_rolls_back_the_move_and_other_text_changes() {
    let (mut doc, [root, mark, leaf, other]) = tree();
    let other_leaf = doc.node(other).unwrap().children()[0];
    let fresh = doc.unissued_node_ids().next().unwrap();
    let before = contents(&doc);
    let mut tracked = selection(root);
    let edit = || Transaction::new([
        Edit::RemoveNode(root),
        Edit::ReplaceNodeText { node: other_leaf, text: "変更".into() },
        insert(root, None, 1, kind::Paragraph),
        insert(mark, Some(root), 0, kind::Strong),
        insert(leaf, Some(mark), 0, kind::Text("猫🌱".into())),
        insert(fresh, None, 2, kind::Paragraph),
        Edit::ReplaceNodeText { node: mark, text: "invalid".into() },
    ]);
    assert!(matches!(edit().stage(&doc), Err(EditError::IncompatibleBlockContents)));
    assert!(matches!(
        edit().apply(&mut doc, Some(&mut tracked)),
        Err(EditError::IncompatibleBlockContents)
    ));
    assert_eq!(tracked, selection(root));
    assert_eq!(contents(&doc), before);
    assert_eq!(doc.unissued_node_ids().next(), Some(fresh));
}

#[test]
fn a_new_nested_destination_can_replace_every_original_text_block() {
    let mut doc = document([paragraph([text("猫🌱")]), paragraph([])]).unwrap();
    let (first, second) = (doc.blocks()[0], doc.blocks()[1]);
    let mut ids = doc.unissued_node_ids();
    let quote = ids.next().unwrap();
    let nested = ids.next().unwrap();
    let at = |block, offset, affinity| TextBlockPosition { block, offset, affinity };
    let anchor = at(second, 0, Affinity::Downstream);
    let focus = at(first, 2, Affinity::Upstream);
    let mut span = BlockSpan::new(anchor, focus);
    let remove = || [Edit::RemoveNode(first), Edit::RemoveNode(second)];
    let (_, preview) = Transaction::new(remove()).stage(&doc).unwrap();
    assert!(matches!(
        preview.map_selection(span),
        Err(PositionError::NoCursorPosition(id)) if id == second
    ));
    for p in [anchor, focus] {
        assert!(matches!(
            preview.get_position_after_edits(BeforeEditPosition::from(p)),
            Err(PositionError::NoCursorPosition(id)) if id == p.block
        ));
    }
    let retry = Transaction::new(remove().into_iter().chain([
        insert(quote, None, 0, kind::BlockQuote),
        insert(nested, Some(quote), 0, kind::Paragraph),
    ]));
    retry.apply(&mut doc, Some(&mut span)).unwrap();
    assert_eq!(span.anchor(), at(nested, 0, anchor.affinity));
    assert_eq!(span.focus(), at(nested, 0, focus.affinity));
    span.validate(&doc).unwrap();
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
fn projection_restores_nested_ids_interleaved_with_new_nodes_atomically() {
    let doc = document([
        block(kind::BlockQuote, [paragraph([text("猫🌱")])]),
        paragraph([text("keep")]),
    ])
    .unwrap();
    let mut expected = contents(&doc);
    let quote = doc.blocks()[0];
    let para = doc.node(quote).unwrap().children()[0];
    let leaf = doc.node(para).unwrap().children()[0];
    let mut unissued = doc.unissued_node_ids();
    let other = unissued.next().unwrap();
    let fresh = unissued.next().unwrap();
    let child = unissued.next().unwrap();
    let ids: Vec<_> = doc
        .walk()
        .map(|node| node.id())
        .chain([other, fresh, child])
        .collect();
    let key = |id| ids.iter().position(|&node| node == id);
    let mut view = ProjectedDocument::new(doc, key).unwrap();
    view.apply(Transaction::new([Edit::RemoveNode(quote)]), key)
        .unwrap();
    let add_other = Transaction::new([insert(other, None, 1, kind::Paragraph)]);
    view.apply(add_other, key).unwrap();
    let hidden = contents(&view);
    assert_eq!(view.unissued_node_ids().next(), Some(fresh));

    let batch = |id, parent| {
        Transaction::new([
            insert(quote, None, 0, kind::BlockQuote),
            insert(fresh, None, 3, kind::Paragraph),
            insert(id, Some(parent), 0, kind::Paragraph),
            insert(child, Some(fresh), 0, kind::Text("追加".into())),
            insert(leaf, Some(para), 0, kind::Text("猫🌱".into())),
        ])
    };
    for (id, parent, error) in [
        (other, quote, DocumentError::NodeUnavailable(other)),
        (para, other, DocumentError::InvalidChild { parent: other }),
    ] {
        assert!(matches!(
            view.apply(batch(id, parent), key),
            Err(EditError::Document(actual)) if actual == error
        ));
        assert_eq!(contents(&view), hidden);
        assert_eq!(view.unissued_node_ids().next(), Some(fresh));
        for absent in [quote, para, leaf, fresh, child] {
            assert!(view.node(absent).is_none());
        }
        for (k, &node) in ids.iter().enumerate() {
            let assigned = (node != fresh && node != child).then_some(node);
            assert_eq!(view.assigned(&k), assigned);
        }
    }

    view.apply(batch(para, quote), key).unwrap();
    expected.extend([
        (other, None, kind::Paragraph.into()),
        (fresh, None, kind::Paragraph.into()),
        (child, Some(fresh), kind::Text("追加".into()).into()),
    ]);
    assert_eq!(contents(&view), expected);
    assert_eq!(view.unissued_node_ids().next(), unissued.next());
    for (k, &id) in ids.iter().enumerate() {
        assert_eq!(view.assigned(&k), Some(id));
    }
}

#[test]
fn projection_rejects_general_edits_in_reservation_order_without_claiming_ids() {
    let doc = document([paragraph([])]).unwrap();
    let root = doc.blocks()[0];
    let before = contents(&doc);
    let mut ids = doc.unissued_node_ids();
    let first = ids.next().unwrap();
    let second = ids.next().unwrap();
    let mut view = ProjectedDocument::new(doc, |_| Some('a')).unwrap();

    for key in ['a', 'b'] {
        let tx = Transaction::new([
            insert(first, None, 1, kind::Paragraph),
            Edit::WrapInQuote(root),
            insert(second, None, 2, kind::Paragraph),
        ]);
        let result = view.apply(tx, |_| Some(key));
        if key == 'a' {
            unavailable(result, first);
        } else {
            assert!(matches!(result, Err(EditError::IncompatibleBlockContents)));
        }
        assert_eq!(contents(&view), before);
        assert_eq!(view.unissued_node_ids().next(), Some(first));
        assert_eq!(view.assigned(&'a'), Some(root));
        assert_eq!(view.assigned(&'b'), None);
    }
}

#[test]
fn projection_moves_a_subtree_and_reports_only_the_final_text_change() {
    let (doc, [root, mark, leaf, other]) = tree();
    let ids: Vec<_> = doc.walk().map(|node| node.id()).collect();
    let key = |id| ids.iter().position(|&node| node == id);
    let fresh = doc.unissued_node_ids().next();
    let mut view = ProjectedDocument::new(doc, key).unwrap();
    let tx = Transaction::new([
        Edit::RemoveNode(root),
        insert(root, None, 1, kind::Paragraph),
        insert(mark, Some(root), 0, kind::Strong),
        insert(leaf, Some(mark), 0, kind::Text("仮".into())),
        Edit::ReplaceNodeText {
            node: leaf,
            text: "猫雪🌱".into(),
        },
    ]);
    let changes = view.apply(tx, key).unwrap();
    assert!(matches!(
        changes.changes(),
        [Change::Insert { block, offset: 1, len: 1 }] if *block == root
    ));
    assert_eq!(view.blocks(), &[other, root]);
    assert_eq!(view.text_content(root).as_deref(), Some("猫雪🌱"));
    assert_eq!(view.unissued_node_ids().next(), fresh);
    for (k, &id) in ids.iter().enumerate() {
        assert_eq!(view.assigned(&k), Some(id));
    }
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
