use super::id::NodeId;
use crate::builder::{document, paragraph, strong, text};
use crate::{
    Affinity, BlockSpan, Document, DocumentError, Edit, EditError, ListKind, ListTarget,
    TextBlockPosition, Transaction, kind,
};

fn at(block: NodeId, offset: usize) -> TextBlockPosition {
    TextBlockPosition {
        block,
        offset,
        affinity: Affinity::Downstream,
    }
}

fn backward(block: NodeId) -> BlockSpan {
    BlockSpan::new(
        TextBlockPosition {
            affinity: Affinity::Upstream,
            ..at(block, 3)
        },
        at(block, 1),
    )
}

// Document equality deliberately ignores IDs. Include unreachable nodes and
// the allocation counter so a failed edit cannot leak a partial insertion.
fn assert_same(actual: &Document, expected: &Document) {
    assert_eq!(actual.arena.next_id, expected.arena.next_id);
    assert_eq!(actual.blocks(), expected.blocks());
    assert_eq!(actual.arena.nodes.len(), expected.arena.nodes.len());
    for (key, node) in &expected.arena.nodes {
        let other = &actual.arena.nodes[key];
        assert_eq!(other.id(), node.id());
        assert_eq!(other.kind(), node.kind());
        assert_eq!(other.parent(), node.parent());
        assert_eq!(other.children(), node.children());
    }
}

// Exercise every possible point of exhaustion, then leave exactly enough IDs.
#[track_caller]
fn at_limit(
    mut doc: Document,
    original: BlockSpan,
    required: u64,
    transaction: impl Fn() -> Transaction,
) -> (Document, BlockSpan) {
    original.validate(&doc).unwrap();
    for remaining in 0..required {
        doc.arena.next_id = u64::MAX - remaining;
        let before = doc.clone();
        let mut selection = original;
        let exhausted = |error| {
            assert!(
                matches!(
                    error,
                    Some(EditError::Document(DocumentError::NodeIdExhausted))
                ),
                "with {remaining} IDs left, got {error:?}"
            );
        };
        exhausted(transaction().stage(&doc).err());
        assert_same(&doc, &before);
        exhausted(transaction().apply(&mut doc, Some(&mut selection)).err());
        assert_eq!(selection, original);
        assert_same(&doc, &before);
        exhausted(transaction().apply(&mut doc, None).err());
        assert_same(&doc, &before);
    }

    doc.arena.next_id = u64::MAX - required;
    let before = doc.clone();
    let (preview, changes) = transaction().stage(&doc).unwrap();
    assert_same(&doc, &before);
    let mut selection = original;
    transaction().apply(&mut doc, Some(&mut selection)).unwrap();
    assert_same(&doc, &preview);
    assert_eq!(selection, changes.map_selection(original).unwrap());
    selection.validate(&doc).unwrap();
    assert_eq!(doc.arena.next_id, u64::MAX);
    assert_eq!(doc.unissued_node_ids().next(), None);
    (doc, selection)
}

#[test]
fn list_and_item_need_two_ids_even_when_the_block_already_exists() {
    let doc = document([paragraph([text("a猫b")])]).unwrap();
    let block = doc.blocks()[0];
    let (doc, selection) = at_limit(doc, backward(block), 2, || {
        Transaction::new([Edit::WrapInList {
            block,
            list: ListTarget::New(ListKind::Bullet),
        }])
    });
    let list = NodeId(u64::MAX - 2);
    let item = NodeId(u64::MAX - 1);
    assert_eq!(doc.blocks(), &[list]);
    assert_eq!(doc.node(list).unwrap().children(), &[item]);
    assert!(doc.node(item).unwrap().is_kind(kind::ListItem));
    assert_eq!(doc.node(item).unwrap().children(), &[block]);
    assert_eq!(selection, backward(block));
}

#[test]
fn quote_can_use_the_last_id_or_roll_back_a_preceding_text_edit() {
    let doc = document([paragraph([text("a猫b")])]).unwrap();
    let block = doc.blocks()[0];
    let (doc, selection) = at_limit(doc, backward(block), 1, || {
        Transaction::new([
            Edit::InsertText {
                at: at(block, 0),
                text: "😀".into(),
            },
            Edit::WrapInQuote(block),
        ])
    });
    let quote = NodeId(u64::MAX - 1);
    assert_eq!(doc.blocks(), &[quote]);
    assert!(doc.node(quote).unwrap().is_kind(kind::BlockQuote));
    assert_eq!(doc.node(quote).unwrap().children(), &[block]);
    assert_eq!(doc.text_content(block).as_deref(), Some("😀a猫b"));
    assert_eq!(selection.anchor().offset, 4);
    assert_eq!(selection.focus().offset, 2);
}

#[test]
fn splitting_formatted_text_needs_a_paragraph_a_suffix_and_a_wrapper() {
    let doc = document([paragraph([strong([text("a猫b")])])]).unwrap();
    let block = doc.blocks()[0];
    let (doc, selection) = at_limit(doc, backward(block), 3, || {
        Transaction::new([Edit::SplitParagraph(at(block, 1))])
    });
    let right = doc.blocks()[1];
    assert_eq!(doc.text_content(block).as_deref(), Some("a"));
    assert_eq!(doc.text_content(right).as_deref(), Some("猫b"));
    assert_eq!(selection.focus(), at(right, 0));
}

#[test]
fn link_requires_an_id_after_splitting_both_ends() {
    let doc = document([paragraph([text("a猫b")])]).unwrap();
    let block = doc.blocks()[0];
    let (doc, _) = at_limit(doc, backward(block), 3, || {
        Transaction::new([Edit::Link {
            target: BlockSpan::new(at(block, 1), at(block, 2)),
            url: "/cat".into(),
        }])
    });
    let link = doc.node(block).unwrap().children()[1];
    assert_eq!(link, NodeId(u64::MAX - 1));
    assert!(doc.node(link).unwrap().is_kind(kind::Link {
        url: "/cat".into(),
        title: None,
    }));
}

#[test]
fn pasting_needs_ids_for_temporary_nodes_even_when_paragraphs_merge() {
    let doc = document([paragraph([text("a猫b")])]).unwrap();
    let block = doc.blocks()[0];
    let fragment = document([paragraph([text("😀")])]).unwrap();
    let (doc, _) = at_limit(doc, backward(block), 4, || {
        Transaction::new([Edit::InsertFragment {
            target: BlockSpan::caret(at(block, 1)),
            fragment: fragment.clone(),
        }])
    });
    assert_eq!(doc.blocks(), &[block]);
    assert_eq!(doc.text_content(block).as_deref(), Some("a😀猫b"));
}

#[test]
fn exhausted_document_can_still_edit_text_and_move_an_existing_block() {
    let doc = document([paragraph([text("a猫b")]), paragraph([])]).unwrap();
    let block = doc.blocks()[0];
    let empty = doc.blocks()[1];
    let (doc, _) = at_limit(doc, backward(block), 0, || {
        Transaction::new([Edit::InsertText {
            at: at(block, 1),
            text: "😀".into(),
        }])
    });
    assert_eq!(doc.text_content(block).as_deref(), Some("a😀猫b"));
    let caret = BlockSpan::caret(at(empty, 0));
    let (doc, selection) = at_limit(doc, caret, 0, || {
        Transaction::new([
            Edit::RemoveNode(empty),
            Edit::InsertNode {
                id: empty,
                parent: None,
                index: 0,
                kind: kind::Paragraph.into(),
            },
        ])
    });
    assert_eq!(doc.blocks(), &[empty, block]);
    assert_eq!(selection, caret);
}

#[test]
fn explicitly_supplied_ids_still_distinguish_fresh_from_unavailable() {
    let mut doc = document([paragraph([text("a猫b")])]).unwrap();
    let block = doc.blocks()[0];
    let insert = |id| {
        Transaction::new([Edit::InsertNode {
            id,
            parent: None,
            index: 1,
            kind: kind::Paragraph.into(),
        }])
    };
    let last = NodeId(u64::MAX - 1);
    doc.arena.next_id = u64::MAX - 1;
    assert_eq!(doc.unissued_node_ids().next(), Some(last));
    let (preview, _) = insert(last).stage(&doc).unwrap();
    insert(last).apply(&mut doc, None).unwrap();
    assert_same(&doc, &preview);
    assert_eq!(doc.blocks(), &[block, last]);
    Transaction::new([Edit::RemoveNode(last)])
        .apply(&mut doc, None)
        .unwrap();
    assert_eq!(doc.arena.next_id, u64::MAX);
    let before = doc.clone();
    for id in [block, last, NodeId(u64::MAX)] {
        let mut selection = backward(block);
        for error in [
            insert(id).stage(&doc).err(),
            insert(id).apply(&mut doc, Some(&mut selection)).err(),
        ] {
            assert!(matches!(
                error,
                Some(EditError::Document(DocumentError::NodeUnavailable(bad))) if bad == id
            ));
        }
        assert_same(&doc, &before);
        assert_eq!(selection, backward(block));
    }
}

fn insert_projected_paragraph(id: NodeId) -> Transaction {
    Transaction::new([Edit::InsertNode {
        id,
        parent: None,
        index: 0,
        kind: kind::Paragraph.into(),
    }])
}

#[test]
fn dropping_a_projection_stage_keeps_the_last_id_free_and_the_original_binding_hidden() {
    let mut doc = document([paragraph([])]).unwrap();
    let hidden = doc.blocks()[0];
    let last = NodeId(u64::MAX - 1);
    doc.arena.next_id = last.0;
    let mut projection = crate::ProjectedDocument::new(doc, |_| Some(1u64)).unwrap();
    projection.apply(Transaction::new([Edit::RemoveNode(hidden)]), |_| None).unwrap();
    let before = Document::clone(&projection);

    {
        let mut stage = projection.stage();
        stage.apply(insert_projected_paragraph(last), |_| Some(2)).unwrap();
        stage.apply(insert_projected_paragraph(hidden), |_| Some(1)).unwrap();
        assert_eq!(stage.view().blocks(), &[hidden, last]);
        assert_eq!(stage.view().assigned(&2), Some(last));
        assert_eq!(stage.view().unissued_node_ids().next(), None);

        let exhausted = NodeId(u64::MAX);
        let result = stage.apply(insert_projected_paragraph(exhausted), |_| Some(3));
        assert!(matches!(
            result,
            Err(EditError::Document(DocumentError::NodeUnavailable(id))) if id == exhausted
        ));
        assert_eq!(stage.view().assigned(&3), None);
        assert_eq!(stage.view().blocks(), &[hidden, last]);
    }

    assert_same(&projection, &before);
    assert_eq!(projection.assigned(&1), Some(hidden));
    assert_eq!(projection.assigned(&2), None);
    assert_eq!(projection.assigned(&3), None);
    assert_eq!(projection.unissued_node_ids().next(), Some(last));
}

#[test]
fn committing_a_projection_stage_preserves_the_hidden_last_id_for_its_original_key() {
    let mut doc = Document::new();
    let last = NodeId(u64::MAX - 1);
    doc.arena.next_id = last.0;
    let mut projection = crate::ProjectedDocument::<u64>::new(doc, |_| None).unwrap();
    let mut stage = projection.stage();
    stage.apply(insert_projected_paragraph(last), |_| Some(7)).unwrap();
    stage.apply(Transaction::new([Edit::RemoveNode(last)]), |_| None).unwrap();
    stage.commit();

    assert!(projection.node(last).is_none());
    assert_eq!(projection.assigned(&7), Some(last));
    assert_eq!(projection.unissued_node_ids().next(), None);
    let mut stage = projection.stage();
    let wrong_key = stage.apply(insert_projected_paragraph(last), |_| Some(8));
    assert!(matches!(
        wrong_key,
        Err(EditError::Document(DocumentError::NodeUnavailable(id))) if id == last
    ));
    assert!(stage.view().node(last).is_none());
    stage.apply(insert_projected_paragraph(last), |_| Some(7)).unwrap();
    let preview = Document::clone(stage.view());
    stage.commit();

    assert_same(&projection, &preview);
    assert_eq!(projection.blocks(), &[last]);
    assert_eq!(projection.assigned(&7), Some(last));
    assert_eq!(projection.assigned(&8), None);
    assert_eq!(projection.unissued_node_ids().next(), None);
}
