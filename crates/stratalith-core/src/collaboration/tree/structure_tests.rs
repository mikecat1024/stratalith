//! Unit tests for replay after activity has been resolved. The synthetic
//! histories include unknown keys and edits that admission would reject.
use super::{
    CARET_PARAGRAPH, DocumentEdit, DocumentOperation, FIRST_TEXT, NodeEdit, NodeKind, OperationId,
    PositionError, ROOT_PARAGRAPH, Replica, TextEdit, kind, placement_check, structure::Structure,
};
use crate::collaboration::{ElementId, ElementSpan};

fn id(sequence: u64, operation: u32) -> OperationId {
    OperationId { writer: [8; 16], sequence, operation }
}

fn patch(sequence: u64, edits: Vec<NodeEdit>) -> DocumentOperation {
    DocumentOperation {
        id: id(sequence, 0),
        dependencies: vec![],
        edit: DocumentEdit::Patch(edits),
    }
}

// Select the winning write from the entire prefix without replaying updates.
fn check(state: &Structure, key: OperationId, history: &[(&NodeEdit, bool)]) {
    let seed = match key {
        ROOT_PARAGRAPH => Some(NodeKind::from(kind::Paragraph)),
        FIRST_TEXT => Some(NodeKind::from(kind::Text(String::new()))),
        _ => None,
    };
    let writes = history.iter().filter_map(|&(edit, active)| match edit {
        NodeEdit::Kind { node, kind } if *node == key => Some((kind, active)),
        _ => None,
    });
    let first = writes.clone().next().map(|(kind, _)| kind);
    let winner = writes
        .rev()
        .find_map(|(kind, active)| active.then_some(kind))
        .or(seed.as_ref())
        .or(first);
    let last_mark = history.iter().rev().find_map(|&(edit, active)| match edit {
        NodeEdit::Kind { node, .. } if active && *node == key => Some(false),
        NodeEdit::Remove(node) if active && *node == key => Some(true),
        _ => None,
    });
    let hidden = last_mark.unwrap_or(key == FIRST_TEXT || (seed.is_none() && first.is_some()));
    assert_eq!(state.kinds.get(&key), winner, "{key:?} {history:?}");
    assert_eq!(state.removed.contains(key), hidden, "{key:?} {history:?}");
}

#[test]
fn every_four_edit_history_matches_the_winning_kind_and_last_active_mark() {
    for node in [ROOT_PARAGRAPH, FIRST_TEXT, id(1, 1)] {
        let edits = [
            NodeEdit::Kind {
                node,
                kind: kind::Link { url: "/猫".into(), title: Some("案内".into()) }.into(),
            },
            NodeEdit::Kind {
                node,
                kind: kind::CodeBlock { language: Some("rust".into()), code: "🌱".into() }.into(),
            },
            NodeEdit::Remove(node),
            NodeEdit::Place { node, parent: None, after: None },
        ];
        check(&Structure::seeded(), node, &[]);
        let choices = edits.len() * 2;
        for mut script in 0..choices.pow(4) {
            let mut state = Structure::seeded();
            let mut history = Vec::with_capacity(4);
            for sequence in 1..=4 {
                let edit = &edits[script % edits.len()];
                let active = script % choices >= edits.len();
                script /= choices;
                state.apply(&patch(sequence, vec![edit.clone()]), active);
                history.push((edit, active));
                check(&state, node, &history);
            }
        }
    }
}

#[test]
fn one_patch_can_place_a_child_before_its_parent_and_change_each_mark_in_order() {
    let parent = id(1, 1);
    let child = id(1, 2);
    let writes = patch(1, vec![
        NodeEdit::Place { node: child, parent: Some(parent), after: None },
        NodeEdit::Kind { node: child, kind: kind::Code(String::new()).into() },
        NodeEdit::Kind { node: parent, kind: kind::Paragraph.into() },
        NodeEdit::Remove(child),
        NodeEdit::Place { node: parent, parent: None, after: Some(ROOT_PARAGRAPH) },
        NodeEdit::Kind { node: child, kind: kind::Text(String::new()).into() },
        NodeEdit::Remove(parent),
        NodeEdit::Place { node: child, parent: Some(ROOT_PARAGRAPH), after: Some(FIRST_TEXT) },
    ]);
    let DocumentEdit::Patch(edits) = &writes.edit else { unreachable!() };
    for active in [false, true] {
        let mut state = Structure::seeded();
        state.apply(&writes, active);
        let history: Vec<_> = edits.iter().map(|edit| (edit, active)).collect();
        for key in [ROOT_PARAGRAPH, FIRST_TEXT, parent, child] {
            check(&state, key, &history);
        }
        assert_eq!(state.layout.children(None), &[ROOT_PARAGRAPH, parent]);
        let owner = if active { ROOT_PARAGRAPH } else { parent };
        assert_eq!(state.layout.parent(child), Some(Some(owner)));
        if active {
            assert!(state.layout.children(Some(parent)).is_empty());
            assert_eq!(state.layout.children(Some(ROOT_PARAGRAPH)), &[FIRST_TEXT, child]);
        } else {
            assert_eq!(state.layout.children(Some(parent)), &[child]);
            assert_eq!(state.layout.children(Some(ROOT_PARAGRAPH)), &[FIRST_TEXT]);
        }
    }
}

#[test]
fn text_relocation_and_undo_directives_do_not_rewrite_the_structure() {
    let mut state = Structure::seeded();
    let target = id(1, 1);
    let create = patch(1, vec![
        NodeEdit::Kind { node: target, kind: kind::Text(String::new()).into() },
        NodeEdit::Place { node: target, parent: Some(ROOT_PARAGRAPH), after: Some(FIRST_TEXT) },
    ]);
    state.apply(&create, false);
    let before = state.kinds.clone();
    let transfer = patch(2, vec![
        NodeEdit::Text {
            node: target,
            edit: TextEdit::Replace { insert_after: None, deletes: vec![], text: "猫".into() },
        },
        NodeEdit::Relocate {
            from: FIRST_TEXT,
            to: target,
            source: ElementSpan { first: ElementId { insertion: create.id, character: 0 }, last: 0 },
            offset: 0,
        },
    ]);
    state.apply(&transfer, true);
    for (sequence, undone) in [(3, true), (4, false)] {
        let op = DocumentOperation {
            id: id(sequence, 0),
            dependencies: vec![transfer.id],
            edit: DocumentEdit::SetUndone { targets: vec![create.id], undone },
        };
        state.apply(&op, true);
        assert_eq!(state.kinds, before);
        assert!(state.removed.contains(target));
        assert!(state.removed.contains(FIRST_TEXT));
        assert!(!state.removed.contains(ROOT_PARAGRAPH));
        assert_eq!(state.layout.children(Some(ROOT_PARAGRAPH)), &[FIRST_TEXT, target]);
    }
}

#[test]
fn replay_rejects_an_index_entry_missing_from_the_log_instead_of_returning_a_prefix() {
    let mut replica = Replica::try_new().unwrap();
    let first = patch(1, vec![NodeEdit::Remove(ROOT_PARAGRAPH)]);
    replica.apply_to_replica_state(&first).unwrap();
    let missing = id(2, 0);
    // Simulate a broken internal index after a valid structural patch.
    replica.structural_ops.insert((missing.sequence, missing));
    assert!(matches!(
        replica.visible_nodes_from_history(),
        Err(PositionError::UnrepresentableDocument)
    ));
}

#[test]
fn tied_kind_writes_follow_writer_order_across_delivery_undo_and_redo() {
    let change = |writer, kind| DocumentOperation {
        id: OperationId { writer: [writer; 16], ..id(1, 0) },
        dependencies: vec![],
        edit: DocumentEdit::Patch(vec![NodeEdit::Kind { node: ROOT_PARAGRAPH, kind }]),
    };
    let lower = change(1, kind::ThematicBreak.into());
    let higher = change(2, kind::CodeBlock { language: Some("rust".into()), code: String::new() }.into());
    let check = |replica: &Replica, undone| {
        let (visible, kinds, repaired) = replica.visible_nodes_from_history().unwrap();
        assert_eq!(repaired, undone);
        if undone {
            assert_eq!(visible, [(ROOT_PARAGRAPH, None), (CARET_PARAGRAPH, None)]);
            assert_eq!(kinds[&ROOT_PARAGRAPH], NodeKind::from(kind::ThematicBreak));
        } else {
            assert_eq!(visible, [(ROOT_PARAGRAPH, None)]);
            assert!(matches!(kinds[&ROOT_PARAGRAPH], NodeKind::CodeBlock(_)));
        }
    };
    for delivery in [[&lower, &higher], [&higher, &lower]] {
        let mut replica = Replica::try_new().unwrap();
        for op in delivery {
            replica.apply_to_replica_state(op).unwrap();
        }
        check(&replica, false);
        for (sequence, undone) in [(2, true), (3, false)] {
            let op = replica.operation_with_current_dependencies(
                OperationId { sequence, ..higher.id },
                DocumentEdit::SetUndone { targets: vec![higher.id], undone },
            );
            replica.apply_to_replica_state(&op).unwrap();
            check(&replica, undone);
        }
        assert_eq!(replica.structural_ops.len(), 2);
    }
}

#[test]
fn concurrent_text_keeps_a_removed_inline_code_node_visible_until_undone() {
    let mut replica = Replica::try_new().unwrap();
    let create = patch(1, vec![NodeEdit::Kind {
        node: FIRST_TEXT,
        kind: kind::Code(String::new()).into(),
    }]);
    replica.apply_to_replica_state(&create).unwrap();
    let remove = replica.operation_with_current_dependencies(
        id(2, 0),
        DocumentEdit::Patch(vec![NodeEdit::Remove(FIRST_TEXT)]),
    );
    let insert = replica.operation_with_current_dependencies(
        OperationId { writer: [9; 16], ..id(2, 0) },
        DocumentEdit::Patch(vec![NodeEdit::Text {
            node: FIRST_TEXT,
            edit: TextEdit::Replace { insert_after: None, deletes: vec![], text: "🌱".into() },
        }]),
    );
    let visible = |r: &Replica| r.visible_nodes_from_history().unwrap().0;
    replica.apply_to_replica_state(&remove).unwrap();
    assert_eq!(visible(&replica), [(ROOT_PARAGRAPH, None)]);
    replica.apply_to_replica_state(&insert).unwrap();
    assert_eq!(visible(&replica), [(ROOT_PARAGRAPH, None), (FIRST_TEXT, Some(ROOT_PARAGRAPH))]);
    let undo = replica.operation_with_current_dependencies(
        OperationId { sequence: 3, ..insert.id },
        DocumentEdit::SetUndone { targets: vec![insert.id], undone: true },
    );
    replica.apply_to_replica_state(&undo).unwrap();
    assert_eq!(visible(&replica), [(ROOT_PARAGRAPH, None)]);
    assert_eq!(replica.structural_ops.len(), 2);
}

#[test]
fn moving_formatted_content_into_an_image_description_reopens_the_link_context() {
    let [outer, image, style, inner, leaf] = [1, 2, 3, 4, 5].map(|i| id(1, i));
    let link = |url: &str| NodeKind::from(kind::Link { url: url.into(), title: None });
    let rows = [
        (outer, ROOT_PARAGRAPH, None, link("/outer")),
        (image, outer, None, kind::Image { url: "/img".into(), title: None }.into()),
        (style, outer, Some(image), kind::Strong.into()),
        (inner, style, None, link("/inner")),
        (leaf, inner, None, kind::Text(String::new()).into()),
    ];
    let mut edits = Vec::new();
    for (node, parent, after, kind) in rows {
        edits.push(NodeEdit::Kind { node, kind });
        edits.push(NodeEdit::Place { node, parent: Some(parent), after });
    }
    let mut replica = Replica::try_new().unwrap();
    replica.apply_to_replica_state(&patch(1, edits)).unwrap();
    let prefix = [(ROOT_PARAGRAPH, None), (outer, Some(ROOT_PARAGRAPH)), (image, Some(outer))];
    let (visible, kinds, repaired) = replica.visible_nodes_from_history().unwrap();
    assert!(!repaired);
    let mut nested = prefix.to_vec();
    nested.push((style, Some(outer)));
    assert_eq!(visible, nested);
    let permitted = |ancestors: &[OperationId]| {
        kinds[&inner].can_be_placed_under(ancestors.iter().map(|key| &kinds[key]))
    };
    assert!(!permitted(&[style, outer, ROOT_PARAGRAPH]));
    assert!(permitted(&[style, image, outer, ROOT_PARAGRAPH]));

    let mut description = prefix.to_vec();
    description.extend([(style, Some(image)), (inner, Some(style)), (leaf, Some(inner))]);
    for (sequence, parent, after, expected) in [
        (2, image, None, description.clone()),
        (3, outer, Some(image), nested),
        (4, CARET_PARAGRAPH, None, prefix.to_vec()), // No such parent in the layout.
        (5, image, None, description),
    ] {
        let op = replica.operation_with_current_dependencies(
            id(sequence, 0),
            DocumentEdit::Patch(vec![NodeEdit::Place { node: style, parent: Some(parent), after }]),
        );
        replica.apply_to_replica_state(&op).unwrap();
        let (visible, _, repaired) = replica.visible_nodes_from_history().unwrap();
        assert!(!repaired);
        assert_eq!(visible, expected, "sequence {sequence}");
    }
}

#[test]
fn a_deep_link_check_stops_at_the_nearest_boundary_or_missing_kind() {
    const DEPTH: u32 = 8192;
    let mut state = Structure::seeded();
    let boundary = id(1, 1);
    let emphasis = NodeKind::from(kind::Emphasis);
    let link = NodeKind::from(kind::Link { url: "/guide".into(), title: None });
    let image = NodeKind::from(kind::Image { url: "/image".into(), title: None });
    let site = (id(1, DEPTH + 2), Some(id(1, DEPTH + 1)));
    // Build from the leaf up so insertion never walks the whole chain.
    for i in (2..=DEPTH + 1).rev() {
        state.kinds.insert(id(1, i), emphasis.clone());
        assert!(state.layout.place(id(1, i), Some(id(1, i - 1)), None, true));
    }
    assert!(!placement_check::allowed(&state, (site.0, Some(boundary)), &link));
    assert!(placement_check::allowed(&state, site, &link));
    assert!(state.layout.place(boundary, Some(ROOT_PARAGRAPH), None, true));
    for (kind, expected) in [(&link, false), (&image, true)] {
        state.kinds.insert(boundary, kind.clone());
        let chain = std::iter::repeat_n(&emphasis, DEPTH as usize).chain([kind]);
        assert_eq!(link.can_be_placed_under(chain), expected);
        assert_eq!(placement_check::allowed(&state, site, &link), expected);
    }
}
