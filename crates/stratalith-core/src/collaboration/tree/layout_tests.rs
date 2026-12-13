use super::{
    CARET_PARAGRAPH, DocumentEdit, NodeEdit, OperationId, ROOT_PARAGRAPH, Replica, kind,
    layout::Layout, walk::visible,
};

fn id(operation: u32) -> OperationId {
    OperationId {
        writer: [5; 16],
        sequence: 1,
        operation,
    }
}

type Edge = (OperationId, Option<OperationId>);

// Filtering one flat edge list by parent gives sibling order. Detect a
// cycle by searching downwards from the node being moved.
fn reference(
    edges: &mut Vec<Edge>,
    node: OperationId,
    parent: Option<OperationId>,
    after: Option<OperationId>,
    active: bool,
) -> bool {
    if !active && edges.iter().any(|&(n, _)| n == node) {
        return false;
    }
    let mut descendants = vec![node];
    while let Some(current) = descendants.pop() {
        if Some(current) == parent {
            return false;
        }
        for &(child, owner) in edges.iter() {
            if owner == Some(current) {
                descendants.push(child);
            }
        }
    }
    edges.retain(|&(n, _)| n != node);
    let index = edges
        .iter()
        .position(|&(n, p)| p == parent && Some(n) == after)
        .map_or(0, |i| i + 1);
    edges.insert(index, (node, parent));
    true
}

#[test]
fn every_three_step_layout_on_two_nodes_matches_the_edge_list_at_each_prefix() {
    let nodes = [id(1), id(2)];
    let choices = [None, Some(nodes[0]), Some(nodes[1])];
    let mut steps = Vec::new();
    for node in nodes {
        for parent in choices {
            for after in choices {
                for active in [false, true] {
                    steps.push((node, parent, after, active));
                }
            }
        }
    }
    for &a in &steps {
        for &b in &steps {
            for &c in &steps {
                let script = [a, b, c];
                let mut layout = Layout::new();
                let mut edges = Vec::new();
                for (node, parent, after, active) in script {
                    let expected = reference(&mut edges, node, parent, after, active);
                    let accepted = layout.place(node, parent, after, active);
                    assert_eq!(accepted, expected, "{script:?}");
                    for key in nodes {
                        let owner = edges.iter().find(|&&(n, _)| n == key).map(|&(_, p)| p);
                        assert_eq!(layout.parent(key), owner, "{script:?}");
                    }
                    for owner in choices {
                        let children = edges.iter().filter_map(|&(n, p)| (p == owner).then_some(n));
                        let actual = layout.children(owner);
                        assert!(actual.iter().copied().eq(children), "{script:?} {owner:?}");
                    }
                }
            }
        }
    }
}

#[test]
fn an_unplaced_parent_can_gain_children_but_cannot_close_a_cycle() {
    let [root, branch, leaf, sibling] = [id(1), id(2), id(3), id(4)];
    let mut layout = Layout::new();
    assert!(layout.place(leaf, Some(branch), None, false));
    assert_eq!(layout.parent(branch), None);
    assert_eq!(layout.children(Some(branch)), &[leaf]);
    assert!(layout.place(branch, Some(root), None, true));
    assert!(!layout.place(root, Some(leaf), None, true));
    assert_eq!(layout.parent(root), None);
    assert!(layout.children(Some(leaf)).is_empty());

    assert!(layout.place(root, None, None, true));
    assert!(layout.place(sibling, Some(root), Some(branch), true));
    assert!(!layout.place(branch, None, Some(root), false));
    assert_eq!(layout.children(Some(root)), &[branch, sibling]);
    assert!(layout.place(branch, Some(root), Some(sibling), true));
    assert_eq!(layout.children(Some(root)), &[sibling, branch]);
    assert!(layout.place(branch, Some(root), Some(leaf), true));
    assert_eq!(layout.children(Some(root)), &[branch, sibling]);
    assert!(layout.place(branch, None, Some(root), true));
    assert_eq!(layout.parent(branch), Some(None));
    assert_eq!(layout.children(None), &[root, branch]);
    assert_eq!(layout.children(Some(root)), &[sibling]);
    assert_eq!(layout.children(Some(branch)), &[leaf]);
}

#[test]
fn replay_keeps_a_removed_sibling_as_an_insertion_anchor() {
    let mut replica = Replica::try_new().unwrap();
    let hidden = id(1);
    let right = id(2);
    let inserted = OperationId {
        sequence: 3,
        ..id(1)
    };
    let paragraph = |node| NodeEdit::Kind {
        node,
        kind: kind::Paragraph.into(),
    };
    let place = |node, after| NodeEdit::Place {
        node,
        parent: None,
        after: Some(after),
    };
    for (sequence, edits) in [
        (
            1,
            vec![
                paragraph(hidden),
                place(hidden, ROOT_PARAGRAPH),
                paragraph(right),
                place(right, hidden),
            ],
        ),
        (2, vec![NodeEdit::Remove(hidden)]),
        (3, vec![paragraph(inserted), place(inserted, hidden)]),
    ] {
        let op = replica.operation_with_current_dependencies(
            OperationId { sequence, ..id(0) },
            DocumentEdit::Patch(edits),
        );
        replica.apply_to_replica_state(&op).unwrap();
    }
    let mut roots = Vec::new();
    replica
        .visit_visible_nodes_from_history(|key, parent, _| {
            assert_eq!(parent, None);
            roots.push(key);
            Ok(())
        })
        .unwrap();
    assert_eq!(roots, [ROOT_PARAGRAPH, inserted, right]);
}

#[test]
fn deep_reparenting_rechecks_the_path_after_a_subtree_moves() {
    const DEPTH: u32 = 8192;
    let mut layout = Layout::new();
    for i in (2..=DEPTH).rev() {
        assert!(layout.place(id(i), Some(id(i - 1)), None, true));
    }
    assert!(layout.place(id(1), None, None, true));
    assert!(!layout.place(id(1), Some(id(DEPTH)), None, true));
    assert_eq!(layout.children(None), &[id(1)]);
    assert!(layout.children(Some(id(DEPTH))).is_empty());

    assert!(layout.place(id(DEPTH), None, Some(id(1)), true));
    assert!(layout.place(id(1), Some(id(DEPTH)), None, true));
    assert_eq!(layout.children(None), &[id(DEPTH)]);
    assert_eq!(layout.children(Some(id(DEPTH))), &[id(1)]);
    assert!(layout.children(Some(id(DEPTH - 1))).is_empty());
    assert!(!layout.place(id(DEPTH), Some(id(DEPTH - 1)), None, true));
    assert_eq!(layout.parent(id(DEPTH)), Some(None));

    let (sites, repaired) = visible(&layout, |(node, _)| Some(node == id(DEPTH - 1)));
    assert!(!repaired);
    assert_eq!(sites.len(), DEPTH as usize);
    assert_eq!(sites[0], (id(DEPTH), None));
    assert_eq!(sites[1], (id(1), Some(id(DEPTH))));
    for i in 2..DEPTH {
        assert_eq!(sites[i as usize], (id(i), Some(id(i - 1))));
    }
}

#[test]
fn visible_matches_ancestor_filter_for_every_combination_of_pruned_text_and_other_nodes() {
    let [root, left, child, leaf, right, last] = [id(1), id(2), id(3), id(4), id(5), id(6)];
    let mut layout = Layout::new();
    assert!(layout.place(id(7), Some(id(8)), None, true));
    assert!(layout.place(last, None, None, true));
    assert!(layout.place(root, None, None, true));
    assert!(layout.place(right, Some(root), None, true));
    assert!(layout.place(left, Some(root), None, true));
    assert!(layout.place(CARET_PARAGRAPH, Some(root), Some(left), true));
    assert!(layout.place(child, Some(CARET_PARAGRAPH), None, true));
    assert!(layout.place(leaf, Some(child), None, true));

    // Each path lists the indices of the strict ancestors in the full preorder.
    let preorder = [
        (root, None),
        (left, Some(root)),
        (CARET_PARAGRAPH, Some(root)),
        (child, Some(CARET_PARAGRAPH)),
        (leaf, Some(child)),
        (right, Some(root)),
        (last, None),
    ];
    let paths: [&[usize]; 7] = [&[], &[0], &[0], &[0, 2], &[0, 2, 3], &[0], &[]];
    for mut code in 0..3_usize.pow(7) {
        let answers = preorder.map(|_| {
            let answer = [None, Some(false), Some(true)][code % 3];
            code /= 3;
            answer
        });
        let mut visited = Vec::new();
        let mut expected = Vec::new();
        let mut repair = true;
        for (i, site) in preorder.into_iter().enumerate() {
            if paths[i].iter().all(|&j| answers[j].is_some()) {
                visited.push(site);
                if let Some(text) = answers[i] {
                    expected.push(site);
                    repair &= !text;
                }
            }
        }
        if repair {
            expected.retain(|&(node, _)| ![CARET_PARAGRAPH, child, leaf].contains(&node));
            expected.push((CARET_PARAGRAPH, None));
        }

        let calls = std::cell::RefCell::new(Vec::new());
        let result = visible(&layout, |site| {
            calls.borrow_mut().push(site);
            let index = preorder.iter().position(|&x| x == site).expect("reachable site");
            answers[index]
        });
        assert_eq!(calls.into_inner(), visited, "{answers:?}");
        assert_eq!(result, (expected, repair), "{answers:?}");
    }
}

#[test]
fn fallback_creates_a_single_last_root_even_if_the_caret_was_already_a_root() {
    let mut layout = Layout::new();
    let caret = (CARET_PARAGRAPH, None);
    assert_eq!(visible(&layout, |_| unreachable!()), (vec![caret], true));
    assert!(layout.place(CARET_PARAGRAPH, None, None, true));
    assert!(layout.place(id(1), Some(CARET_PARAGRAPH), None, true));
    assert!(layout.place(id(2), None, Some(CARET_PARAGRAPH), true));
    assert_eq!(
        visible(&layout, |_| Some(false)),
        (vec![(id(2), None), caret], true)
    );
}
