use stratalith_history::ApplyOutcome::{Applied, Duplicate};
use stratalith_replica::text::{
    ApplyError::{ConflictingOperation, InvalidElement, MissingDependency},
    ElementId, ElementSpan, OperationId, TextEdit, TextOperation, TextReplica,
};

const FIRST: OperationId = OperationId { writer: [3; 16], sequence: 1, operation: 0 };

fn replace(after: Option<ElementId>, deletes: Vec<ElementSpan>, text: &str) -> TextOperation {
    TextOperation {
        id: FIRST,
        timestamp: 7,
        edit: TextEdit::Replace { insert_after: after, deletes, text: text.into() },
    }
}

#[test]
fn first_insertion_and_early_undo_keep_the_same_scalar_ids_across_runs() {
    let body = "e\u{301}猫🌱a".repeat(615);
    let insert = replace(None, vec![], &body);
    let undo = TextOperation {
        id: OperationId { sequence: 2, ..FIRST },
        timestamp: 8,
        edit: TextEdit::SetUndone { targets: vec![FIRST], undone: true },
    };
    let check = |replica: &TextReplica, shown: bool| {
        let expected = if shown { body.as_str() } else { "" };
        assert_eq!(replica.text(), expected);
        assert_eq!(replica.visible_len(), expected.chars().count());
        assert_eq!(replica.element_at(replica.visible_len()), None);
        for (i, _) in body.chars().enumerate() {
            let id = ElementId { insertion: FIRST, character: i as u32 };
            let range = if shown { i..i + 1 } else { 0..0 };
            assert_eq!(replica.visible_range_of(id), Some(range));
            assert_eq!(replica.element_at(i), shown.then_some(id));
        }
    };
    let mut local = TextReplica::from_first(&insert).unwrap();
    check(&local, true);
    assert_eq!(local.set_undone(undo.id, 8, &[FIRST], true), Ok(Applied));
    let mut peer = TextReplica::from_first(&undo).unwrap();
    assert_eq!(peer.apply(&insert), Ok(Applied));
    for replica in [&mut local, &mut peer] {
        let hidden = replica.head_revision();
        assert_eq!(replica.apply(&undo), Ok(Duplicate));
        assert_eq!(replica.apply(&insert), Ok(Duplicate));
        assert_eq!(replica.head_revision(), hidden);
        check(replica, false);
        let redo = OperationId { sequence: 3, ..FIRST };
        assert_eq!(replica.set_undone(redo, 9, &[FIRST], false), Ok(Applied));
        assert_eq!(replica.at_revision(&hidden).unwrap().text(), "");
        check(replica, true);
    }
}

#[test]
fn first_reference_error_preserves_the_empty_revision_for_retry() {
    let own = ElementId { insertion: FIRST, character: 0 };
    let missing = ElementId { insertion: OperationId { writer: [4; 16], ..FIRST }, character: 1 };
    let span = |last| ElementSpan { first: missing, last };
    let mut replica = TextReplica::default();
    let initial = replica.head_revision();
    for (op, error) in [
        (replace(Some(own), vec![span(1)], "x"), InvalidElement(own)),
        (replace(Some(missing), vec![span(0)], "x"), MissingDependency(missing.insertion)),
        (replace(Some(own), vec![span(1), span(0)], ""), MissingDependency(missing.insertion)),
        (replace(None, vec![span(0), span(1)], ""), InvalidElement(missing)),
    ] {
        assert_eq!(TextReplica::from_first(&op).err().as_ref(), Some(&error));
        assert_eq!(replica.apply(&op), Err(error));
        assert_eq!(replica.head_revision(), initial);
        assert!(replica.operations().is_empty());
        assert_eq!(replica.visible_range_of(own), None);
        assert_eq!(replica.text(), "");
    }
    let retry = replace(None, vec![], "🦀");
    assert_eq!(replica.apply(&retry), Ok(Applied));
    assert_eq!(replica.element_at(0), Some(own));
    assert_eq!(replica.operations(), &[retry]);
}

#[test]
fn empty_first_edit_ignores_the_anchor_but_retains_it_for_replay() {
    let anchor = ElementId { insertion: FIRST, character: u32::MAX };
    let op = replace(Some(anchor), vec![], "");
    let mut replica = TextReplica::from_first(&op).unwrap();
    assert_eq!(replica.apply(&op), Ok(Duplicate));
    assert_eq!(replica.apply(&replace(None, vec![], "")), Err(ConflictingOperation(FIRST)));
    assert_eq!(replica.operations(), &[op]);
    assert_eq!(replica.visible_range_of(anchor), None);
}

#[test]
fn visible_ranges_follow_split_anchors_and_overlapping_deletions_in_either_delivery_order() {
    let seed = replace(None, vec![], "a猫🌱e\u{301}z");
    let scalar = |insertion, character| ElementId { insertion, character };
    let base = |i| scalar(FIRST, i);
    let sibling = |writer, text| TextOperation {
        id: OperationId { writer: [writer; 16], ..FIRST },
        timestamp: 8,
        ..replace(Some(base(2)), vec![], text)
    };
    let left = sibling(4, "X!");
    let right = sibling(5, "Y");
    let child = TextOperation {
        id: OperationId { writer: [6; 16], ..FIRST },
        timestamp: 9,
        ..replace(Some(scalar(left.id, 0)), vec![], "β")
    };
    let delete = |writer, first, last| TextOperation {
        id: OperationId { writer: [writer; 16], ..FIRST },
        timestamp: 8,
        ..replace(None, vec![ElementSpan { first: base(first), last }], "")
    };
    let front = delete(7, 1, 3);
    let back = delete(8, 2, 5);

    // Equal timestamps put the larger writer first. Each scalar is distinct,
    // so the expected text identifies exactly which IDs contribute a width.
    let order = [
        base(0), base(1), base(2), scalar(right.id, 0), scalar(left.id, 0),
        scalar(child.id, 0), scalar(left.id, 1), base(3), base(4), base(5),
    ];
    let check = |replica: &TextReplica, expected: &str| {
        assert_eq!(replica.text(), expected);
        let mut pos = 0;
        for (id, ch) in order.into_iter().zip("a猫🌱YXβ!e\u{301}z".chars()) {
            let end = pos + usize::from(expected.contains(ch));
            assert_eq!(replica.visible_range_of(id), Some(pos..end), "{id:?} in {expected:?}");
            if end > pos {
                assert_eq!(replica.element_at(pos), Some(id));
            }
            pos = end;
        }
        assert_eq!(pos, expected.chars().count());
        for (op, len) in [(FIRST, 6), (left.id, 2), (right.id, 1), (child.id, 1), (front.id, 0), (back.id, 0)] {
            for character in [len, u32::MAX] {
                assert_eq!(replica.visible_range_of(scalar(op, character)), None);
            }
        }
    };
    for delivery in [
        [&left, &child, &right, &front, &back],
        [&back, &front, &right, &left, &child],
    ] {
        let mut replica = TextReplica::from_first(&seed).unwrap();
        for op in delivery {
            assert_eq!(replica.apply(op), Ok(Applied));
        }
        check(&replica, "aYXβ!");
        for (time, target, undone, expected) in [
            (10, left.id, true, "aYβ"),
            (11, FIRST, true, "Yβ"),
            (12, left.id, false, "YXβ!"),
            (13, FIRST, false, "aYXβ!"),
            (14, front.id, true, "a猫YXβ!"),
            (15, back.id, true, "a猫🌱YXβ!e\u{301}z"),
            (16, front.id, false, "aYXβ!\u{301}z"),
            (17, back.id, false, "aYXβ!"),
        ] {
            let toggle = OperationId { sequence: time, ..FIRST };
            assert_eq!(replica.set_undone(toggle, time, &[target], undone), Ok(Applied));
            check(&replica, expected);
        }
    }
}

#[test]
fn visible_ranges_distinguish_hidden_chunks_on_opposite_sides_of_a_live_child() {
    let body = "文".repeat(1023) + "🌱猫e\u{301}";
    let mut replica = TextReplica::from_first(&replace(None, vec![], &body)).unwrap();
    let base = |character| ElementId { insertion: FIRST, character };
    let child = ElementId { insertion: OperationId { operation: u32::MAX, ..FIRST }, character: 0 };
    assert_eq!(replica.visible_range_of(child), None);
    let insert = TextOperation {
        id: child.insertion,
        timestamp: 8,
        ..replace(Some(base(1024)), vec![], "!")
    };
    assert_eq!(replica.apply(&insert), Ok(Applied));
    for (time, hidden) in [(9, true), (10, false)] {
        let toggle = OperationId { sequence: time, ..FIRST };
        assert_eq!(replica.set_undone(toggle, time, &[FIRST], hidden), Ok(Applied));
        let at = if hidden { 0 } else { 1025 };
        assert_eq!(replica.visible_range_of(child), Some(at..at + 1));
        for (i, _) in body.chars().enumerate() {
            let start = usize::from(i >= 1025) + if hidden { 0 } else { i };
            let end = start + usize::from(!hidden);
            assert_eq!(replica.visible_range_of(base(i as u32)), Some(start..end), "scalar {i}");
        }
        for id in [base(1027), base(u32::MAX), ElementId { character: u32::MAX, ..child }] {
            assert_eq!(replica.visible_range_of(id), None);
        }
    }
}
