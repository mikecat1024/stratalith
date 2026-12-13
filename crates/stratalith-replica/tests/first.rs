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
