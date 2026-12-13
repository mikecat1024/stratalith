use super::{NodeId, NodeMap, OperationId};
use stratalith_document::builder::{document, paragraph, text};

const FIRST: OperationId = OperationId {
    writer: [7; 16],
    sequence: 3,
    operation: 1,
};
const SECOND: OperationId = OperationId {
    operation: 2,
    ..FIRST
};
const OTHER: OperationId = OperationId {
    writer: [8; 16],
    ..FIRST
};

#[test]
fn conflicts_preserve_both_directions_and_leave_free_ids_available() {
    let doc = document([paragraph([text("猫")]), paragraph([])]).unwrap();
    let root = doc.blocks()[0];
    let leaf = doc.node(root).unwrap().children()[0];
    let spare = doc.blocks()[1];
    let mut ids = NodeMap::default();
    assert!(ids.bind(root, FIRST));
    assert!(ids.bind(leaf, SECOND));
    let before = ids.clone();
    assert!(ids.bind(root, FIRST));
    assert_eq!(ids, before);

    for (local, shared) in [(root, OTHER), (spare, SECOND), (root, SECOND)] {
        assert!(!ids.bind(local, shared));
        assert_eq!(ids, before);
        assert_eq!(ids.local_id(OTHER), None);
        assert_eq!(ids.shared_id(spare), None);
    }

    assert!(ids.bind(spare, OTHER));
    let projected = ids.project(doc).unwrap();
    for (local, shared) in [(root, FIRST), (leaf, SECOND), (spare, OTHER)] {
        assert_eq!(ids.shared_id(local), Some(shared));
        assert_eq!(ids.local_id(shared), Some(local));
        assert_eq!(projected.assigned(&shared), Some(local));
    }
    assert_eq!(projected.text_content(root).as_deref(), Some("猫"));
}

#[test]
fn cloned_previews_can_assign_the_same_local_id_independently() {
    let doc = document([paragraph([]), paragraph([])]).unwrap();
    let first = doc.blocks()[0];
    let next = doc.blocks()[1];
    let later = OperationId {
        sequence: 4,
        ..FIRST
    };
    let mut original = NodeMap::default();
    assert!(original.bind(first, FIRST));
    let mut preview = original.clone();
    assert!(preview.bind(next, later));
    assert_eq!(original.shared_id(next), None);
    assert!(original.bind(next, SECOND));
    assert_eq!(preview.local_id(SECOND), None);
    assert_eq!(preview.shared_id(next), Some(later));
    assert_eq!(original.local_id(later), None);
    assert_eq!(original.shared_id(next), Some(SECOND));
    assert_eq!(preview.local_id(FIRST), Some(first));
}

#[test]
fn all_short_binding_sequences_agree_with_a_relation_of_pairs() {
    fn explore(ids: &NodeMap, pairs: &[(NodeId, OperationId)], locals: &[NodeId], left: usize) {
        if left == 0 {
            return;
        }
        let keys = [FIRST, SECOND, OTHER];
        for &local in locals {
            for shared in keys {
                // Every existing pair must agree on both endpoints or neither.
                let allowed = pairs.iter().all(|&(l, s)| (l == local) == (s == shared));
                let mut next = ids.clone();
                assert_eq!(
                    next.bind(local, shared),
                    allowed,
                    "{pairs:?} + ({local:?}, {shared:?})"
                );
                let mut expected = pairs.to_vec();
                if allowed && !pairs.contains(&(local, shared)) {
                    expected.push((local, shared));
                } else {
                    assert_eq!(&next, ids);
                }
                for &id in locals {
                    let key = expected.iter().find(|p| p.0 == id).map(|p| p.1);
                    assert_eq!(next.shared_id(id), key, "{expected:?}");
                }
                for key in keys {
                    let id = expected.iter().find(|p| p.1 == key).map(|p| p.0);
                    assert_eq!(next.local_id(key), id, "{expected:?}");
                }
                explore(&next, &expected, locals, left - 1);
            }
        }
    }

    let doc = document([paragraph([]), paragraph([]), paragraph([])]).unwrap();
    explore(&NodeMap::default(), &[], doc.blocks(), 4);
}
