use super::{
    CARET_PARAGRAPH, Destination, DocumentError, Edit, EditError, FIRST_TEXT, NodeKind, NodeMap,
    OperationId, PositionError, Projection, ROOT_PARAGRAPH, kind, materialize::Kinds, plan,
};
use std::cell::RefCell;
use stratalith_document::{
    Transaction,
    builder::{block, document, paragraph, text},
};

fn key(operation: u32) -> OperationId {
    OperationId { writer: [4; 16], sequence: 1, operation }
}

#[test]
fn projected_text_preserves_attributes_and_distinguishes_empty_from_missing() {
    let doc = document([paragraph([text("old")])]).unwrap();
    let root = doc.blocks()[0];
    let leaf = doc.node(root).unwrap().children()[0];
    let mut view = Projection::new(doc, |id| {
        Some(if id == root { ROOT_PARAGRAPH } else { FIRST_TEXT })
    })
    .unwrap();
    let [code, link, label, cleared] = [1, 2, 3, 4].map(key);
    let source = CARET_PARAGRAPH;
    let sites = [
        (ROOT_PARAGRAPH, None),
        (FIRST_TEXT, Some(ROOT_PARAGRAPH)),
        (code, Some(ROOT_PARAGRAPH)),
        (link, Some(ROOT_PARAGRAPH)),
        (label, Some(link)),
        (cleared, Some(ROOT_PARAGRAPH)),
        (source, None),
    ];
    let attrs = kind::Link { url: "/猫".into(), title: Some("案内".into()) };
    let program = |s: &str| kind::CodeBlock { language: Some("rust".into()), code: s.into() };
    let kinds = Kinds::from([
        (ROOT_PARAGRAPH, kind::Paragraph.into()),
        (FIRST_TEXT, kind::Text("stale".into()).into()),
        (code, kind::Code("stale".into()).into()),
        (link, attrs.clone().into()),
        (label, kind::Text("保持".into()).into()),
        (cleared, kind::Text("erase".into()).into()),
        (source, program("stale").into()),
        (key(99), kind::Text("hidden".into()).into()),
    ]);
    let reads = RefCell::new(Vec::new());
    let read = |id| {
        reads.borrow_mut().push(id);
        match id {
            FIRST_TEXT => Some("猫🌱e\u{301}".to_owned()),
            k if k == code => Some("変数".to_owned()),
            k if k == label => None,
            k if k == cleared => Some(String::new()),
            k if k == source => Some("let 猫 = 1;\n".to_owned()),
            _ => panic!("unexpected read {id:?}"),
        }
    };
    let (edits, ids) =
        plan::build(&view, &sites, kinds, false, view.unissued_node_ids(), &read).unwrap();
    assert_eq!(reads.into_inner(), [FIRST_TEXT, code, label, cleared, source]);
    assert_eq!(ids.local_id(FIRST_TEXT), Some(leaf));
    assert_eq!(ids.local_id(key(99)), None);
    view.apply(Transaction::new(edits), |id| ids.shared_id(id)).unwrap();
    let actual: Vec<_> = view
        .walk()
        .map(|n| (ids.required(n.id()).unwrap(), n.parent().map(|p| ids.required(p).unwrap())))
        .collect();
    assert_eq!(actual, sites);
    let node = |id| view.node(ids.local_id(id).unwrap()).unwrap();
    assert!(node(FIRST_TEXT).is_kind(kind::Text("猫🌱e\u{301}".into())));
    assert!(node(code).is_kind(kind::Code("変数".into())));
    assert!(node(link).is_kind(attrs));
    assert!(node(label).is_kind(kind::Text("保持".into())));
    assert!(node(cleared).is_kind(kind::Text(String::new())));
    assert!(node(source).is_kind(program("let 猫 = 1;\n")));
}

#[test]
fn repair_supplies_or_overwrites_the_caret_kind_before_reading_text() {
    let doc = document([block(kind::ThematicBreak, [])]).unwrap();
    let old = doc.blocks()[0];
    let view = Projection::new(doc, |_| Some(CARET_PARAGRAPH)).unwrap();
    let stale = Kinds::from([(CARET_PARAGRAPH, kind::Code("stale".into()).into())]);
    for kinds in [Kinds::new(), stale] {
        let sites = [(CARET_PARAGRAPH, None)];
        let (edits, ids) = plan::build(&view, &sites, kinds, true, std::iter::empty(), &|_| {
            panic!("the repaired paragraph has no text field")
        })
        .unwrap();
        assert_eq!(ids.local_id(CARET_PARAGRAPH), Some(old));
        assert!(matches!(
            edits.as_slice(),
            [Edit::RemoveNode(removed), Edit::InsertNode {
                id, parent: None, index: 0, kind: NodeKind::Paragraph(_),
            }] if *removed == old && *id == old
        ));
    }
}

#[test]
fn planning_stops_at_the_first_unresolvable_site() {
    enum Failure {
        MissingKind,
        RepeatedKey,
        MissingParent,
        Exhausted,
        RepeatedId,
    }
    use Failure::*;
    let doc = document([paragraph([])]).unwrap();
    let root = doc.blocks()[0];
    let view = Projection::new(doc, |_| Some(ROOT_PARAGRAPH)).unwrap();
    let [first, bad, later] = [1, 2, 3].map(key);
    let fresh = view.unissued_node_ids().next().unwrap();
    for failure in [MissingKind, RepeatedKey, MissingParent, Exhausted, RepeatedId] {
        let parent = if matches!(failure, MissingParent) { later } else { ROOT_PARAGRAPH };
        let current = if matches!(failure, RepeatedKey) { first } else { bad };
        let sites = [
            (ROOT_PARAGRAPH, None),
            (first, Some(ROOT_PARAGRAPH)),
            (current, Some(parent)),
            (later, Some(ROOT_PARAGRAPH)),
        ];
        let mut kinds = Kinds::from([(ROOT_PARAGRAPH, kind::Paragraph.into())]);
        for id in [first, bad, later] {
            kinds.insert(id, kind::Text(String::new()).into());
        }
        if matches!(failure, MissingKind) {
            kinds.remove(&bad);
        }
        let reads = RefCell::new(Vec::new());
        let read = |id| {
            reads.borrow_mut().push(id);
            Some("新".into())
        };
        let available = if matches!(failure, Exhausted) { 1 } else { 2 };
        let mut supply = [fresh, fresh].into_iter().take(available);
        let result = plan::build(&view, &sites, kinds, false, &mut supply, &read);
        match failure {
            MissingKind | RepeatedKey | MissingParent => {
                assert!(matches!(
                    result,
                    Err(EditError::Position(PositionError::UnrepresentableDocument))
                ));
                assert_eq!(supply.len(), 1);
            }
            Exhausted => assert!(matches!(
                result,
                Err(EditError::Document(DocumentError::NodeIdExhausted))
            )),
            RepeatedId => assert!(matches!(
                result,
                Err(EditError::Document(DocumentError::NodeUnavailable(id))) if id == fresh
            )),
        }
        let expected = match failure {
            MissingKind | RepeatedKey => vec![first],
            _ => vec![first, bad],
        };
        assert_eq!(reads.into_inner(), expected);
        assert_eq!(view.blocks(), &[root]);
        assert_eq!(view.assigned(&first), None);
        assert_eq!(view.unissued_node_ids().next(), Some(fresh));
    }
}

#[test]
fn failed_updates_preserve_bindings_and_retry_uses_the_same_ids_only_once() {
    let doc = document([paragraph([text("旧")])]).unwrap();
    let root = doc.blocks()[0];
    let old = doc.node(root).unwrap().children()[0];
    let mut active = NodeMap::default();
    assert!(active.bind(root, ROOT_PARAGRAPH));
    assert!(active.bind(old, FIRST_TEXT));
    let mut view = active.project(doc).unwrap();
    let original = active.clone();
    let mut supply = view.unissued_node_ids();
    let strong = supply.next().unwrap();
    let leaf = supply.next().unwrap();
    let [style, body] = [1, 2].map(key);
    let sites = [(ROOT_PARAGRAPH, None), (style, Some(ROOT_PARAGRAPH)), (body, Some(style))];
    let update = |view: &mut Projection, active: &mut NodeMap, child: Option<NodeKind>| {
        let mut kinds = Kinds::from([
            (ROOT_PARAGRAPH, kind::Paragraph.into()),
            (style, kind::Strong.into()),
        ]);
        if let Some(kind) = child {
            kinds.insert(body, kind);
        }
        let fresh = view.unissued_node_ids();
        let mut target = Destination::begin(view, false);
        let result = plan::update(&mut target, active, &sites, kinds, false, fresh, &|id| {
            assert_eq!(id, body);
            Some("新🌱".to_owned())
        });
        target.finish(result.is_ok());
        result
    };
    for child in [None, Some(NodeKind::from(kind::Paragraph))] {
        let missing = child.is_none();
        let result = update(&mut view, &mut active, child);
        if missing {
            assert!(matches!(
                result,
                Err(EditError::Position(PositionError::UnrepresentableDocument))
            ));
        } else {
            assert!(matches!(
                result,
                Err(EditError::Document(DocumentError::InvalidChild { parent })) if parent == strong
            ));
        }
        assert_eq!(active, original);
        assert_eq!(view.blocks(), &[root]);
        assert_eq!(view.node(root).unwrap().children(), &[old]);
        assert!(view.node(strong).is_none());
        assert_eq!(view.text_content(root).as_deref(), Some("旧"));
        assert_eq!(view.assigned(&ROOT_PARAGRAPH), Some(root));
        assert_eq!(view.assigned(&FIRST_TEXT), Some(old));
        assert_eq!(view.assigned(&style), None);
        assert_eq!(view.assigned(&body), None);
        assert_eq!(view.unissued_node_ids().next(), Some(strong));
    }

    let valid = Some(NodeKind::from(kind::Text(String::new())));
    assert!(matches!(update(&mut view, &mut active, valid.clone()), Ok(Some(_))));
    assert_eq!(active.local_id(FIRST_TEXT), None);
    assert_eq!(view.assigned(&FIRST_TEXT), Some(old));
    for (key, id) in [(ROOT_PARAGRAPH, root), (style, strong), (body, leaf)] {
        assert_eq!(active.local_id(key), Some(id));
        assert_eq!(view.assigned(&key), Some(id));
    }
    assert_eq!(view.node(root).unwrap().children(), &[strong]);
    assert_eq!(view.node(strong).unwrap().children(), &[leaf]);
    assert_eq!(view.text_content(root).as_deref(), Some("新🌱"));
    let installed = active.clone();
    assert!(matches!(update(&mut view, &mut active, valid), Ok(None)));
    assert_eq!(active, installed);
    assert_eq!(view.text_content(root).as_deref(), Some("新🌱"));
    assert_eq!(view.unissued_node_ids().next(), supply.next());
}
