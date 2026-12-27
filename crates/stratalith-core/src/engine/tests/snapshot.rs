use super::*;

#[test]
fn deep_snapshot_reopens_with_its_selection() {
    let mut doc = Document::new();
    let mut parent = None;
    let mut ids = doc.unissued_node_ids();
    let kinds = std::iter::repeat_n(NodeKind::from(kind::BlockQuote), 512)
        .chain([kind::Paragraph.into(), kind::Text("底🌱".into()).into()]);
    let edits = kinds.map(|kind| {
        let id = ids.next().unwrap();
        let edit = Edit::InsertNode {
            id,
            parent,
            index: 0,
            kind,
        };
        parent = Some(id);
        edit
    });
    Transaction::new(edits).apply(&mut doc, None).unwrap();
    let block = doc.walk().nth(512).unwrap().id();
    let editor = editor_at(doc, block_position(block, 1));
    let bytes = editor.snapshot();

    let restored = EditorEngine::from_snapshot(&bytes).unwrap();

    assert_eq!(tree(restored.document()), tree(editor.document()));
    assert_eq!(restored.view().selection_positions().focus().offset, 1);
    assert_eq!(restored.snapshot(), bytes);
}

#[test]
fn truncated_snapshot_is_rejected() {
    let bytes = empty_editor().snapshot();

    let result = EditorEngine::from_snapshot(&bytes[..bytes.len() - 1]);

    assert!(result.is_err());
}
