use stratalith_core::builder::{
    block, document, emphasis, inline, paragraph, strong, text, text_block,
};
use stratalith_core::{
    Affinity, BlockSpan, Command, Document, EditorEngine, HeadingLevel, ListKind, NodeKind,
    TextBlockPosition, kind,
};
use stratalith_document::{Edit, Transaction, binary};

// The five u32 words are two (block, offset) pairs and the affinity flags.
const HEADER: usize = 20;

// Preorder and child counts determine the tree independently of local node IDs.
fn tree(doc: &Document) -> Vec<(&NodeKind, usize)> {
    doc.walk()
        .map(|node| (node.kind(), node.children().len()))
        .collect()
}

fn draft(kind: ListKind) -> Document {
    let link = kind::Link {
        url: "/文?x=1&y=2".into(),
        title: Some(String::new()),
    };
    let list = kind::List { kind, tight: false };
    let content = paragraph([
        strong([text("猫🌱")]),
        strong([text("e\u{301}")]),
        emphasis([text("")]),
        inline(link, [text("参照")]),
    ]);
    document([
        block(list, [block(kind::ListItem, [content])]),
        paragraph([]),
        paragraph([]),
        text_block(kind::Heading { level: HeadingLevel::H6 }, []),
        block(
            kind::CodeBlock {
                language: Some("rust".into()),
                code: "α\r\nβ\0".into(),
            },
            [],
        ),
    ])
    .unwrap()
}

fn nested(doc: &Document, affinity: Affinity) -> TextBlockPosition {
    let item = doc.node(doc.blocks()[0]).unwrap().children()[0];
    TextBlockPosition {
        block: doc.node(item).unwrap().children()[0],
        offset: 2,
        affinity,
    }
}

#[test]
fn snapshot_preserves_draft_structure_and_directional_endpoints() {
    use Affinity::{Downstream, Upstream};

    let doc = draft(ListKind::Ordered { start: 17 });
    let body = binary::encode(&doc).unwrap();
    for (anchor, focus, flags) in [
        (Downstream, Downstream, 0),
        (Upstream, Downstream, 1),
        (Downstream, Upstream, 2),
        (Upstream, Upstream, 3),
    ] {
        for reverse in [false, true] {
            let span = |doc: &Document| {
                let heading = |affinity| TextBlockPosition {
                    block: doc.blocks()[3],
                    offset: 0,
                    affinity,
                };
                if reverse {
                    BlockSpan::new(heading(anchor), nested(doc, focus))
                } else {
                    BlockSpan::new(nested(doc, anchor), heading(focus))
                }
            };
            let editor = EditorEngine::new(doc.clone(), span(&doc)).unwrap();
            let bytes = editor.snapshot().unwrap();
            // Block ordinals count the list and its item before the paragraph.
            let words = if reverse {
                [5, 0, 2, 2, flags]
            } else {
                [2, 2, 5, 0, flags]
            };
            let mut expected: Vec<_> = words.into_iter().flat_map(u32::to_le_bytes).collect();
            expected.extend(&body);
            assert_eq!(bytes, expected);

            let reopened = EditorEngine::from_snapshot(&bytes).unwrap();
            assert_eq!(tree(reopened.document()), tree(&doc));
            assert_eq!(
                reopened.view().selection_positions(),
                span(reopened.document())
            );
            assert_eq!(reopened.snapshot().unwrap(), bytes);
        }
    }
}

#[test]
fn malformed_snapshots_leave_the_open_draft_and_undo_history_intact() {
    let doc = draft(ListKind::Ordered { start: 17 });
    let caret = BlockSpan::caret(nested(&doc, Affinity::Downstream));
    let mut editor = EditorEngine::new(doc, caret).unwrap();
    let before = editor.snapshot().unwrap();
    editor
        .execute(Command::InsertText("!".into()), editor.selection(), None)
        .unwrap();
    let bytes = editor.snapshot().unwrap();

    for n in 0..bytes.len() {
        assert!(EditorEngine::from_snapshot(&bytes[..n]).is_err(), "length {n}");
    }
    for (word, value) in [
        (0, 0u32),
        (0, u32::MAX),
        (1, u32::MAX),
        (2, u32::MAX),
        (3, u32::MAX),
        (4, 4),
    ] {
        let mut bad = bytes.clone();
        bad[4 * word..4 * word + 4].copy_from_slice(&value.to_le_bytes());
        assert!(EditorEngine::from_snapshot(&bad).is_err(), "word {word} = {value}");
    }

    let payload = &bytes[HEADER..];
    let reject = |corrupted: &[u8]| {
        assert!(binary::decode(corrupted).is_err());
        let bad = [&bytes[..HEADER], corrupted].concat();
        assert!(EditorEngine::from_snapshot(&bad).is_err());
    };
    reject(&[payload, &[0]].concat());
    // Neither the root count nor the first list's child count can fit the input.
    for count_at in [0, 10] {
        let mut bad = payload.to_vec();
        bad[count_at..count_at + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        reject(&bad);
    }
    let cat = payload
        .windows("猫".len())
        .position(|w| w == "猫".as_bytes())
        .unwrap();
    // Unknown tag, paragraph directly inside a list, and malformed UTF-8.
    for (i, value) in [(4, 255), (14, 0), (cat, 255)] {
        let mut bad = payload.to_vec();
        bad[i] = value;
        reject(&bad);
    }

    assert_eq!(editor.snapshot().unwrap(), bytes);
    editor
        .execute(Command::Undo, editor.selection(), None)
        .unwrap();
    assert_eq!(editor.snapshot().unwrap(), before);
    let mut reopened = EditorEngine::from_snapshot(&bytes).unwrap();
    reopened
        .execute(Command::Undo, reopened.selection(), None)
        .unwrap();
    assert_eq!(reopened.snapshot().unwrap(), bytes);
}

#[test]
fn list_tight_flag_accepts_only_zero_and_one() {
    // The tag follows the root count. Only ordered lists store a start number.
    for (kind, flag_at) in [(ListKind::Bullet, 5), (ListKind::Ordered { start: 17 }, 9)] {
        let doc = draft(kind);
        let caret = BlockSpan::caret(nested(&doc, Affinity::Upstream));
        let mut bytes = EditorEngine::new(doc, caret).unwrap().snapshot().unwrap();
        for flag in 0..=u8::MAX {
            bytes[HEADER + flag_at] = flag;
            let body = binary::decode(&bytes[HEADER..]);
            let editor = EditorEngine::from_snapshot(&bytes);
            assert_eq!(body.is_ok(), flag <= 1, "tight = {flag}");
            assert_eq!(editor.is_ok(), flag <= 1, "tight = {flag}");
            if let Ok(reopened) = editor {
                assert_eq!(reopened.snapshot().unwrap(), bytes);
            }
        }
    }
}

#[test]
fn document_and_editor_round_trip_through_2048_nested_quotes() {
    const DEPTH: usize = 2048;
    let mut doc = Document::new();
    let mut parent = None;
    let mut ids = doc.unissued_node_ids();
    let kinds = std::iter::repeat_n(NodeKind::from(kind::BlockQuote), DEPTH)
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

    let bytes = binary::encode(&doc).unwrap();
    let reopened = binary::decode(&bytes).unwrap();
    assert_eq!(reopened.walk().count(), DEPTH + 2);
    assert_eq!(tree(&reopened), tree(&doc));
    assert_eq!(binary::encode(&reopened).unwrap(), bytes);
    assert!(binary::decode(&bytes[..bytes.len() - 1]).is_err());

    let caret = |doc: &Document| {
        BlockSpan::caret(TextBlockPosition {
            block: doc.walk().nth(DEPTH).unwrap().id(),
            offset: 1,
            affinity: Affinity::Upstream,
        })
    };
    let selection = caret(&reopened);
    let editor = EditorEngine::new(reopened, selection).unwrap();
    let snapshot = editor.snapshot().unwrap();
    let restored = EditorEngine::from_snapshot(&snapshot).unwrap();
    assert_eq!(tree(restored.document()), tree(&doc));
    assert_eq!(
        restored.view().selection_positions(),
        caret(restored.document())
    );
    assert_eq!(restored.snapshot().unwrap(), snapshot);
}

#[test]
fn reversed_selection_tracks_block_order_when_ids_are_reassigned() {
    let mut doc = document([paragraph([text("猫🌱")])]).unwrap();
    let old = doc.blocks()[0];
    let inline = doc.node(old).unwrap().children()[0];
    let mut fresh = doc.unissued_node_ids();
    let first = fresh.next().unwrap();
    let missing = fresh.next().unwrap();
    Transaction::new([Edit::InsertNode {
        id: first,
        parent: None,
        index: 0,
        kind: kind::Paragraph.into(),
    }])
    .apply(&mut doc, None)
    .unwrap();

    assert_eq!(binary::block_ordinal(&doc, first), Some(0));
    assert_eq!(binary::block_ordinal(&doc, old), Some(1));
    assert_eq!(binary::block_ordinal(&doc, missing), None);
    assert_eq!(binary::block_ordinal(&doc, inline), None);
    assert_eq!(binary::block_at_ordinal(&doc, 2), None);
    assert_eq!(binary::block_at_ordinal(&doc, usize::MAX), None);
    let span = |doc: &Document| {
        BlockSpan::new(
            TextBlockPosition {
                block: doc.blocks()[1],
                offset: 2,
                affinity: Affinity::Upstream,
            },
            TextBlockPosition {
                block: doc.blocks()[0],
                offset: 0,
                affinity: Affinity::Downstream,
            },
        )
    };
    let selection = span(&doc);
    let editor = EditorEngine::new(doc, selection).unwrap();
    let bytes = editor.snapshot().unwrap();
    let reopened = EditorEngine::from_snapshot(&bytes).unwrap();
    assert_ne!(reopened.document().blocks(), editor.document().blocks());
    assert_eq!(reopened.view().selection_positions(), span(reopened.document()));
    assert_eq!(reopened.snapshot().unwrap(), bytes);
}

#[test]
fn undo_redo_recovers_the_complete_cross_block_draft() {
    // The WASM host checks the same snapshots, including the affinity bits.
    let doc = document([
        paragraph([]),
        paragraph([]),
        text_block(kind::Heading { level: HeadingLevel::H2 }, []),
        paragraph([text("猫🌱")]),
    ])
    .unwrap();
    let span = BlockSpan::new(
        TextBlockPosition {
            block: doc.blocks()[3],
            offset: 1,
            affinity: Affinity::Downstream,
        },
        TextBlockPosition {
            block: doc.blocks()[0],
            offset: 0,
            affinity: Affinity::Upstream,
        },
    );
    let bytes = EditorEngine::new(doc, span).unwrap().snapshot().unwrap();
    let mut editor = EditorEngine::from_snapshot(&bytes).unwrap();
    let ids = editor.document().blocks().to_vec();
    let result = document([paragraph([text("👋🌱")])]).unwrap();
    let caret = BlockSpan::caret(TextBlockPosition {
        block: result.blocks()[0],
        offset: 1,
        affinity: Affinity::Upstream,
    });
    let replaced = EditorEngine::new(result, caret).unwrap().snapshot().unwrap();

    editor
        .execute(Command::InsertText("👋".into()), editor.selection(), None)
        .unwrap();
    assert_eq!(editor.snapshot().unwrap(), replaced);
    for _ in 0..2 {
        editor.execute(Command::Undo, editor.selection(), None).unwrap();
        assert_eq!(editor.snapshot().unwrap(), bytes);
        assert_eq!(editor.document().blocks(), ids);
        editor.execute(Command::Redo, editor.selection(), None).unwrap();
        assert_eq!(editor.snapshot().unwrap(), replaced);
    }
}

#[test]
fn structural_prefixes_reopen_with_their_mapped_endpoints() {
    use Affinity::{Downstream, Upstream};

    let mut doc = document([paragraph([text("猫🌱")])]).unwrap();
    let original = doc.blocks()[0];
    let leaf = doc.node(original).unwrap().children()[0];
    let first = doc.unissued_node_ids().next().unwrap();
    let selection = |block, anchor, focus| {
        BlockSpan::new(
            TextBlockPosition { block, offset: anchor, affinity: Downstream },
            TextBlockPosition { block, offset: focus, affinity: Upstream },
        )
    };
    let mut span = selection(original, 1, 1);
    let check = |doc: &Document, span, ordinal: usize, anchor, focus| {
        assert_eq!(span, selection(doc.blocks()[ordinal], anchor, focus));
        let bytes = EditorEngine::new(doc.clone(), span).unwrap().snapshot().unwrap();
        let reopened = EditorEngine::from_snapshot(&bytes).unwrap();
        assert_eq!(tree(reopened.document()), tree(doc));
        assert_eq!(
            reopened.view().selection_positions(),
            selection(reopened.document().blocks()[ordinal], anchor, focus)
        );
        assert_eq!(reopened.snapshot().unwrap(), bytes);
        bytes
    };

    let initial = check(&doc, span, 0, 1, 1);
    let remove = || Transaction::new([Edit::RemoveNode(original)]);
    assert!(remove().apply(&mut doc, Some(&mut span)).is_err());
    assert_eq!(check(&doc, span, 0, 1, 1), initial);

    let insert = |id, parent, index, kind| Edit::InsertNode { id, parent, index, kind };
    let changes = Transaction::new([
        Edit::RemoveNode(original),
        insert(first, None, 0, kind::Paragraph.into()),
        insert(original, None, 1, kind::Paragraph.into()),
        insert(leaf, Some(original), 0, kind::Text("仮".into()).into()),
        Edit::ReplaceNodeText { node: leaf, text: "猫文🌱".into() },
    ])
    .apply(&mut doc, Some(&mut span))
    .unwrap();
    assert_eq!(span, changes.map_selection(selection(original, 1, 1)).unwrap());
    let saved = check(&doc, span, 1, 2, 1);

    let replace = |node| Transaction::new([Edit::ReplaceNodeText {
        node,
        text: "猫文e\u{301}🌱".into(),
    }]);
    assert!(replace(original).apply(&mut doc, Some(&mut span)).is_err());
    assert_eq!(check(&doc, span, 1, 2, 1), saved);
    replace(leaf).apply(&mut doc, Some(&mut span)).unwrap();
    check(&doc, span, 1, 4, 1);

    remove().apply(&mut doc, Some(&mut span)).unwrap();
    let empty = check(&doc, span, 0, 0, 0);
    assert!(replace(leaf).apply(&mut doc, Some(&mut span)).is_err());
    assert_eq!(check(&doc, span, 0, 0, 0), empty);
}
