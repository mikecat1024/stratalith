use stratalith_core::builder::{block, document, emphasis, inline, paragraph, strong, text};
use stratalith_core::{Affinity, BlockSpan, EditorEngine, TextBlockPosition, kind};

#[test]
fn local_handles_preserve_both_endpoints_at_leaf_and_block_boundaries() {
    let mut nested = None;
    let image = kind::Image {
        url: "/cat".into(),
        title: None,
    };
    let mixed = paragraph([
        text(""),
        strong([text("猫🌱"), emphasis([text("e\u{301}")])]),
        inline(image, [text("skipped description")]),
        inline(kind::SoftBreak, []),
        inline(kind::Code("文β".into()), []),
        inline(kind::HardBreak, []),
        inline(kind::InlineHtml("<br>".into()), []),
        text(""),
    ]);
    let code = |value: &str| {
        block(
            kind::CodeBlock {
                language: None,
                code: value.into(),
            },
            [],
        )
    };
    let doc = document([
        paragraph([text(format!("{}🌱", "β".repeat(1024)))]),
        block(kind::BlockQuote, [mixed.capture(&mut nested)]),
        paragraph([]),
        paragraph([text(""), strong([text("")])]),
        code(""),
        code("x🌱\n"),
    ])
    .unwrap();
    let [long, _, empty, blank, empty_code, source] = *doc.blocks().first_chunk::<6>().unwrap();
    let initial = BlockSpan::caret(TextBlockPosition {
        block: empty,
        offset: 0,
        affinity: Affinity::Downstream,
    });
    let editor = EditorEngine::new(doc, initial).unwrap();
    let view = editor.view();

    let mut points = Vec::new();
    let mut add = |block, offset| {
        for affinity in [Affinity::Upstream, Affinity::Downstream] {
            points.push(TextBlockPosition { block, offset, affinity });
        }
    };
    for offset in [0, 1, 1023, 1024, 1025] {
        add(long, offset);
    }
    for (block, width) in [
        (nested.unwrap(), 10),
        (empty, 0),
        (blank, 0),
        (empty_code, 0),
        (source, 3),
    ] {
        for offset in 0..=width {
            add(block, offset);
        }
    }

    // Include coincident endpoints with distinct affinities and backwards ranges.
    for &anchor in &points {
        for &focus in &points {
            let span = BlockSpan::new(anchor, focus);
            let handle = view.track_selection(span).unwrap();
            assert_eq!(view.resolve_selection(handle).unwrap(), span);
        }
    }
    assert_eq!(view.selection_positions(), initial);
}

#[test]
fn rejecting_a_foreign_selection_preserves_typing_undo_and_redo() {
    use std::time::Duration;
    use stratalith_core::Command::{InsertText, Redo, Undo};
    use stratalith_document::PositionError;

    let doc = document([paragraph([])]).unwrap();
    let start = BlockSpan::caret(TextBlockPosition {
        block: doc.blocks()[0],
        offset: 0,
        affinity: Affinity::Downstream,
    });
    let mut editor = EditorEngine::new(doc, start).unwrap();
    let empty = editor.snapshot().unwrap();

    let reject = |editor: &mut EditorEngine| {
        let own = editor.selection();
        let bytes = editor.snapshot().unwrap();
        let other = EditorEngine::from_snapshot(&bytes).unwrap();
        assert_eq!(
            other.view().selection_positions(),
            editor.view().selection_positions()
        );
        assert!(matches!(
            editor.set_selection(other.selection()),
            Err(PositionError::ForeignEndpoint)
        ));
        assert_eq!(editor.selection(), own);
        assert_eq!(editor.snapshot().unwrap(), bytes);
    };
    let apply = |editor: &mut EditorEngine, command, time| {
        let changes = editor.execute(command, editor.selection(), time).unwrap();
        assert!(!changes.is_empty());
    };

    apply(&mut editor, InsertText("x".into()), None);
    let first = editor.snapshot().unwrap();
    apply(&mut editor, InsertText("猫".into()), Some(Duration::ZERO));
    reject(&mut editor);
    apply(
        &mut editor,
        InsertText("🌱".into()),
        Some(Duration::from_millis(100)),
    );
    let typed = editor.snapshot().unwrap();

    // Both timed insertions undo together. The untimed insertion remains undoable.
    apply(&mut editor, Undo, None);
    assert_eq!(editor.snapshot().unwrap(), first);
    reject(&mut editor);
    apply(&mut editor, Undo, None);
    assert_eq!(editor.snapshot().unwrap(), empty);
    reject(&mut editor);
    apply(&mut editor, Redo, None);
    assert_eq!(editor.snapshot().unwrap(), first);
    apply(&mut editor, Redo, None);
    assert_eq!(editor.snapshot().unwrap(), typed);
}
