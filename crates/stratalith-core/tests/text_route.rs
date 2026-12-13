use stratalith_core::{
    Affinity::{self, Downstream, Upstream},
    BlockSpan, Command, EditorEngine, EditorError, HeadingLevel, NodeId, NodeKind, TextBlockPosition,
    builder::{block, document, paragraph, text, text_block},
    kind,
};
use stratalith_document::{EditError, PositionError};

const BODY: &str = "α猫🌱z";
const URL: &str = "https://example.org/猫";
const MARKUP: &str = "**bold** - _猫_ `🌱`";

fn at(block: NodeId, offset: usize, affinity: Affinity) -> TextBlockPosition {
    TextBlockPosition { block, offset, affinity }
}

fn code_editor() -> (EditorEngine, NodeId) {
    let code = kind::CodeBlock { language: Some("rust".into()), code: BODY.into() };
    let doc = document([block(code, [])]).unwrap();
    let id = doc.blocks()[0];
    let backward = BlockSpan::new(at(id, 3, Upstream), at(id, 1, Downstream));
    (EditorEngine::new(doc, backward).unwrap(), id)
}

fn check_code(editor: &EditorEngine, id: NodeId, expected: &str, selection: BlockSpan) {
    let doc = editor.document();
    assert_eq!(doc.blocks(), &[id]);
    let block = doc.node(id).unwrap();
    assert!(block.children().is_empty());
    assert_eq!(
        block.kind(),
        &NodeKind::CodeBlock(kind::CodeBlock { language: Some("rust".into()), code: expected.into() })
    );
    assert_eq!(editor.view().selection_positions(), selection);
}

fn execute(editor: &mut EditorEngine, command: Command) -> usize {
    editor.execute(command, editor.selection(), None).unwrap().len()
}

#[test]
fn typing_over_a_backward_code_selection_keeps_urls_and_markers_literal() {
    for input in [URL, MARKUP] {
        let (mut editor, id) = code_editor();
        let before = editor.view().selection_positions();
        let after = BlockSpan::caret(at(id, 1 + input.chars().count(), Upstream));
        let expected = format!("α{input}z");

        assert_eq!(execute(&mut editor, Command::InsertText(input.into())), 1);
        check_code(&editor, id, &expected, after);
        assert_eq!(execute(&mut editor, Command::Undo), 1);
        check_code(&editor, id, BODY, before);
        assert_eq!(execute(&mut editor, Command::Redo), 1);
        check_code(&editor, id, &expected, after);
    }
}

#[test]
fn replace_range_undo_restores_the_backward_dispatch_for_partial_and_full_code_edits() {
    for (start, end, input, expected) in [
        (2, 2, URL, format!("α猫{URL}🌱z")),
        (1, 2, MARKUP, format!("α{MARKUP}🌱z")),
        (0, 4, URL, URL.to_owned()),
    ] {
        let (mut editor, id) = code_editor();
        let dispatch = editor.view().selection_positions();
        let range = BlockSpan::new(at(id, end, Upstream), at(id, start, Downstream));
        let target = editor.view().track_selection(range).unwrap();
        let command = Command::ReplaceRange { target, text: input.into() };
        let after = BlockSpan::caret(at(id, start + input.chars().count(), Upstream));

        assert_eq!(execute(&mut editor, command), 1);
        check_code(&editor, id, &expected, after);
        assert_eq!(execute(&mut editor, Command::Undo), 1);
        check_code(&editor, id, BODY, dispatch);
        assert_eq!(execute(&mut editor, Command::Redo), 1);
        check_code(&editor, id, &expected, after);
    }
}

#[test]
fn rejected_and_empty_input_preserve_both_directions_of_history() {
    let (mut editor, id) = code_editor();
    let dispatch = editor.view().selection_positions();
    let start = at(id, 1, Downstream);
    let range = BlockSpan::new(at(id, 2, Upstream), start);
    let target = editor.view().track_selection(range).unwrap();
    let delete = Command::ReplaceRange { target, text: String::new() };
    assert_eq!(execute(&mut editor, delete), 1);
    check_code(&editor, id, "α🌱z", BlockSpan::caret(start));

    let collapsed = Command::ReplaceRange { target: editor.selection(), text: String::new() };
    assert_eq!(execute(&mut editor, collapsed), 0);
    let foreign = code_editor().0.selection();
    let reject = |editor: &mut EditorEngine| {
        let command = Command::ReplaceRange { target: foreign, text: URL.into() };
        assert!(matches!(
            editor.execute(command, editor.selection(), None),
            Err(EditorError::Edit(EditError::Position(PositionError::ForeignEndpoint)))
        ));
    };
    reject(&mut editor);
    check_code(&editor, id, "α🌱z", BlockSpan::caret(start));
    assert_eq!(execute(&mut editor, Command::Undo), 1);
    assert_eq!(execute(&mut editor, Command::InsertText(String::new())), 0);
    reject(&mut editor);
    check_code(&editor, id, BODY, dispatch);
    assert_eq!(execute(&mut editor, Command::Redo), 1);
    check_code(&editor, id, "α🌱z", BlockSpan::caret(start));
}

#[test]
fn inline_blocks_still_turn_urls_and_markers_into_formatting() {
    let heading = kind::Heading { level: HeadingLevel::H2 };
    let doc = document([paragraph([text(BODY)]), text_block(heading, [text("**猫*")])]).unwrap();
    let (p, h) = (doc.blocks()[0], doc.blocks()[1]);
    let label = BlockSpan::new(at(p, 3, Upstream), at(p, 1, Downstream));
    let mut editor = EditorEngine::new(doc, label).unwrap();
    assert_eq!(execute(&mut editor, Command::InsertText(URL.into())), 1);
    let doc = editor.document();
    let link = doc.node(p).unwrap().children()[1];
    assert!(matches!(doc.node(link).unwrap().kind(), NodeKind::Link(k) if k.url == URL));
    assert_eq!(doc.text_content(link).as_deref(), Some("猫🌱"));

    let end = editor.view().track_selection(BlockSpan::caret(at(h, 4, Upstream))).unwrap();
    editor.execute(Command::InsertText("*".into()), end, None).unwrap();
    let doc = editor.document();
    let strong = doc.node(h).unwrap().children()[0];
    assert!(doc.node(strong).unwrap().is_kind(kind::Strong));
    assert_eq!(doc.text_content(h).as_deref(), Some("猫"));
    assert_eq!(editor.view().selection_positions(), BlockSpan::caret(at(h, 1, Downstream)));
}
