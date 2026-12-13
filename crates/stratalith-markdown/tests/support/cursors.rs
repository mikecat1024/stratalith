use stratalith_core::{
    Affinity, BlockSpan, Command, Document, EditorEngine, EditorError, NodeId, NodeKind,
    TextBlockPosition,
};
use stratalith_document::{EditError, TextBlock};
use stratalith_markdown::parse;

fn same_tree(a: &Document, b: &Document) -> bool {
    fn nodes(
        doc: &Document,
    ) -> impl Iterator<Item = (NodeId, Option<NodeId>, &[NodeId], &NodeKind)> {
        doc.walk()
            .map(|n| (n.id(), n.parent(), n.children(), n.kind()))
    }
    a.blocks() == b.blocks() && nodes(a).eq(nodes(b))
}

// Exercise complete command dispatch, including paths still outside the proofs.
pub(super) fn exercise(source: &str) {
    let original = parse(source).unwrap();
    let mut positions = Vec::new();
    for node in original.walk() {
        if !node.kind().is_text_block() {
            continue;
        }
        let len = TextBlock::new(&original, node.id()).unwrap().cursor_len();
        for offset in 0..=len {
            let at = TextBlockPosition {
                block: node.id(),
                offset,
                affinity: Affinity::Upstream,
            };

            positions.push(at);
            positions.push(TextBlockPosition {
                affinity: Affinity::Downstream,
                ..at
            });
        }
    }
    for at in positions {
        let mut engine = EditorEngine::new(original.clone(), BlockSpan::caret(at)).unwrap();
        let before = engine.selection();
        for command in [
            Command::InsertText("😀".into()),
            Command::ReplaceRange {
                target: before,
                text: "あ".into(),
            },
            Command::Paste {
                target: before,
                fragment: parse("**x**").unwrap(),
            },
            Command::Enter,
            Command::InsertHardBreak,
            Command::Backspace,
            Command::Delete,
            Command::IndentListItem,
            Command::OutdentListItem,
        ] {
            let paste_into_code = matches!(command, Command::Paste { .. })
                && matches!(
                    original.node(at.block).unwrap().kind(),
                    NodeKind::CodeBlock(_)
                );
            let result = engine.execute(command, before, None);
            let changed = if paste_into_code {
                assert!(matches!(
                    result,
                    Err(EditorError::Edit(EditError::IncompatibleBlockContents))
                ));
                false
            } else {
                !result.unwrap().is_empty()
            };
            let after = engine.selection();
            engine.view().resolve_selection(after).unwrap();
            if changed {
                assert!(!engine.execute(Command::Undo, after, None).unwrap().is_empty());
                assert_eq!(engine.selection(), before);
                assert!(same_tree(&original, engine.document()));
                assert!(!engine.execute(Command::Redo, before, None).unwrap().is_empty());
                assert_eq!(engine.selection(), after);
                engine.view().resolve_selection(after).unwrap();
                assert!(!engine.execute(Command::Undo, after, None).unwrap().is_empty());
            }
            assert_eq!(engine.selection(), before);
            assert!(same_tree(&original, engine.document()));
        }
    }
}
