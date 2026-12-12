use stratalith_core::{
    Affinity, BlockKind, BlockPosition, Command, Document, EditError, EditorEngine, InlineKind,
    NodeId, NodeKind, Selection,
};
use stratalith_markdown::parse;

fn same_tree(a: &Document, b: &Document) -> bool {
    fn nodes(
        doc: &Document,
    ) -> impl Iterator<Item = (NodeId, Option<NodeId>, &[NodeId], &NodeKind)> {
        doc.nodes()
            .map(|n| (n.id(), n.parent(), n.children(), n.kind()))
    }
    a.blocks() == b.blocks() && nodes(a).eq(nodes(b))
}

fn width(doc: &Document, ids: &[NodeId]) -> usize {
    ids.iter()
        .map(|&id| {
            let node = doc.node(id).unwrap();
            match node.kind() {
                NodeKind::Inline(InlineKind::Text(s) | InlineKind::Code(s)) => s.chars().count(),
                NodeKind::Inline(
                    InlineKind::Emphasis | InlineKind::Strong | InlineKind::Link { .. },
                ) => width(doc, node.children()),
                NodeKind::Inline(_) => 1,
                NodeKind::Block(_) => unreachable!(),
            }
        })
        .sum()
}

// Exercise complete command dispatch, including paths still outside the proofs.
pub(super) fn exercise(source: &str) {
    let original = parse(source).unwrap();
    let mut positions = Vec::new();
    for node in original.nodes() {
        let len = match node.kind() {
            NodeKind::Block(BlockKind::Paragraph | BlockKind::Heading { .. }) => {
                width(&original, node.children())
            }
            NodeKind::Block(BlockKind::CodeBlock { code, .. }) => code.chars().count(),
            _ => continue,
        };
        for offset in 0..=len {
            let at = BlockPosition {
                block: node.id(),
                offset,
                affinity: Affinity::Upstream,
            };

            positions.push(at);
            positions.push(BlockPosition {
                affinity: Affinity::Downstream,
                ..at
            });
        }
    }
    let Some(&first) = positions.first() else {
        return;
    };
    let mut engine = EditorEngine::new(parse(source).unwrap(), Selection::caret(first)).unwrap();
    for at in positions {
        let before = Selection::caret(at);
        engine.set_selection(before).unwrap();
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
                    NodeKind::Block(BlockKind::CodeBlock { .. })
                );
            let result = engine.execute(command, before, None);
            let changed = if paste_into_code {
                assert!(matches!(result, Err(EditError::IncompatibleBlockContents)));
                false
            } else {
                result.unwrap()
            };
            let after = engine.selection();
            after.range(engine.document()).unwrap();
            if changed {
                assert!(engine.execute(Command::Undo, after, None).unwrap());
                assert_eq!(engine.selection(), before);
                assert!(same_tree(&original, engine.document()));
                assert!(engine.execute(Command::Redo, before, None).unwrap());
                assert_eq!(engine.selection(), after);
                after.range(engine.document()).unwrap();
                assert!(engine.execute(Command::Undo, after, None).unwrap());
            }
            assert_eq!(engine.selection(), before);
            assert!(same_tree(&original, engine.document()));
        }
    }
}
