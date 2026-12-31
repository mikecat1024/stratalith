use std::borrow::Borrow;
use std::fmt::Write as _;
use stratalith_document::kind;

use super::{block_position, tree};
use crate::builder::{
    NodeBuilder, block, document, emphasis, inline, paragraph, strong, text, text_block,
};
use crate::{
    Affinity, BlockKind, BlockSpan, Command, Document, EditorEngine, HeadingLevel, InlineKind,
    ListKind, NodeId, NodeKind, TextBlockPosition,
};

struct Scenario<D = Document> {
    document: D,
    selection: BlockSpan,
}

impl Scenario {
    fn new<'a>(blocks: impl IntoIterator<Item = NodeBuilder<'a, BlockKind>>) -> Self {
        let document = document(blocks).unwrap();
        let last_node = document.walk().last().unwrap();
        let selection = BlockSpan::caret(block_position(last_node.id(), 0));
        Self {
            document,
            selection,
        }
    }

    fn with_selection(mut self, selection: BlockSpan) -> Self {
        self.selection = selection;
        self
    }

    fn position(&self, path: &[usize], offset: usize) -> TextBlockPosition {
        let mut siblings = self.document.blocks();
        let (&index, parents) = path.split_last().expect("a block path cannot be empty");
        for &parent in parents {
            siblings = self.document.node(siblings[parent]).unwrap().children();
        }
        block_position(siblings[index], offset)
    }

    fn at(self, path: &[usize], offset: usize) -> Self {
        let position = self.position(path, offset);
        self.with_selection(BlockSpan::caret(position))
    }

    fn with_caret_affinity(self, affinity: Affinity) -> Self {
        let position = TextBlockPosition {
            affinity,
            ..self.selection.focus()
        };
        self.with_selection(BlockSpan::caret(position))
    }

    fn select(self, path: &[usize], range: std::ops::Range<usize>) -> Self {
        let anchor = self.position(path, range.start);
        let focus = self.position(path, range.end);
        self.with_selection(BlockSpan::new(anchor, focus))
    }
}

impl<D: Borrow<Document>> Scenario<D> {
    fn selection_positions(&self) -> [(usize, usize, Affinity); 2] {
        let document = self.document.borrow();
        [self.selection.anchor(), self.selection.focus()].map(|position| {
            let index = document
                .walk()
                .position(|node| node.id() == position.block)
                .expect("selection block should belong to the document");
            (index, position.offset, position.affinity)
        })
    }

    fn state_lines(&self) -> Vec<String> {
        fn collect_nodes(
            lines: &mut Vec<String>,
            document: &Document,
            nodes: &[NodeId],
            positions: &[(&str, TextBlockPosition)],
            depth: usize,
        ) {
            for &id in nodes {
                let node = document.node(id).unwrap();
                let label = match node.kind() {
                    NodeKind::Paragraph(_) if node.children().is_empty() => {
                        "Paragraph (empty)".into()
                    }
                    kind => format!("{kind:?}"),
                };
                lines.push(format!("{:width$}{label}", "", width = depth * 2));
                collect_nodes(lines, document, node.children(), positions, depth + 1);
                for &(label, position) in positions
                    .iter()
                    .filter(|(_, position)| position.block == id)
                {
                    lines.push(format!(
                        "{:width$}{label} at offset {} ({:?})",
                        "",
                        position.offset,
                        position.affinity,
                        width = (depth + 1) * 2
                    ));
                }
            }
        }

        let document = self.document.borrow();
        let (anchor, focus) = (self.selection.anchor(), self.selection.focus());
        let positions: &[(&str, TextBlockPosition)] = match anchor == focus {
            true => &[("caret", anchor)],
            false => &[("anchor", anchor), ("focus", focus)],
        };
        let mut lines = Vec::new();
        collect_nodes(&mut lines, document, document.blocks(), positions, 0);
        lines
    }

    fn diff(&self, expected: &Scenario<impl Borrow<Document>>) -> String {
        let expected = expected.state_lines();
        let actual = self.state_lines();
        let prefix = expected
            .iter()
            .zip(&actual)
            .take_while(|(a, b)| a == b)
            .count();
        let suffix = expected[prefix..]
            .iter()
            .rev()
            .zip(actual[prefix..].iter().rev())
            .take_while(|(a, b)| a == b)
            .count();

        let mut output = String::from("--- expected\n+++ actual\n");
        for line in &expected[prefix.saturating_sub(4)..prefix] {
            writeln!(output, "  {line}").unwrap();
        }
        for (marker, lines) in [('-', &expected), ('+', &actual)] {
            for line in &lines[prefix..lines.len() - suffix] {
                writeln!(output, "{marker} {line}").unwrap();
            }
        }
        output
    }
}

impl<D: Borrow<Document>, E: Borrow<Document>> PartialEq<Scenario<E>> for Scenario<D> {
    fn eq(&self, other: &Scenario<E>) -> bool {
        tree(self.document.borrow()) == tree(other.document.borrow())
            && self.selection_positions() == other.selection_positions()
    }
}

fn rust_code(code: &str) -> NodeBuilder<'static, BlockKind> {
    block(
        kind::CodeBlock {
            language: Some("rust".into()),
            code: code.into(),
        },
        [],
    )
}

const WEB_URL: &str = "https://example.com/";

fn web_link<'a>(
    children: impl IntoIterator<Item = NodeBuilder<'a, InlineKind>>,
) -> NodeBuilder<'a, InlineKind> {
    inline(
        kind::Link {
            url: WEB_URL.into(),
            title: None,
        },
        children,
    )
}

// In Markdown examples, $$ is the caret, [| is the anchor, and |] is the focus.
mod block_shortcuts;
mod blocks;
mod formatting;
mod headings;
mod inline;
mod links;
mod list_markers;
mod lists;

fn run(input: Scenario, steps: impl IntoIterator<Item = (Command, Scenario)>) {
    let mut editor = EditorEngine::new(input.document, input.selection).unwrap();

    let mut peer = super::empty_editor();
    peer.start_sharing([2; 16]).unwrap();
    editor.start_sharing([1; 16]).unwrap();
    super::receive(&mut peer, &editor);
    assert_eq!(tree(peer.document()), tree(editor.document()));

    for (index, (command, expected)) in steps.into_iter().enumerate() {
        let step = index + 1;

        let result = editor.execute(command, editor.selection(), None);

        let committed = result.unwrap_or_else(|error| panic!("step {step}: {error}"));
        for operation in committed {
            peer.apply_remote(operation).unwrap();
        }

        assert_eq!(
            tree(peer.document()),
            tree(editor.document()),
            "replicated AST after step {step}"
        );
        let actual = Scenario {
            document: editor.document(),
            selection: editor.view().selection_positions(),
        };
        assert!(
            actual == expected,
            "editor state after step {step}\n{}",
            actual.diff(&expected)
        );
    }
}
