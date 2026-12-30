use super::EditorEngine;
use crate::collaboration::{BlockAnchor, Endpoint, MappedDocument, Replica};
use crate::{Affinity, BlockSpan, Document, NodeId, PositionError, TextBlockPosition};

/// Directional endpoints retained across edits in one editor session.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Selection {
    Text(TextSelection),
    Block(BlockSelection),
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct BlockSelection {
    anchor: BlockAnchor,
    focus: BlockAnchor,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct TextSelection {
    anchor: Endpoint,
    focus: Endpoint,
}

pub(super) fn caret_in(doc: &Document, root: NodeId) -> Option<TextBlockPosition> {
    doc.walk()
        .skip_while(|n| n.id() != root)
        .enumerate()
        .take_while(|(i, n)| *i == 0 || n.parent().is_some())
        .find(|(_, n)| n.kind().is_text_block())
        .map(|(_, n)| TextBlockPosition {
            block: n.id(),
            offset: 0,
            affinity: Affinity::Downstream,
        })
}

pub(super) fn first_caret(doc: &Document) -> Option<TextBlockPosition> {
    doc.walk()
        .find(|n| n.kind().is_text_block())
        .map(|n| TextBlockPosition {
            block: n.id(),
            offset: 0,
            affinity: Affinity::Downstream,
        })
}

impl BlockSelection {
    fn resolve(self, replica: &Replica, doc: &Document) -> Result<[NodeId; 2], PositionError> {
        let ids = [
            replica.resolve_block(self.anchor)?,
            replica.resolve_block(self.focus)?,
        ];
        if ids.iter().all(|id| doc.blocks().contains(id)) {
            Ok(ids)
        } else {
            Err(PositionError::InvalidBlockSelection)
        }
    }
}

impl Selection {
    // Both archives have been joined by CRDT identity. Only the session
    // marker changes, including for anchors in currently hidden nodes.
    #[cfg(feature = "collaboration")]
    pub(super) fn in_session(self, replica: &Replica) -> Self {
        match self {
            Self::Text(range) => Self::Text(TextSelection {
                anchor: range.anchor.in_session(replica),
                focus: range.focus.in_session(replica),
            }),
            Self::Block(range) => Self::Block(BlockSelection {
                anchor: range.anchor.in_session(replica),
                focus: range.focus.in_session(replica),
            }),
        }
    }

    pub(super) fn write_anchors(self, out: &mut stratalith_codec::Writer) {
        match self {
            Self::Text(range) => {
                out.write_u8(0);
                range.anchor.write(out);
                range.focus.write(out);
            }
            Self::Block(range) => {
                out.write_u8(1);
                range.anchor.write(out);
                range.focus.write(out);
            }
        }
    }

    pub(super) fn read_anchors(
        replica: &Replica,
        input: &mut stratalith_codec::Reader<'_>,
    ) -> Result<Self, &'static str> {
        if crate::collaboration::operation_format::read_flag(input)? {
            Ok(Self::Block(BlockSelection {
                anchor: replica.read_block(input)?,
                focus: replica.read_block(input)?,
            }))
        } else {
            Ok(Self::Text(TextSelection {
                anchor: replica.read_endpoint(input)?,
                focus: replica.read_endpoint(input)?,
            }))
        }
    }

    pub(super) fn after_projection(self, replica: &Replica, doc: &Document) -> Self {
        if let Self::Block(range) = self
            && range.resolve(replica, doc).is_err()
        {
            return Self::from_positions(
                replica,
                MappedDocument::new(doc, &replica.ids),
                BlockSpan::caret(first_caret(doc).expect("replica has a caret destination")),
            );
        }
        self
    }

    pub(super) fn from_positions(
        replica: &Replica,
        document: MappedDocument<'_>,
        positions: BlockSpan,
    ) -> Self {
        let anchor = replica.anchor_for_position(document, positions.anchor());
        let focus = if positions.anchor() == positions.focus() {
            anchor
        } else {
            replica.anchor_for_position(document, positions.focus())
        };
        Self::Text(TextSelection { anchor, focus })
    }
}

/// A read of the document and its matching replica state.
pub struct EditorView<'a>(pub(super) &'a EditorEngine);

impl<'a> EditorView<'a> {
    /// Capture an inclusive range of top-level blocks. A container includes all its children.
    /// Use the same ID twice to select one block. Inline nodes cannot be selected here.
    ///
    /// ```
    /// use stratalith_core::{builder::*, Affinity, BlockSpan, EditorEngine, Selection, TextBlockPosition};
    /// let doc = document([paragraph([]), paragraph([])])?;
    /// let [a,b] = [doc.blocks()[0], doc.blocks()[1]];
    /// let at = TextBlockPosition { block:a, offset:0, affinity:Affinity::Downstream };
    /// let editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
    /// let view = editor.view();
    ///
    /// let selection = view.track_blocks(b,a)?;
    /// let Selection::Block(range) = selection else { unreachable!() };
    /// let ids = view.resolve_blocks(range)?;
    ///
    /// assert_eq!(ids, [b,a]);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn track_blocks(&self, anchor: NodeId, focus: NodeId) -> Result<Selection, PositionError> {
        let roots = self.0.document().blocks();
        if !roots.contains(&anchor) || !roots.contains(&focus) {
            return Err(PositionError::InvalidBlockSelection);
        }
        Ok(Selection::Block(BlockSelection {
            anchor: self.0.replica.track_block(anchor),
            focus: self.0.replica.track_block(focus),
        }))
    }

    /// Return the current anchor and focus IDs in gesture order. See [Self::track_blocks].
    pub fn resolve_blocks(&self, range: BlockSelection) -> Result<[NodeId; 2], PositionError> {
        range.resolve(&self.0.replica, self.0.document())
    }

    pub(super) fn validate(&self, selection: Selection) -> Result<(), PositionError> {
        match selection {
            Selection::Block(range) => self.resolve_blocks(range).map(|_| ()),
            Selection::Text(_) => self.resolve_selection(selection).map(|_| ()),
        }
    }

    pub(super) fn block_caret(&self, focus: NodeId) -> BlockSpan {
        let doc = self.0.document();
        BlockSpan::caret(
            caret_in(doc, focus)
                .or_else(|| first_caret(doc))
                .expect("editor has a caret"),
        )
    }

    /// Text coordinates, or the caret to restore when leaving block selection.
    pub fn selection_positions(&self) -> BlockSpan {
        if let Selection::Block(range) = self.0.selection {
            let [_, focus] = self.resolve_blocks(range).expect("live selected blocks");
            return self.block_caret(focus);
        }
        self.resolve_selection(self.0.selection)
            .expect("editor owns its selection")
    }

    /// Captures the selected character boundaries so they can be resolved after editing.
    ///
    /// ```
    /// use stratalith_core::{builder::*, Affinity, BlockSpan, EditorEngine, TextBlockPosition};
    /// let doc = document([paragraph([text("ab")])])?;
    /// let start = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    /// let selection = BlockSpan::new(start, TextBlockPosition { offset: 2, ..start });
    /// let editor = EditorEngine::new(doc, BlockSpan::caret(start))?;
    /// let view = editor.view();
    ///
    /// let tracked = view.track_selection(selection)?;
    ///
    /// assert_eq!(view.resolve_selection(tracked)?, selection);
    /// assert_eq!(view.selection_positions(), BlockSpan::caret(start));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn track_selection(&self, positions: BlockSpan) -> Result<Selection, PositionError> {
        if matches!(self.0.selection, Selection::Text(_)) && positions == self.selection_positions()
        {
            return Ok(self.0.selection);
        }
        positions.validate(self.0.document())?;
        Ok(Selection::from_positions(
            &self.0.replica,
            MappedDocument::new(self.0.document(), &self.0.replica.ids),
            positions,
        ))
    }

    fn resolve_endpoint(&self, endpoint: Endpoint) -> Result<TextBlockPosition, PositionError> {
        if !self.0.replica.owns_endpoint(endpoint) {
            return Err(PositionError::ForeignEndpoint);
        }
        Ok(self.0.replica.resolve_endpoint(self.0.document(), endpoint))
    }

    /// Resolves both endpoints in the current document, preserving selection direction.
    /// Resolve the selection again after an edit to obtain its updated coordinates.
    ///
    /// ```
    /// use stratalith_core::{Affinity, TextBlockPosition, BlockSpan, Command, EditorEngine, builder::*};
    /// let doc = document([paragraph([text("abc")])])?;
    /// let at = |offset| TextBlockPosition { block: doc.blocks()[0], offset, affinity: Affinity::Upstream };
    /// let (start, middle, end) = (at(0), at(1), at(3));
    /// let mut editor = EditorEngine::new(doc, BlockSpan::new(end, middle))?;
    /// let saved = editor.selection();
    /// let insert = editor.view().track_selection(BlockSpan::caret(start))?;
    /// editor.execute(Command::InsertText("X".into()), insert, None)?;
    ///
    /// let view = editor.view();
    /// let span = view.resolve_selection(saved)?;
    /// let fragment = editor.document().extract(span)?;
    ///
    /// assert_eq!((span.anchor().offset, span.focus().offset), (4, 2));
    /// assert_eq!(fragment.text_content(fragment.blocks()[0]).as_deref(), Some("bc"));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn resolve_selection(&self, selection: Selection) -> Result<BlockSpan, PositionError> {
        let Selection::Text(selection) = selection else {
            return Err(PositionError::ExpectedTextSelection);
        };
        let anchor = self.resolve_endpoint(selection.anchor)?;
        if selection.anchor == selection.focus {
            return Ok(BlockSpan::caret(anchor));
        }
        Ok(BlockSpan::new(
            anchor,
            self.resolve_endpoint(selection.focus)?,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::tests::empty_editor;

    #[test]
    fn resolving_a_selection_rejects_an_endpoint_from_another_editor() {
        let alice = empty_editor();
        let bob = empty_editor();
        let Selection::Text(a) = alice.selection() else {
            unreachable!()
        };
        let Selection::Text(b) = bob.selection() else {
            unreachable!()
        };
        let mixed = Selection::Text(TextSelection {
            anchor: a.anchor,
            focus: b.focus,
        });

        let result = alice.view().resolve_selection(mixed);

        assert!(matches!(result, Err(PositionError::ForeignEndpoint)));
    }

    fn three_blocks() -> EditorEngine {
        use crate::builder::{document, paragraph, text};
        let doc = document(["first", "middle", "last"].map(|s| paragraph([text(s)]))).unwrap();
        let at = first_caret(&doc).unwrap();
        EditorEngine::new(doc, BlockSpan::caret(at)).unwrap()
    }

    #[test]
    fn inline_nodes_are_not_block_endpoints() {
        let editor = three_blocks();
        let root = editor.document().blocks()[0];
        let inline = editor.document().node(root).unwrap().children()[0];

        let result = editor.view().track_blocks(root, inline);

        assert!(matches!(result, Err(PositionError::InvalidBlockSelection)));
    }

    #[test]
    fn undo_restores_a_backward_block_selection() {
        use crate::Command;
        let mut editor = three_blocks();
        let roots = editor.document().blocks();
        let range = editor.view().track_blocks(roots[2], roots[1]).unwrap();

        editor.execute(Command::Delete, range, None).unwrap();
        let remaining = editor.document().blocks().len();
        editor
            .execute(Command::Undo, editor.selection(), None)
            .unwrap();

        assert_eq!(remaining, 1);
        assert_eq!(editor.selection(), range);
        assert_eq!(editor.document().blocks().len(), 3);
    }

    #[test]
    fn snapshots_preserve_block_direction_and_mode() {
        let mut editor = three_blocks();
        let roots = editor.document().blocks();
        let range = editor.view().track_blocks(roots[1], roots[0]).unwrap();
        editor.set_selection(range).unwrap();

        let restored = EditorEngine::from_snapshot(&editor.snapshot()).unwrap();
        let Selection::Block(range) = restored.selection() else {
            panic!("lost block selection")
        };
        let endpoints = restored.view().resolve_blocks(range).unwrap();

        let roots = restored.document().blocks();
        assert_eq!(endpoints, [roots[1], roots[0]]);
    }

    #[test]
    fn typing_replaces_the_whole_selected_range() {
        let mut editor = three_blocks();
        let roots = editor.document().blocks();
        let range = editor.view().track_blocks(roots[0], roots[1]).unwrap();

        editor
            .execute(crate::Command::InsertText("new".into()), range, None)
            .unwrap();
        let doc = editor.document();

        assert_eq!(doc.blocks().len(), 2);
        assert_eq!(doc.text_content(doc.blocks()[0]).as_deref(), Some("new"));
        assert_eq!(doc.text_content(doc.blocks()[1]).as_deref(), Some("last"));
        assert!(matches!(editor.selection(), Selection::Text(_)));
    }

    #[test]
    fn removing_the_selected_block_remotely_returns_to_text() {
        let mut author = empty_editor();
        let mut peer = empty_editor();
        author.start_sharing([1; 16]).unwrap();
        peer.start_sharing([2; 16]).unwrap();
        author
            .execute(crate::Command::Enter, author.selection(), None)
            .unwrap();
        peer.apply_remote(&author.operations()[0]).unwrap();
        let id = peer.document().blocks()[1];
        let range = peer.view().track_blocks(id, id).unwrap();
        peer.set_selection(range).unwrap();
        let id = author.document().blocks()[1];
        let selected = author.view().track_blocks(id, id).unwrap();
        author
            .execute(crate::Command::Backspace, selected, None)
            .unwrap();

        peer.apply_remote(&author.operations()[1]).unwrap();

        assert!(matches!(peer.selection(), Selection::Text(_)));
        assert_eq!(peer.document().blocks().len(), 1);
        assert!(peer.set_selection(range).is_err());
    }
}
