use super::{EditorEngine, Replica, Selection};
use crate::collaboration::tree::MappedDocument;
use crate::{BlockSpan, PositionError};

impl Selection {
    pub(super) fn from_positions(
        replica: &Replica,
        document: MappedDocument<'_>,
        positions: BlockSpan,
    ) -> Self {
        Self::capture(replica.session, positions, |p| replica.anchor_for_position(document, p))
    }
}

/// A read of the document and its matching replica state.
pub struct EditorView<'a>(pub(super) &'a EditorEngine);

impl<'a> EditorView<'a> {
    /// Directional coordinates for rendering the editor's current selection.
    pub fn selection_positions(&self) -> BlockSpan {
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
        let replica = &self.0.replica;
        let doc = self.0.document();
        self.0.selection.track(
            replica.session,
            doc,
            self.selection_positions(),
            positions,
            |p| replica.anchor_for_position(MappedDocument::new(doc, &replica.ids), p),
        )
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
        let replica = &self.0.replica;
        selection.resolve(replica.session, |e| replica.resolve_endpoint(self.0.document(), e))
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
        let mixed = Selection {
            anchor: alice.selection().anchor,
            focus: bob.selection().focus,
        };

        let result = alice.view().resolve_selection(mixed);

        assert!(matches!(result, Err(PositionError::ForeignEndpoint)));
    }
}
