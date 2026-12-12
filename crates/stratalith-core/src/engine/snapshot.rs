use super::{EditorEngine, snapshot_header};
use crate::{BlockSpan, Document, NodeId, TextBlockPosition};
use stratalith_document::binary;

fn blocks(document: &Document) -> impl Iterator<Item = NodeId> + '_ {
    document
        .walk()
        .filter(|node| node.kind().is_block())
        .map(|node| node.id())
}

impl EditorEngine {
    /// Stores the document and the selection, including its direction and affinities.
    /// An invalid endpoint or a snapshot exceeding the storage limits returns an error.
    /// Reopening starts a fresh editing session with an empty undo history.
    ///
    /// ```
    /// use stratalith_core::{builder::*, Affinity, BlockSpan, EditorEngine, TextBlockPosition};
    /// let doc = document([paragraph([text("draft")])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 3, affinity: Affinity::Downstream };
    /// let editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
    ///
    /// let bytes = editor.snapshot()?;
    /// let reopened = EditorEngine::from_snapshot(&bytes)?;
    ///
    /// assert_eq!(reopened.view().selection_positions().focus().offset, 3);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn snapshot(&self) -> Result<Vec<u8>, String> {
        let selection = self.view().resolve_selection(self.selection())
            .map_err(|error| error.to_string())?;
        let endpoint = |p: TextBlockPosition| {
            let index = blocks(self.document())
                .position(|id| id == p.block)
                .ok_or("Invalid snapshot block index")?;
            Ok::<_, &'static str>((index, p.offset, p.affinity))
        };
        let header = snapshot_header::encode(
            endpoint(selection.anchor())?,
            endpoint(selection.focus())?,
        )
        .ok_or("Snapshot position exceeds u32")?;
        binary::encode_with_prefix(self.document(), &header)
    }

    /// Opens a local draft. A snapshot cannot resume an existing replica's sync history.
    ///
    /// ```
    /// use stratalith_core::EditorEngine;
    /// let truncated = [0; 10];
    ///
    /// let result = EditorEngine::from_snapshot(&truncated);
    ///
    /// assert!(result.is_err());
    /// ```
    pub fn from_snapshot(bytes: &[u8]) -> Result<Self, String> {
        let (anchor, focus, body) = snapshot_header::decode(bytes)?;
        let document = binary::decode(body)?;
        let endpoint = |(index, offset, affinity): snapshot_header::Endpoint| {
            let block = blocks(&document)
                .nth(index)
                .ok_or("Invalid snapshot block index")?;
            Ok::<_, &'static str>(TextBlockPosition { block, offset, affinity })
        };
        let selection = BlockSpan::new(endpoint(anchor)?, endpoint(focus)?);
        Self::new(document, selection).map_err(|error| error.to_string())
    }
}
