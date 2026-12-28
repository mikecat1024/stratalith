use super::{EditorEngine, Selection, view::first_caret};
use crate::{Affinity, BlockSpan, Document, NodeId, TextBlockPosition};
use stratalith_document::binary;

fn blocks(document: &Document) -> impl Iterator<Item = NodeId> + '_ {
    document
        .walk()
        .filter(|node| node.kind().is_block())
        .map(|node| node.id())
}

impl EditorEngine {
    /// Stores the document and the selection, including its direction and affinities.
    /// Reopening starts a fresh editing session with an empty undo history.
    ///
    /// ```
    /// use stratalith_core::{builder::*, Affinity, BlockSpan, EditorEngine, TextBlockPosition};
    /// let doc = document([paragraph([text("draft")])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 3, affinity: Affinity::Downstream };
    /// let editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
    ///
    /// let bytes = editor.snapshot();
    /// let reopened = EditorEngine::from_snapshot(&bytes)?;
    ///
    /// assert_eq!(reopened.view().selection_positions().focus().offset, 3);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn snapshot(&self) -> Vec<u8> {
        let index = |id| {
            let i = blocks(self.document())
                .position(|b| b == id)
                .expect("live selection");
            u32::try_from(i).expect("block index must fit in u32")
        };
        let header = match self.selection() {
            Selection::Block(range) => {
                let [a, b] = self
                    .view()
                    .resolve_blocks(range)
                    .expect("live block selection");
                [index(a), 0, index(b), 0, 4]
            }
            Selection::Text(_) => {
                let span = self.view().selection_positions();
                let (a, b) = (span.anchor(), span.focus());
                let affinity = u32::from(a.affinity == Affinity::Upstream)
                    | (u32::from(b.affinity == Affinity::Upstream) << 1);
                let offset = |n| u32::try_from(n).expect("offset must fit in u32");
                [
                    index(a.block),
                    offset(a.offset),
                    index(b.block),
                    offset(b.offset),
                    affinity,
                ]
            }
        };
        let mut bytes: Vec<_> = header.into_iter().flat_map(u32::to_le_bytes).collect();
        bytes.extend(binary::encode(self.document()));
        bytes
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
        let (words, _) = bytes.as_chunks::<4>();
        let (header, _) = words
            .split_first_chunk::<5>()
            .ok_or("Incomplete editor snapshot")?;
        let [anchor, start, focus, end, affinity] = *header;
        let mut document = binary::decode(&bytes[size_of_val(header)..])?;
        let affinity = u32::from_le_bytes(affinity);
        // Tag 4 uses the existing preorder indices; whole blocks have no scalar offsets.
        if affinity == 4 && start == [0; 4] && end == [0; 4] {
            let block = |index| {
                blocks(&document)
                    .nth(u32::from_le_bytes(index) as usize)
                    .ok_or("Invalid snapshot block")
            };
            let endpoints = [block(anchor)?, block(focus)?];
            let merged = document.merge_adjacent_bullet_lists();
            let [a, b] = endpoints.map(|id| merged.get(&id).copied().unwrap_or(id));
            let at = first_caret(&document).ok_or("Missing caret destination")?;
            let mut editor =
                Self::new(document, BlockSpan::caret(at)).map_err(|e| e.to_string())?;
            editor.selection = editor
                .view()
                .track_blocks(a, b)
                .map_err(|e| e.to_string())?;
            return Ok(editor);
        }
        if affinity > 3 {
            return Err("Invalid snapshot affinity".into());
        }
        let endpoint = |index, offset, flag| -> Result<_, String> {
            Ok(TextBlockPosition {
                block: blocks(&document)
                    .nth(u32::from_le_bytes(index) as usize)
                    .ok_or("Invalid snapshot block index")?,
                offset: u32::from_le_bytes(offset) as usize,
                affinity: if affinity & flag == 0u32 {
                    Affinity::Downstream
                } else {
                    Affinity::Upstream
                },
            })
        };
        let selection = BlockSpan::new(endpoint(anchor, start, 1)?, endpoint(focus, end, 2)?);
        Self::new(document, selection).map_err(|error| error.to_string())
    }
}
