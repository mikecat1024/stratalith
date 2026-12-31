use super::{EditorEngine, Selection, view::first_caret};
use crate::collaboration::{ApplyOutcome, DocumentOperation};
use crate::{Affinity, BlockSpan, Document, NodeId, TextBlockPosition};
use stratalith_document::binary;

use deltalith_store::compression::{compress, decompress};

mod checkpoint;
pub(super) mod pages;
pub use pages::CheckpointReader;
#[cfg(feature = "collaboration")]
const BRANCHED: &[u8; 4] = b"STD\x06";
const VERSION: &[u8; 4] = b"STD\x05";
const V2: &[u8; 4] = b"STD\x02";
const V1: &[u8; 4] = b"STD\x01";
const INVALID: &str = "Invalid snapshot history";

// These coordinates refer to the exact prefix before or after the edit.
// Resolve them at that point during replay, before later edits move the anchors.
type Positions = [u32; 5];

#[derive(Clone, Copy)]
pub(super) struct SavedSelection {
    pub(super) live: Selection,
    pub(super) positions: Positions,
}

pub(super) enum LocalEdit {
    Patch {
        before: Option<Positions>,
        after: Positions,
    },
    Toggle,
}

pub(super) fn encode_record(op: &DocumentOperation, local: Option<&LocalEdit>) -> Vec<u8> {
    let mut data = Vec::new();
    match local {
        None => data.push(0),
        Some(LocalEdit::Toggle) => data.push(1),
        Some(LocalEdit::Patch { before, after }) => {
            if let Some(before) = before {
                data.push(2);
                data.extend(before.iter().flat_map(|n| n.to_le_bytes()));
            } else {
                data.push(3);
            }
            data.extend(after.iter().flat_map(|n| n.to_le_bytes()));
        }
    }
    data.extend(op.to_bytes());
    let mut frame = Vec::new();
    if let Some(packed) = compress(&data) {
        frame.push(1);
        frame.extend(packed);
    } else {
        frame.push(0);
        frame.extend(data);
    }
    frame
}

struct Record {
    operation: DocumentOperation,
    local: Option<LocalEdit>,
}

fn take_positions(bytes: &mut &[u8]) -> Result<Positions, &'static str> {
    let (raw, rest) = bytes.split_at_checked(20).ok_or(INVALID)?;
    *bytes = rest;
    let words: &[[u8; 4]; 5] = raw.as_chunks().0.first_chunk().ok_or(INVALID)?;
    Ok(words.map(u32::from_le_bytes))
}

fn decode_record(frame: &[u8]) -> Result<Record, &'static str> {
    let decoded;
    let mut data = match frame.split_first() {
        Some((0, raw)) => raw,
        Some((1, packed)) => {
            decoded = decompress(packed, usize::MAX).ok_or(INVALID)?;
            &decoded[..]
        }
        _ => return Err(INVALID),
    };
    let (&tag, rest) = data.split_first().ok_or(INVALID)?;
    data = rest;
    let local = match tag {
        0 => None,
        1 => Some(LocalEdit::Toggle),
        2 | 3 => Some(LocalEdit::Patch {
            before: (tag == 2).then(|| take_positions(&mut data)).transpose()?,
            after: take_positions(&mut data)?,
        }),
        _ => return Err(INVALID),
    };
    let operation = DocumentOperation::from_bytes(data)?;
    Ok(Record { operation, local })
}

fn blocks(document: &Document) -> impl Iterator<Item = NodeId> + '_ {
    document
        .walk()
        .filter(|node| node.kind().is_block())
        .map(|node| node.id())
}

impl EditorEngine {
    /// Save compressed operations, the selection and local undo/redo groups.
    /// Reopening preserves existing operation IDs and assigns a fresh writer for new edits.
    ///
    /// # Panics
    ///
    /// An editor opened with deferred undo pages must load them before
    /// exporting a standalone snapshot. Use `snapshot_since(0)` to check.
    ///
    /// ```
    /// use stratalith_core::{builder::*, Affinity, TextBlockPosition, EditorEngine, BlockSpan};
    /// let doc = document([paragraph([text("draft")])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 3, affinity: Affinity::Downstream };
    /// let editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
    ///
    /// let bytes = editor.snapshot();
    ///
    /// let reopened = EditorEngine::from_snapshot(&bytes)?;
    /// assert_eq!(reopened.view().selection_positions().focus().offset, 3);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn snapshot(&self) -> Vec<u8> {
        self.snapshot_since(0)
            .expect("standalone snapshots require all undo pages")
    }

    /// Replace the 28-byte snapshot header and append the remaining bytes to a
    /// saved prefix of this same log. Zero creates a full checkpoint. The last four header bytes are the total
    /// operation count (little-endian). An index beyond the log or inside a
    /// restored checkpoint returns None.
    ///
    /// ```
    /// use stratalith_core::{builder::*, Affinity, TextBlockPosition, EditorEngine, BlockSpan, Command};
    /// let doc = document([paragraph([text("draft")])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 3, affinity: Affinity::Downstream };
    /// let mut editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
    /// let mut saved = editor.snapshot();
    /// editor.execute(Command::Enter, editor.selection(), None)?;
    ///
    /// let update = editor.snapshot_since(1).unwrap();
    ///
    /// saved[..28].copy_from_slice(&update[..28]);
    /// saved.extend(&update[28..]);
    /// let restored = EditorEngine::from_snapshot(&saved)?;
    ///
    /// assert_eq!(restored.view_bytes(), editor.view_bytes());
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn snapshot_since(&self, first: usize) -> Option<Vec<u8>> {
        let log = &self.replica.log;
        let mut bytes = VERSION.to_vec();
        bytes.extend(self.selection_bytes());
        bytes.extend(u32::try_from(log.len()).ok()?.to_le_bytes());
        if first == 0 {
            self.write_pages(&mut bytes, 0, 0)?;
            return Some(bytes);
        }
        if first < self.checkpoint_len {
            return None;
        }
        log.visit_suffix(first, |op| {
            let frame = encode_record(op, self.journal.get(&op.id));
            bytes.extend(u32::try_from(frame.len()).ok()?.to_le_bytes());
            bytes.extend(frame);
            Some(())
        })?;
        Some(bytes)
    }

    /// Replace only the changed pages of a saved checkpoint. Supply zero
    /// for a new store, otherwise the operation count of the durable base.
    /// The first eight bytes give the number of operation and undo pages to
    /// keep, as little-endian u32s. The remaining bytes have the snapshot
    /// layout with those two page prefixes omitted.
    ///
    /// ```
    /// use stratalith_core::{builder::*, Affinity, TextBlockPosition, EditorEngine, BlockSpan};
    /// let doc = document([paragraph([])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    /// let editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
    ///
    /// let update = editor.checkpoint_update(0).unwrap();
    ///
    /// assert_eq!(&update[8..], editor.snapshot());
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn checkpoint_update(&self, previous: usize) -> Option<Vec<u8>> {
        if previous > self.operation_count() {
            return None;
        }
        let operations = previous / crate::collaboration::archive::WIDTH;
        let undo = if previous == 0 || previous != self.checkpoint_len {
            0
        } else {
            self.history.clean
        };
        let mut bytes = Vec::new();
        bytes.extend(u32::try_from(operations).ok()?.to_le_bytes());
        bytes.extend(u32::try_from(undo).ok()?.to_le_bytes());
        bytes.extend(VERSION);
        bytes.extend(self.selection_bytes());
        bytes.extend(u32::try_from(self.operation_count()).ok()?.to_le_bytes());
        self.write_pages(&mut bytes, operations, undo)?;
        Some(bytes)
    }

    /// After the storage transaction commits, release earlier incremental
    /// annotations. This does not discard undo groups or replicated operations.
    /// A failed or aborted storage transaction must not call this method.
    ///
    /// ```
    /// use stratalith_core::{builder::*, Affinity, TextBlockPosition, EditorEngine, BlockSpan};
    /// let doc = document([paragraph([text("a")])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    /// let mut editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
    /// let checkpoint = editor.checkpoint_update(0).unwrap();
    ///
    /// editor.checkpoint_saved(editor.operation_count());
    ///
    /// assert_eq!(editor.snapshot(), &checkpoint[8..]);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn checkpoint_saved(&mut self, count: usize) {
        if count < self.checkpoint_len || count > self.operation_count() {
            return;
        }
        self.checkpoint_len = count;
        if count == self.operation_count() {
            self.journal.clear();
            self.history.mark_saved();
        } else {
            self.journal
                .retain(|id, _| self.replica.log.index(id) >= count);
        }
    }

    /// Render the first `count` operations in this replica's commit order.
    /// A count of zero gives the initial empty paragraph. The returned node IDs
    /// belong to the preview. The current selection and undo cursor do not move.
    ///
    /// ```
    /// use stratalith_core::{builder::*, Affinity, BlockSpan, Command, EditorEngine, TextBlockPosition};
    /// let doc = document([paragraph([])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    /// let mut editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
    /// editor.execute(Command::InsertText("one".into()), editor.selection(), None)?;
    /// let version = editor.operation_count();
    /// editor.execute(Command::Enter, editor.selection(), None)?;
    ///
    /// let earlier = editor.document_at(version)?;
    ///
    /// assert_eq!(earlier.text_content(earlier.blocks()[0]).as_deref(), Some("one"));
    /// assert_eq!(earlier.blocks().len(), 1);
    /// assert_eq!(editor.document().blocks().len(), 2);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn document_at(&self, count: usize) -> Result<Document, String> {
        let mut preview = Self::empty_snapshot();
        let texts = self.replica.log.preview_into(&mut preview.replica, count)?;
        preview
            .replica
            .finish_checkpoint(&mut preview.document, texts)?;
        Ok(preview.document().clone())
    }

    /// Selection and visible tree for rendering, without the operation log.
    ///
    /// ```
    /// use stratalith_core::{builder::*, Affinity, TextBlockPosition, EditorEngine, BlockSpan};
    /// let doc = document([paragraph([])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    /// let editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
    ///
    /// let view = editor.view_bytes();
    ///
    /// assert_eq!(&view[20..], stratalith_document::binary::encode(editor.document()));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn view_bytes(&self) -> Vec<u8> {
        let mut bytes = self.selection_bytes();
        bytes.extend(binary::encode(self.document()));
        bytes
    }

    fn selection_bytes(&self) -> Vec<u8> {
        self.capture_selection(self.selection())
            .positions
            .into_iter()
            .flat_map(u32::to_le_bytes)
            .collect()
    }

    pub(super) fn capture_selection(&self, live: Selection) -> SavedSelection {
        let index = |id| {
            let i = blocks(self.document())
                .position(|b| b == id)
                .expect("live selection");
            u32::try_from(i).expect("block index must fit in u32")
        };
        let positions = match live {
            Selection::Block(range) => {
                let [a, b] = self
                    .view()
                    .resolve_blocks(range)
                    .expect("live block selection");
                [index(a), 0, index(b), 0, 4]
            }
            Selection::Text(_) => {
                let span = self.view().resolve_selection(live).expect("live selection");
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
        SavedSelection { live, positions }
    }

    /// Restores an operation log or imports a legacy document-only draft.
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
        let log = bytes
            .strip_prefix(VERSION)
            .or_else(|| bytes.strip_prefix(b"STD\x03"));
        #[cfg(feature = "collaboration")]
        let log = log
            .or_else(|| bytes.strip_prefix(BRANCHED))
            .or_else(|| bytes.strip_prefix(b"STD\x04"));
        let log = log
            .or_else(|| bytes.strip_prefix(V2))
            .or_else(|| bytes.strip_prefix(V1));
        let mut body = log.unwrap_or(bytes);
        let positions = take_positions(&mut body)?;
        let [anchor, start, focus, end, affinity] = positions;
        if log.is_some() {
            Self::replay(body, bytes[3], positions)
        } else {
            let mut doc = binary::decode(body)?;
            let block = |doc: &Document, index: u32| {
                blocks(doc)
                    .nth(index as usize)
                    .ok_or("Invalid snapshot block")
            };
            // Resolve indices before normalizing adjacent lists in legacy drafts.
            let endpoints = [block(&doc, anchor)?, block(&doc, focus)?];
            let merged = doc.merge_adjacent_bullet_lists();
            let [a, b] = endpoints.map(|id| merged.get(&id).copied().unwrap_or(id));
            let at = first_caret(&doc).ok_or("Missing caret destination")?;
            let mut editor = Self::new(doc, BlockSpan::caret(at)).map_err(|e| e.to_string())?;
            editor.restore_selection(a, b, start, end, affinity)?;
            Ok(editor)
        }
    }

    fn restore_positions(
        &mut self,
        [anchor, start, focus, end, affinity]: Positions,
    ) -> Result<(), String> {
        let block = |index: u32| {
            blocks(self.document())
                .nth(index as usize)
                .ok_or("Invalid snapshot block")
        };
        self.restore_selection(block(anchor)?, block(focus)?, start, end, affinity)
    }

    fn restore_selection(
        &mut self,
        anchor: NodeId,
        focus: NodeId,
        start: u32,
        end: u32,
        affinity: u32,
    ) -> Result<(), String> {
        if affinity == 4 && start == 0 && end == 0 {
            self.selection = self
                .view()
                .track_blocks(anchor, focus)
                .map_err(|e| e.to_string())?;
            return Ok(());
        }
        if affinity > 3 {
            return Err("Invalid snapshot affinity".into());
        }
        let endpoint = |block, offset, flag| TextBlockPosition {
            block,
            offset: offset as usize,
            affinity: if affinity & flag == 0u32 {
                Affinity::Downstream
            } else {
                Affinity::Upstream
            },
        };
        let selection = BlockSpan::new(endpoint(anchor, start, 1), endpoint(focus, end, 2));
        selection
            .validate(self.document())
            .map_err(|e| e.to_string())?;
        self.selection = Selection::from_positions(
            &self.replica,
            super::MappedDocument::new(&self.document, &self.replica.ids),
            selection,
        );
        Ok(())
    }

    fn empty_snapshot() -> Self {
        let document = crate::builder::document([crate::builder::paragraph([])]).unwrap();
        let at = first_caret(&document).unwrap();
        Self::new(document, BlockSpan::caret(at)).unwrap()
    }

    fn replay(mut bytes: &[u8], version: u8, positions: Positions) -> Result<Self, String> {
        fn word(bytes: &mut &[u8]) -> Result<usize, String> {
            let (word, tail) = bytes
                .split_first_chunk::<4>()
                .ok_or("Truncated operation log")?;
            *bytes = tail;
            Ok(u32::from_le_bytes(*word) as usize)
        }

        let mut editor = Self::empty_snapshot();
        let total = word(&mut bytes)?;
        if version >= 3 {
            let count = word(&mut bytes)?;
            if count > total {
                return Err(INVALID.into());
            }
            if version >= VERSION[3] {
                editor.load_pages(&mut bytes, count)?;
            } else {
                editor.load_checkpoint(&mut bytes, count, None)?;
            }
            editor.checkpoint_len = count;
        }
        #[cfg(feature = "collaboration")]
        let branch = if version == BRANCHED[3] || version == 4 {
            let count = word(&mut bytes)?;
            let mut other = Self::empty_snapshot();
            other.load_checkpoint(&mut bytes, count, Some(&editor))?;
            Some(other)
        } else {
            None
        };
        editor.replay_suffix(bytes, total, version, positions)?;
        #[cfg(feature = "collaboration")]
        if let Some(other) = branch {
            return editor.join_branches(other);
        }
        Ok(editor)
    }

    fn replay_suffix(
        &mut self,
        mut bytes: &[u8],
        total: usize,
        version: u8,
        positions: Positions,
    ) -> Result<(), String> {
        use checkpoint::word;
        for _ in self.checkpoint_len..total {
            let len = word(&mut bytes)?;
            let (frame, tail) = bytes.split_at_checked(len).ok_or("Truncated operation")?;
            let record = if version == 1 {
                Record {
                    operation: DocumentOperation::from_bytes(frame)?,
                    local: None,
                }
            } else {
                decode_record(frame)?
            };
            self.replay_record(record)?;
            bytes = tail;
        }
        if !bytes.is_empty() {
            return Err("Trailing snapshot bytes".into());
        }
        self.restore_positions(positions)?;
        self.history.close_group();
        Ok(())
    }

    fn replay_record(&mut self, Record { operation, local }: Record) -> Result<(), String> {
        if let Some(LocalEdit::Patch {
            before: Some(positions),
            ..
        }) = &local
        {
            self.restore_positions(*positions)?;
        }
        let before = self.selection;
        let outcome = self
            .replica
            .apply(&mut self.document, &operation)
            .map_err(|e| e.to_string())?;
        if outcome != ApplyOutcome::Applied {
            return Err("Duplicate snapshot operation".into());
        }
        self.clock.observe(operation.id.sequence);
        let Some(local) = local else {
            self.history.close_group();
            return Ok(());
        };
        match &local {
            LocalEdit::Patch {
                before: positions,
                after,
            } => {
                let extend = positions.is_none();
                if operation.toggle().is_some()
                    || (extend && self.history.open_group_mut().is_none())
                {
                    return Err(INVALID.into());
                }
                self.restore_positions(*after)?;
                self.push_history(operation.id, before, self.selection, None, extend);
            }
            LocalEdit::Toggle => {
                let toggle = operation.toggle().ok_or(INVALID)?;
                let command = if toggle.undone {
                    super::HistoryCommand::Undo
                } else {
                    super::HistoryCommand::Redo
                };
                self.history
                    .seek(command, &self.replica)
                    .map_err(|_| INVALID)?;
                let moved = self.history.try_apply(command, |group| {
                    if !group.ids(&self.replica).eq(toggle.ids.iter().copied()) {
                        return Err(INVALID);
                    }
                    Ok(())
                })?;
                if !moved {
                    return Err(INVALID.into());
                }
            }
        }
        self.journal.insert(operation.id, local);
        Ok(())
    }
}
