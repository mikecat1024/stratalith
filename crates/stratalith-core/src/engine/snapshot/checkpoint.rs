//! Full saves share immutable payloads between the CRDT and the sync archive.
//! Only suffix frames need historical positions and per-edit projection.
use super::*;
use crate::engine::{EditGroup, HistoryPages};
#[cfg(feature = "collaboration")]
use std::collections::HashMap;
use std::collections::HashSet;
use stratalith_codec::Reader;

const BLOCK: usize = 64 * 1024;

pub(super) fn take<'a>(bytes: &mut &'a [u8], len: usize) -> Result<&'a [u8], &'static str> {
    let (head, rest) = bytes.split_at_checked(len).ok_or(INVALID)?;
    *bytes = rest;
    Ok(head)
}

pub(super) fn word(bytes: &mut &[u8]) -> Result<usize, &'static str> {
    Ok(u32::from_le_bytes(take(bytes, 4)?.try_into().unwrap()) as usize)
}

fn read_blocks(bytes: &mut &[u8]) -> Result<Vec<u8>, &'static str> {
    let mut raw = Vec::new();
    for _ in 0..word(bytes)? {
        let size = word(bytes)?;
        let block = take(bytes, size & 0x7fff_ffff)?;
        if size & 0x8000_0000 != 0 {
            raw.extend(decompress(block, BLOCK).ok_or(INVALID)?);
        } else if size <= BLOCK {
            raw.extend_from_slice(block);
        } else {
            return Err(INVALID);
        }
    }
    Ok(raw)
}

impl EditorEngine {
    #[cfg(any(feature = "collaboration", test))]
    pub(in crate::engine) fn write_archive(
        &self,
        bytes: &mut Vec<u8>,
        base: Option<&Self>,
    ) -> Option<()> {
        let log = &self.replica.log;
        bytes.extend(u32::try_from(log.len()).ok()?.to_le_bytes());
        let mut raw = Vec::new();
        let common = base.map_or(0, |editor| log.common_prefix(&editor.replica.log));
        if base.is_some() {
            raw.extend(u32::try_from(common).ok()?.to_le_bytes());
        }
        for row in common..log.len() {
            let op = log.read_row(row)?;
            if let Some(editor) = base
                && let Some(index) = editor.replica.log.position(&op.id)
            {
                if editor.replica.log.read_row(index)? != op {
                    return None;
                }
                // A shared record after a fork may have a different row.
                raw.extend(0u32.to_le_bytes());
                raw.extend(u32::try_from(index).ok()?.to_le_bytes());
            } else {
                let payload = op.to_bytes();
                raw.extend(u32::try_from(payload.len()).ok()?.to_le_bytes());
                raw.extend(payload);
            }
        }
        if let Some(editor) = base {
            let shared = self.history.shared_pages(&editor.history);
            raw.push(2); // Framed undo pages, with a shared prefix.
            raw.extend(u32::try_from(shared).ok()?.to_le_bytes());
            self.history.write_from(&mut raw, shared)?;
        } else {
            // Version 3 fixture for the original unpaged format.
            let mut state = stratalith_codec::Writer::default();
            state.write_u8(0);
            state.write_u32_le(self.history.applied() as u32);
            let groups = self.history.resolved(&self.replica);
            state.write_u32_le(groups.len() as u32);
            for group in groups {
                state.write_u32_le(group.operations.len() as u32);
                for id in group.operations {
                    state.write_u32_le(log.index(&id) as u32);
                }
                group.before.write_anchors(&mut state);
                group.after.write_anchors(&mut state);
            }
            raw.extend(state.into_bytes());
        }
        bytes.extend(u32::try_from(raw.len().div_ceil(BLOCK)).ok()?.to_le_bytes());
        for block in raw.chunks(BLOCK) {
            if let Some(packed) = compress(block) {
                bytes.extend((0x8000_0000 | packed.len() as u32).to_le_bytes());
                bytes.extend(packed);
            } else {
                bytes.extend((block.len() as u32).to_le_bytes());
                bytes.extend_from_slice(block);
            }
        }
        Some(())
    }

    pub(super) fn load_checkpoint(
        &mut self,
        bytes: &mut &[u8],
        count: usize,
        base: Option<&Self>,
    ) -> Result<(), String> {
        let raw = read_blocks(bytes)?;
        let mut rest = &raw[..];
        use crate::collaboration::archive::{self, WIDTH};
        let common = if let Some(base) = base {
            let common = word(&mut rest)?;
            if common > count.min(base.operation_count()) {
                return Err(INVALID.into());
            }
            common
        } else {
            0
        };
        let mut reader = pages::OperationReader::new(count, &[0])?;
        for start in (0..count).step_by(WIDTH) {
            let end = count.min(start.saturating_add(WIDTH));
            if end <= common
                && let Some(data) = base.and_then(|editor| editor.replica.log.sealed(start / WIDTH))
            {
                reader.page(self, data)?;
                continue;
            }
            let mut rows = Vec::with_capacity(end - start);
            for row in start..end {
                let index = if row < common {
                    Some(row)
                } else {
                    let size = word(&mut rest)?;
                    if size == 0 {
                        Some(word(&mut rest)?)
                    } else {
                        rows.push(DocumentOperation::from_bytes(take(&mut rest, size)?)?);
                        None
                    }
                };
                if let Some(index) = index {
                    rows.push(
                        base.ok_or(INVALID)?
                            .replica
                            .log
                            .read_row(index)
                            .ok_or(INVALID)?,
                    );
                }
            }
            reader.page(self, &archive::encode_operations(&rows))?;
        }
        let unavailable = reader.finish(self)?;
        if let Some(mut frames) = rest.strip_prefix(&[2]) {
            let base = base.ok_or(INVALID)?;
            let shared = word(&mut frames)?;
            let applied = word(&mut frames)?;
            let total = word(&mut frames)?;
            let mut table = Vec::new();
            base.history.copy_pages(shared, &mut table)?;
            table.extend(frames);
            let mut input = table.as_slice();
            self.load_history(total, applied, 0, &mut input, unavailable, false)?;
            if !input.is_empty() {
                return Err(INVALID.into());
            }
            return Ok(());
        }
        let mut state = Reader::new(rest);
        crate::collaboration::Replica::read_layout(&mut state)?;
        let applied = state.read_u32_le().ok_or(INVALID)? as usize;
        let mut groups = Vec::new();
        let base_groups = base.map(|b| b.history.resolved(&b.replica));
        let mut seen = HashSet::new();
        for _ in 0..state.read_u32_le().ok_or(INVALID)? {
            let mut operations = Vec::new();
            for _ in 0..state.read_u32_le().ok_or(INVALID)? {
                let index = state.read_u32_le().ok_or(INVALID)? as usize;
                let op = self.replica.log.read_row(index).ok_or(INVALID)?;
                if op.toggle().is_some() || !seen.insert(index) {
                    return Err(INVALID.into());
                }
                operations.push(op.id);
            }
            if operations.is_empty() {
                return Err(INVALID.into());
            }
            let shared = if let Some(base) = &base_groups
                && crate::collaboration::operation_format::read_flag(&mut state)?
            {
                Some(
                    base.get(groups.len())
                        .filter(|g| g.operations == operations)
                        .ok_or(INVALID)?,
                )
            } else {
                None
            };
            groups.push(EditGroup {
                rows: operations
                    .iter()
                    .map(|id| self.replica.log.index(id))
                    .collect(),
                before: match shared {
                    Some(g) => g.before,
                    None => Selection::read_anchors(&self.replica, &mut state)?,
                },
                after: match shared {
                    Some(g) => g.after,
                    None => Selection::read_anchors(&self.replica, &mut state)?,
                },
                list_split_depth: None,
                last_typing_at: None,
            });
        }
        if state.remaining() != 0 {
            return Err(INVALID.into());
        }
        self.history = HistoryPages::restore(groups, applied).ok_or(INVALID)?;
        Ok(())
    }
}

#[cfg(feature = "collaboration")]
impl EditorEngine {
    /// Save concurrent branches of the same draft. The originating tab can
    /// append suffix frames in its own coordinates by retaining the version
    /// byte. After reopening, start a new full checkpoint. Both tabs contribute
    /// undo groups. Ordinary peer synchronization never imports these groups.
    ///
    /// ```
    /// use stratalith_core::{builder::*, Affinity, BlockSpan, Command, EditorEngine, TextBlockPosition};
    /// let doc = document([paragraph([])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    /// let mut a = EditorEngine::new(doc, BlockSpan::caret(at))?;
    /// let mut b = EditorEngine::from_snapshot(&a.snapshot())?;
    /// a.execute(Command::InsertText("a".into()), a.selection(), None)?;
    /// b.execute(Command::InsertText("b".into()), b.selection(), None)?;
    ///
    /// let saved = b.merge_local_snapshot(&a.snapshot())?;
    /// let mut reopened = EditorEngine::from_snapshot(&saved)?;
    /// reopened.execute(Command::Undo, reopened.selection(), None)?;
    ///
    /// assert_eq!(reopened.document().text_content(reopened.document().blocks()[0]).as_deref(), Some("a"));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn merge_local_snapshot(&self, saved: &[u8]) -> Result<Vec<u8>, String> {
        let other = Self::from_snapshot(saved)?;
        // Keep the active tab's checkpoint and append the other branch once.
        // A further conflict always flattens the previous pair before writing.
        let mut bytes = self
            .snapshot_since(0)
            .ok_or("Load undo history before merging")?;
        // Detect an incompatible projection before replacing the last good save.
        let mut preview = Self::from_snapshot(&bytes)?;
        preview.import_branch(&other)?;
        bytes[3] = BRANCHED[3];
        other
            .write_archive(&mut bytes, Some(self))
            .ok_or("Conflicting draft operations")?;
        Ok(bytes)
    }

    fn import_branch(&mut self, other: &Self) -> Result<(), String> {
        let log = &other.replica.log;
        for row in log.common_prefix(&self.replica.log)..log.len() {
            let op = log.read_row(row).ok_or(INVALID)?;
            self.apply_remote(&op).map_err(|e| e.to_string())?;
        }
        Ok(())
    }

    pub(super) fn join_branches(mut self, other: Self) -> Result<Self, String> {
        let shared = self
            .history
            .common_active(&self.replica, &other.history, &other.replica);
        let local_groups = self.history.resolved_from(&self.replica, shared);
        let other_groups = other.history.resolved_from(&other.replica, shared);
        let local: HashSet<_> = local_groups
            .iter()
            .flat_map(|g| g.operations.iter().copied())
            .collect();
        let discarded: HashSet<_> = other_groups
            .iter()
            .flat_map(|g| g.operations.iter().copied())
            .filter(|id| self.replica.is_undone(id) && !local.contains(id))
            .collect();
        self.import_branch(&other)?;
        let current: HashMap<_, _> = local_groups
            .iter()
            .map(|group| (group.operations[0], group))
            .collect();
        let stored: HashSet<_> = other_groups
            .iter()
            .flat_map(|g| g.operations.iter().copied())
            .collect();
        let mut seen = HashSet::new();
        let mut active = Vec::new();
        let mut redo = Vec::new();
        // Preserve save order. A typing group may have grown since the last
        // save. Only one copy of its prefix can appear in the resulting stack.
        for group in other_groups.iter().chain(&local_groups) {
            let id = group.operations[0];
            let group = current
                .get(&id)
                .copied()
                .filter(|local| local.operations.starts_with(&group.operations))
                .unwrap_or(group);
            let operations: Vec<_> = group
                .operations
                .iter()
                .copied()
                // A new local edit after Undo permanently discards its redo
                // branch, even if another tab still lists that branch.
                .filter(|id| {
                    !self.replica.is_undone(id)
                        || (!discarded.contains(id)
                            && (!other.replica.is_undone(id) || stored.contains(id)))
                })
                .filter(|id| seen.insert(*id))
                .collect();
            if operations.is_empty() {
                continue;
            }
            // Concurrent undo of a shorter typing prefix can split its visibility.
            for part in
                operations.chunk_by(|a, b| self.replica.is_undone(a) == self.replica.is_undone(b))
            {
                let stack = if self.replica.is_undone(&part[0]) {
                    &mut redo
                } else {
                    &mut active
                };
                stack.push(EditGroup {
                    rows: part.iter().map(|id| self.replica.log.index(id)).collect(),
                    before: group.before.in_session(&self.replica),
                    after: group.after.in_session(&self.replica),
                    last_typing_at: None,
                    list_split_depth: None,
                });
            }
        }
        let applied = active.len();
        active.extend(redo);
        self.history
            .replace_tail(shared, active, applied, &self.replica)?;
        self.history.close_group();
        self.journal.clear();
        self.checkpoint_len = self.operation_count();
        self.replica.log.release_pages();
        Ok(self)
    }
}
