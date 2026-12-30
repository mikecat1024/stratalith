//! A checkpoint consists of independent operation pages, the run layout,
//! and pages of undo groups. Suffix frames still use the v2 record format.
use super::{
    EditorEngine, INVALID, Selection,
    checkpoint::{take, word},
};
use crate::collaboration::Replica;
use crate::collaboration::archive::{self, WIDTH};
use crate::engine::{
    EditGroup, GroupRows,
    history::{HistoryCommand, UndoHistory},
};
use stratalith_codec::{Reader, Writer};

fn frame(out: &mut Vec<u8>, data: &[u8]) {
    out.extend(
        u32::try_from(data.len())
            .expect("checkpoint frame length")
            .to_le_bytes(),
    );
    out.extend(data);
}

fn read_frame<'a>(bytes: &mut &'a [u8]) -> Result<&'a [u8], &'static str> {
    let len = word(bytes)?;
    take(bytes, len)
}

// The state frame precedes the operation stream at this API boundary.
// A storage adapter can read it by key and release each input page at once.
pub(super) struct OperationReader {
    count: usize,
    texts: crate::collaboration::checkpoint::TextArchive,
    unavailable: Unavailable,
}

impl OperationReader {
    pub(super) fn new(count: usize, state: &[u8]) -> Result<Self, String> {
        let mut state = Reader::new(state);
        Replica::read_layout(&mut state)?;
        if state.remaining() != 0 {
            return Err(INVALID.into());
        }
        Ok(Self {
            count,
            texts: Default::default(),
            unavailable: Unavailable::default(),
        })
    }

    pub(super) fn page(&mut self, editor: &mut EditorEngine, data: &[u8]) -> Result<(), String> {
        let start = editor.operation_count();
        if start >= self.count {
            return Err(INVALID.into());
        }
        let size = WIDTH.min(self.count - start);
        if size == WIDTH
            && let Some(run) = archive::Run::read(data)
            && editor.replica.index_run(&run, data, &mut self.texts)?
        {
            editor.clock.observe(run.ids().last().unwrap().sequence);
            return Ok(());
        }
        let ops = archive::decode(data).ok_or(INVALID)?;
        if ops.len() != size {
            return Err(INVALID.into());
        }
        for (i, op) in ops.iter().enumerate() {
            editor.clock.observe(op.id.sequence);
            if op.toggle().is_some() {
                self.unavailable.claim(start + i..start + i + 1)?;
            }
        }
        editor.replica.index_page(&ops, &mut self.texts)?;
        if size == WIDTH {
            editor.replica.log.freeze(data.to_vec());
        }
        Ok(())
    }

    pub(super) fn finish(self, editor: &mut EditorEngine) -> Result<Unavailable, String> {
        if editor.operation_count() != self.count {
            return Err(INVALID.into());
        }
        editor
            .replica
            .finish_checkpoint(&mut editor.document, self.texts)?;
        editor.replica.log.release_pages();
        editor.checkpoint_len = self.count;
        Ok(self.unavailable)
    }
}

/// Incremental recovery of one version 5 checkpoint. Discard a failed
/// reader. The live editor can remain in use until `finish` succeeds.
pub struct CheckpointReader {
    editor: EditorEngine,
    operations: OperationReader,
    positions: super::Positions,
    total: usize,
    groups: usize,
    applied: usize,
}

impl CheckpointReader {
    /// Supply the 28-byte header, four-byte checkpoint count, framed
    /// layout data and the two undo counts, in that order.
    ///
    /// ```
    /// use stratalith_core::CheckpointReader;
    /// let truncated = b"STD\x05";
    ///
    /// let reader = CheckpointReader::new(truncated);
    ///
    /// assert!(reader.is_err());
    /// ```
    pub fn new(metadata: &[u8]) -> Result<Self, String> {
        let mut input = metadata.strip_prefix(super::VERSION).ok_or(INVALID)?;
        let positions = super::take_positions(&mut input)?;
        let total = word(&mut input)?;
        let count = word(&mut input)?;
        let operations = OperationReader::new(count, read_frame(&mut input)?)?;
        let applied = word(&mut input)?;
        let groups = word(&mut input)?;
        if count > total || groups > count || applied > groups || !input.is_empty() {
            return Err(INVALID.into());
        }
        Ok(Self {
            editor: EditorEngine::empty_snapshot(),
            operations,
            positions,
            total,
            groups,
            applied,
        })
    }

    /// Consume one or more complete, length-prefixed operation pages in order.
    ///
    /// ```
    /// use stratalith_core::CheckpointReader;
    /// let mut metadata = b"STD\x05".to_vec();
    /// metadata.resize(32, 0);
    /// metadata.extend(1u32.to_le_bytes());
    /// metadata.extend([0; 9]);
    /// let mut input = CheckpointReader::new(&metadata).unwrap();
    ///
    /// let extra = input.push(&[0; 4]);
    ///
    /// assert!(extra.is_err());
    /// ```
    pub fn push(&mut self, mut frames: &[u8]) -> Result<(), String> {
        while !frames.is_empty() {
            self.operations
                .page(&mut self.editor, read_frame(&mut frames)?)?;
        }
        Ok(())
    }

    /// Supply a contiguous window of framed undo pages and the entire
    /// incremental suffix. The window must cover the cursor and any moves
    /// in the suffix. Keep the other pages available for `load_undo_page`.
    ///
    /// ```
    /// use stratalith_core::CheckpointReader;
    /// let mut metadata = b"STD\x05".to_vec();
    /// metadata.resize(32, 0);
    /// metadata.extend(1u32.to_le_bytes());
    /// metadata.extend([0; 9]);
    /// let input = CheckpointReader::new(&metadata).unwrap();
    ///
    /// let editor = input.finish(0, &[], &[]).unwrap();
    ///
    /// assert_eq!(editor.operation_count(), 0);
    /// ```
    pub fn finish(
        self,
        first: usize,
        mut undo: &[u8],
        suffix: &[u8],
    ) -> Result<EditorEngine, String> {
        let mut editor = self.editor;
        let unavailable = self.operations.finish(&mut editor)?;
        editor.load_history(
            self.groups,
            self.applied,
            first,
            &mut undo,
            unavailable,
            true,
        )?;
        if !undo.is_empty() {
            return Err(INVALID.into());
        }
        editor.replay_suffix(suffix, self.total, super::VERSION[3], self.positions)?;
        Ok(editor)
    }
}

impl EditorEngine {
    pub(super) fn write_pages(
        &self,
        out: &mut Vec<u8>,
        operations: usize,
        undo: usize,
    ) -> Option<()> {
        let log = &self.replica.log;
        out.extend(u32::try_from(log.len()).ok()?.to_le_bytes());
        log.write_pages(operations, |data| frame(out, data));
        frame(out, &[0]); // The addressed edits already describe all run splits.
        self.history.write_from(out, undo)
    }

    pub(super) fn load_pages(&mut self, bytes: &mut &[u8], count: usize) -> Result<(), String> {
        // Locate the layout frame without retaining any decoded pages.
        let mut tail = *bytes;
        for _ in 0..count.div_ceil(WIDTH) {
            read_frame(&mut tail)?;
        }
        let mut reader = OperationReader::new(count, read_frame(&mut tail)?)?;
        while self.operation_count() < count {
            reader.page(self, read_frame(bytes)?)?;
        }
        *bytes = tail;
        let unavailable = reader.finish(self)?;
        let applied = word(bytes)?;
        let total = word(bytes)?;
        self.load_history(total, applied, 0, bytes, unavailable, false)
    }

    pub(super) fn load_history(
        &mut self,
        total: usize,
        applied: usize,
        first: usize,
        bytes: &mut &[u8],
        mut unavailable: Unavailable,
        deferred: bool,
    ) -> Result<(), String> {
        if total > self.operation_count() || applied > total {
            return Err(INVALID.into());
        }
        let mut history = HistoryPages::empty(total, applied);
        if first > history.slot {
            return Err(INVALID.into());
        }
        let mut active = total == 0;
        for index in 0..total.div_ceil(WIDTH) {
            if index < first || (deferred && bytes.is_empty()) {
                history.pages.push(Vec::new());
                continue;
            }
            let data = read_frame(bytes)?;
            let groups = decode_groups(data, &self.replica, Some(&mut unavailable))?;
            if groups.len() != WIDTH.min(total - index * WIDTH) {
                return Err(INVALID.into());
            }
            history.install(index, data, groups, applied)?;
            active |= index == history.slot;
        }
        if !active {
            return Err(INVALID.into());
        }
        if history.missing().is_some() {
            history.deferred = Some(Deferred {
                unavailable,
                count: self.operation_count(),
            });
        }
        history.mark_saved();
        self.history = history;
        Ok(())
    }

    /// The next missing page for undo (`false`) or redo (`true`).
    /// An ordinary editor always has its complete history.
    ///
    /// ```
    /// use stratalith_core::{builder::*, Affinity, BlockSpan, EditorEngine, TextBlockPosition};
    /// let doc = document([paragraph([])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    /// let editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
    ///
    /// let page = editor.required_undo_page(false);
    ///
    /// assert_eq!(page, None);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn required_undo_page(&self, redo: bool) -> Option<usize> {
        let command = if redo {
            HistoryCommand::Redo
        } else {
            HistoryCommand::Undo
        };
        let index = self.history.target(command)?;
        self.history.is_missing(index).then_some(index)
    }

    /// Supply an immutable, length-prefixed page omitted from the initial
    /// window. A page already loaded or discarded by a new branch is ignored.
    ///
    /// ```
    /// use stratalith_core::{builder::*, Affinity, BlockSpan, EditorEngine, TextBlockPosition};
    /// let doc = document([paragraph([])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    /// let mut editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
    ///
    /// editor.load_undo_page(0, &[])?;
    ///
    /// assert!(editor.snapshot_since(0).is_some());
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn load_undo_page(&mut self, index: usize, mut frame: &[u8]) -> Result<(), String> {
        if !self.history.is_missing(index) {
            return Ok(());
        }
        let data = read_frame(&mut frame)?;
        let deferred = self.history.deferred.as_mut().ok_or(INVALID)?;
        let groups = decode_groups(data, &self.replica, None)?;
        if !frame.is_empty() || groups.len() != WIDTH.min(self.history.total - index * WIDTH) {
            return Err(INVALID.into());
        }
        let mut used = deferred.unavailable.clone();
        for group in groups {
            for range in group.rows.0 {
                if range.end > deferred.count {
                    return Err(INVALID.into());
                }
                used.claim(range)?;
            }
        }
        deferred.unavailable = used;
        self.history.pages[index] = data.to_vec();
        if self.history.missing().is_none() {
            self.history.deferred = None;
        }
        Ok(())
    }
}

struct Deferred {
    unavailable: Unavailable,
    count: usize,
}

#[derive(Default, Clone)]
pub(super) struct Unavailable(Vec<u64>);

impl Unavailable {
    fn claim(&mut self, range: std::ops::Range<usize>) -> Result<(), &'static str> {
        let mut start = range.start;
        if self.0.len() < range.end.div_ceil(64) {
            self.0.resize(range.end.div_ceil(64), 0);
        }
        while start < range.end {
            let width = (range.end - start).min(64 - start % 64);
            let mask = (u64::MAX >> (64 - width)) << (start % 64);
            let word = &mut self.0[start / 64];
            if *word & mask != 0 {
                return Err(INVALID);
            }
            *word |= mask;
            start += width;
        }
        Ok(())
    }
}

fn encode_groups(groups: &[EditGroup]) -> Vec<u8> {
    let mut rows = Vec::with_capacity(groups.len());
    for group in groups {
        let mut row = Writer::default();
        for interval in &group.rows.0 {
            row.write_u32_le(interval.len() as u32);
            row.write_u32_le(interval.start as u32);
        }
        row.write_u32_le(0);
        group.before.write_anchors(&mut row);
        group.after.write_anchors(&mut row);
        rows.push(row.into_bytes());
    }
    archive::encode(&rows)
}

fn decode_groups(
    bytes: &[u8],
    replica: &Replica,
    mut unavailable: Option<&mut Unavailable>,
) -> Result<Vec<EditGroup>, &'static str> {
    let rows = archive::unpack(bytes).ok_or(INVALID)?;
    let mut groups = Vec::with_capacity(rows.len());
    for row in rows {
        let mut input = Reader::new(&row);
        let mut intervals = Vec::new();
        loop {
            let len = input.read_u32_le().ok_or(INVALID)? as usize;
            if len == 0 {
                break;
            }
            let start = input.read_u32_le().ok_or(INVALID)? as usize;
            let end = start
                .checked_add(len)
                .filter(|&end| end <= replica.log.len())
                .ok_or(INVALID)?;
            if let Some(used) = unavailable.as_deref_mut() {
                used.claim(start..end)?;
            }
            intervals.push(start..end);
        }
        let before = Selection::read_anchors(replica, &mut input)?;
        let after = Selection::read_anchors(replica, &mut input)?;
        if input.remaining() != 0 || intervals.is_empty() {
            return Err(INVALID);
        }
        groups.push(EditGroup {
            rows: GroupRows(intervals),
            before,
            after,
            last_typing_at: None,
            list_split_depth: None,
        });
    }
    Ok(groups)
}

// Only the page at the undo cursor needs materialized anchors. Sealed pages
// are immutable until a new edit discards a redo branch inside one of them.
#[derive(Default)]
pub(in crate::engine) struct HistoryPages {
    pages: Vec<Vec<u8>>,
    deferred: Option<Deferred>,
    active: UndoHistory<EditGroup>,
    slot: usize,
    total: usize,
    // Pages below this boundary are identical to the last durable checkpoint.
    pub(super) clean: usize,
}

impl HistoryPages {
    fn empty(total: usize, applied: usize) -> Self {
        Self {
            slot: applied.saturating_sub(1) / WIDTH,
            total,
            ..Self::default()
        }
    }

    fn install(
        &mut self,
        index: usize,
        data: &[u8],
        groups: Vec<EditGroup>,
        applied: usize,
    ) -> Result<(), &'static str> {
        if index == self.slot {
            self.active = UndoHistory::restore(groups, applied - index * WIDTH).ok_or(INVALID)?;
            self.pages.push(Vec::new());
        } else {
            self.pages.push(data.to_vec());
        }
        Ok(())
    }

    pub(super) fn restore(groups: Vec<EditGroup>, applied: usize) -> Option<Self> {
        if applied > groups.len() {
            return None;
        }
        let mut history = Self::empty(groups.len(), applied);
        let mut iter = groups.into_iter();
        for index in 0..history.total.div_ceil(WIDTH) {
            let groups: Vec<_> = iter.by_ref().take(WIDTH).collect();
            if index == history.slot {
                history.active = UndoHistory::restore(groups, applied - index * WIDTH)?;
                history.pages.push(Vec::new());
            } else {
                history.pages.push(encode_groups(&groups));
            }
        }
        Some(history)
    }

    pub(in crate::engine) fn applied(&self) -> usize {
        self.slot * WIDTH + self.active.applied()
    }

    pub(in crate::engine) fn record(&mut self, group: EditGroup) {
        let applied = self.applied();
        if self.pages.len() > self.slot + 1 {
            self.pages.truncate(self.slot + 1);
            if self.deferred.is_some() && self.missing().is_none() {
                self.deferred = None;
            }
        }
        if self.active.applied() == WIDTH {
            self.pages[self.slot] = encode_groups(self.active.groups());
            self.slot += 1;
            self.active = UndoHistory::default();
        }
        if self.slot == self.pages.len() {
            self.pages.push(Vec::new());
        }
        self.clean = self.clean.min(self.slot);
        self.active.record(group);
        self.total = applied + 1;
    }

    fn is_missing(&self, index: usize) -> bool {
        index != self.slot && self.pages.get(index).is_some_and(Vec::is_empty)
    }

    fn missing(&self) -> Option<usize> {
        (0..self.pages.len()).find(|&i| self.is_missing(i))
    }

    fn target(&self, command: HistoryCommand) -> Option<usize> {
        let applied = self.applied();
        match command {
            HistoryCommand::Undo if applied > 0 => Some((applied - 1) / WIDTH),
            HistoryCommand::Redo if applied < self.total => Some(applied / WIDTH),
            _ => None,
        }
    }

    pub(in crate::engine) fn seek(
        &mut self,
        command: HistoryCommand,
        replica: &Replica,
    ) -> Result<(), crate::EditorError> {
        let Some(next) = self.target(command) else {
            return Ok(());
        };
        if self.slot == next {
            return Ok(());
        }
        if self.is_missing(next) {
            return Err(crate::EditorError::MissingUndoPage(next));
        }
        let applied = self.applied();
        let groups = decode_groups(&self.pages[next], replica, None).expect("validated undo page");
        self.pages[self.slot] = encode_groups(self.active.groups());
        self.pages[next] = Vec::new();
        self.slot = next;
        self.active =
            UndoHistory::restore(groups, applied - next * WIDTH).expect("valid history cursor");
        self.active.close_group();
        Ok(())
    }

    pub(in crate::engine) fn try_apply<E>(
        &mut self,
        command: HistoryCommand,
        apply: impl FnOnce(&EditGroup) -> Result<(), E>,
    ) -> Result<bool, E> {
        self.active.try_apply(command, apply)
    }
    pub(super) fn mark_saved(&mut self) {
        self.clean = self.pages.len();
    }
    pub(in crate::engine) fn open_group_mut(&mut self) -> Option<&mut EditGroup> {
        let group = self.active.open_group_mut()?;
        self.clean = self.clean.min(self.slot);
        Some(group)
    }
    pub(in crate::engine) fn close_group(&mut self) {
        self.active.close_group();
    }
    #[cfg(feature = "collaboration")]
    pub(in crate::engine) fn group_open(&self) -> bool {
        self.active.group_open()
    }
    #[cfg(feature = "collaboration")]
    pub(in crate::engine) fn restore_group_open(&mut self, open: bool) {
        self.active.restore_group_open(open);
    }

    pub(super) fn write_from(&self, out: &mut Vec<u8>, first: usize) -> Option<()> {
        out.extend(u32::try_from(self.applied()).ok()?.to_le_bytes());
        out.extend(u32::try_from(self.total).ok()?.to_le_bytes());
        for (index, data) in self.pages.iter().enumerate().skip(first) {
            if index == self.slot {
                frame(out, &encode_groups(self.active.groups()));
            } else {
                if data.is_empty() {
                    return None;
                }
                frame(out, data);
            }
        }
        Some(())
    }

    fn encoded(&self, index: usize) -> Option<std::borrow::Cow<'_, [u8]>> {
        let page = self.pages.get(index)?;
        if index == self.slot {
            Some(std::borrow::Cow::Owned(encode_groups(self.active.groups())))
        } else if page.is_empty() {
            None
        } else {
            Some(std::borrow::Cow::Borrowed(page))
        }
    }

    #[cfg(any(feature = "collaboration", test))]
    pub(super) fn shared_pages(&self, other: &Self) -> usize {
        (0..self.pages.len().min(other.pages.len()))
            .take_while(|&index| {
                self.encoded(index)
                    .is_some_and(|data| other.encoded(index).as_deref() == Some(&data))
            })
            .count()
    }

    pub(super) fn copy_pages(&self, count: usize, out: &mut Vec<u8>) -> Result<(), &'static str> {
        for index in 0..count {
            frame(out, &self.encoded(index).ok_or(INVALID)?);
        }
        Ok(())
    }

    #[cfg(feature = "collaboration")]
    pub(super) fn common_active(&self, left: &Replica, other: &Self, right: &Replica) -> usize {
        let common = left.log.common_prefix(&right.log);
        let limit = self.applied().min(other.applied());
        let mut shared = 0;
        for page in 0..limit.div_ceil(WIDTH) {
            let a = decode_groups(&self.encoded(page).unwrap(), left, None).expect("checked page");
            let b =
                decode_groups(&other.encoded(page).unwrap(), right, None).expect("checked page");
            for (a, b) in a.iter().zip(&b) {
                if shared >= limit
                    || a.rows.0 != b.rows.0
                    || a.before != b.before.in_session(left)
                    || a.after != b.after.in_session(left)
                    || a.rows.0.iter().any(|range| range.end > common)
                    || a.ids(left)
                        .any(|id| left.is_undone(&id) || right.is_undone(&id))
                {
                    return shared;
                }
                shared += 1;
            }
        }
        shared
    }

    // Keep complete pages in their original encoding. At most one page of
    // the shared undo stack needs to be joined to the divergent groups.
    #[cfg(feature = "collaboration")]
    pub(super) fn replace_tail(
        &mut self,
        keep: usize,
        groups: Vec<EditGroup>,
        applied: usize,
        replica: &Replica,
    ) -> Result<(), &'static str> {
        let full = keep.saturating_sub(1) / WIDTH;
        let partial = keep - full * WIDTH;
        let mut tail = if partial == 0 {
            Vec::new()
        } else {
            let mut groups = decode_groups(&self.encoded(full).ok_or(INVALID)?, replica, None)?;
            groups.truncate(partial);
            groups
        };
        tail.extend(groups);
        let mut replaced = Self::restore(tail, applied + partial).ok_or(INVALID)?;
        self.pages.truncate(full);
        self.pages.append(&mut replaced.pages);
        replaced.pages = std::mem::take(&mut self.pages);
        replaced.slot += full;
        replaced.total += full * WIDTH;
        *self = replaced;
        Ok(())
    }

    pub(super) fn resolved(&self, replica: &Replica) -> Vec<ResolvedGroup> {
        self.resolved_from(replica, 0)
    }

    pub(super) fn resolved_from(&self, replica: &Replica, first: usize) -> Vec<ResolvedGroup> {
        let mut result = Vec::with_capacity(self.total - first);
        for (index, page) in self.pages.iter().enumerate().skip(first / WIDTH) {
            let decoded;
            let groups = if index == self.slot {
                self.active.groups()
            } else {
                decoded = decode_groups(page, replica, None).expect("validated undo page");
                &decoded
            };
            for group in groups.iter().skip(first.saturating_sub(index * WIDTH)) {
                result.push(ResolvedGroup {
                    operations: group.ids(replica).collect(),
                    before: group.before,
                    after: group.after,
                });
            }
        }
        result
    }
}

pub(super) struct ResolvedGroup {
    pub(super) operations: Vec<super::super::OperationId>,
    pub(super) before: Selection,
    pub(super) after: Selection,
}
