//! Immutable pages and a mutable suffix. Normal editing and retransmission
//! never ask for the contiguous compatibility view of the entire log.
use super::{ApplyError, ApplyOutcome, DocumentOperation, OperationId, RecordError};
use deltalith_store::{
    DeltaId,
    index::{RowIndex, RowSpan},
    page,
};
use std::borrow::Cow;
use std::sync::OnceLock;

pub(crate) const WIDTH: usize = 256;

struct Page {
    encoded: Vec<u8>,
    expanded: OnceLock<Vec<DocumentOperation>>,
}

impl Page {
    fn rows(&self) -> &[DocumentOperation] {
        self.expanded
            .get_or_init(|| decode(&self.encoded).expect("validated operation page"))
    }
}

// A complete page of causally consecutive scalar appends can be indexed
// directly from its first ID, text node and UTF-8 string.
pub(crate) struct Run {
    pub(super) first: OperationId,
    pub(super) node: OperationId,
    pub(super) text: String,
}

impl Run {
    pub(crate) fn ids(&self) -> impl Iterator<Item = OperationId> + '_ {
        (0..WIDTH).map(|i| OperationId {
            sequence: self.first.sequence + i as u64,
            ..self.first
        })
    }

    pub(crate) fn read(bytes: &[u8]) -> Option<Self> {
        use super::operation_format::read_operation_id;
        let [header, text]: [Vec<u8>; 2] = page::decode(bytes.strip_prefix(&[2])?, 56 + WIDTH * 4)?
            .try_into()
            .ok()?;
        let mut reader = stratalith_codec::Reader::new(&header);
        let first = read_operation_id(&mut reader).ok()?;
        let node = read_operation_id(&mut reader).ok()?;
        let text = String::from_utf8(text).ok()?;
        first.sequence.checked_add(WIDTH as u64 - 1)?;
        if first.sequence < 2
            || first.operation != 0
            || reader.remaining() != 0
            || text.chars().count() != WIDTH
        {
            return None;
        }
        Some(Self { first, node, text })
    }

    fn pack(ops: &[DocumentOperation]) -> Option<Vec<u8>> {
        use super::{DocumentEdit, NodeEdit, TextEdit, operation_format::write_operation_id};
        if ops.len() != WIDTH {
            return None;
        }
        let first = ops[0].id;
        if first.sequence < 2 || first.operation != 0 {
            return None;
        }
        let mut text = String::new();
        let mut previous = OperationId {
            sequence: first.sequence - 1,
            ..first
        };
        let mut node_id = None;
        for op in ops {
            let DocumentEdit::Patch(edits) = &op.edit else {
                return None;
            };
            let [
                NodeEdit::Text {
                    node,
                    edit:
                        TextEdit::Replace {
                            insert_after: Some(after),
                            deletes,
                            text: value,
                        },
                },
            ] = edits.as_slice()
            else {
                return None;
            };
            let expected = OperationId {
                sequence: previous.sequence.checked_add(1)?,
                ..first
            };
            if op.id != expected
                || op.dependencies != [previous]
                || after.insertion != previous
                || after.character != 0
                || !deletes.is_empty()
                || value.chars().count() != 1
                || node_id.get_or_insert(*node) != node
            {
                return None;
            }
            text.push_str(value);
            previous = op.id;
        }
        let mut header = stratalith_codec::Writer::default();
        write_operation_id(&mut header, first);
        write_operation_id(&mut header, node_id?);
        let mut out = vec![2];
        out.extend(page::encode(&[header.into_bytes(), text.into_bytes()])?);
        Some(out)
    }
}

pub(crate) fn encode_operations(ops: &[DocumentOperation]) -> Vec<u8> {
    Run::pack(ops).unwrap_or_else(|| {
        encode(
            &ops.iter()
                .map(DocumentOperation::to_bytes)
                .collect::<Vec<_>>(),
        )
    })
}

pub(crate) fn encode(rows: &[Vec<u8>]) -> Vec<u8> {
    if let Some(page) = page::encode(rows) {
        return page;
    }
    // An unusually large insertion can exceed the page codec's limit.
    let mut bytes = vec![0];
    for row in rows {
        bytes.extend(
            u32::try_from(row.len())
                .expect("operation length")
                .to_le_bytes(),
        );
        bytes.extend(row);
    }
    bytes
}

pub(crate) fn unpack(bytes: &[u8]) -> Option<Vec<Vec<u8>>> {
    if let Some(mut raw) = bytes.strip_prefix(&[0]) {
        let mut rows = Vec::new();
        while !raw.is_empty() {
            if rows.len() == WIDTH {
                return None;
            }
            let (len, rest) = raw.split_first_chunk::<4>()?;
            let (row, tail) = rest.split_at_checked(u32::from_le_bytes(*len) as usize)?;
            rows.push(row.to_vec());
            raw = tail;
        }
        return Some(rows);
    }
    page::decode(bytes, 1024 * 1024)
}

pub(crate) fn decode(bytes: &[u8]) -> Option<Vec<DocumentOperation>> {
    if bytes.first() == Some(&2) {
        let run = Run::read(bytes)?;
        return Some(
            run.ids()
                .zip(run.text.chars())
                .map(|(id, ch)| DocumentOperation::append_to(run.node, id, ch))
                .collect(),
        );
    }
    unpack(bytes)?
        .into_iter()
        .map(|row| DocumentOperation::from_bytes(&row).ok())
        .collect()
}

#[derive(Default)]
pub(crate) struct Archive {
    pages: Vec<Page>,
    recent: Vec<DocumentOperation>,
    positions: RowIndex,
    ordered: Vec<RowSpan>,
    contiguous: OnceLock<Vec<DocumentOperation>>,
    lookup: std::sync::Mutex<Lookup>,
    #[cfg(feature = "collaboration")]
    wire: std::sync::Mutex<WirePage>,
}

#[derive(Default)]
struct Lookup {
    page: Option<usize>,
    records: Vec<DocumentOperation>,
}

#[cfg(feature = "collaboration")]
#[derive(Default)]
struct WirePage {
    index: Option<usize>,
    rows: Vec<Vec<u8>>,
}

fn key(id: OperationId) -> DeltaId {
    DeltaId {
        writer: id.writer,
        sequence: id.sequence,
    }
}

impl Archive {
    // Backfill is ordered by writer and sequence. A large upload must not
    // permanently populate every page in the random access cache.
    #[cfg(feature = "collaboration")]
    pub(crate) fn payload(&self, index: usize) -> Option<Vec<u8>> {
        let page = index / WIDTH;
        if let Some(stored) = self.pages.get(page) {
            let mut cache = self.wire.lock().ok()?;
            if cache.index != Some(page) {
                cache.rows = if stored.encoded.first() == Some(&2) {
                    decode(&stored.encoded)?
                        .iter()
                        .map(DocumentOperation::to_bytes)
                        .collect()
                } else {
                    unpack(&stored.encoded)?
                };
                cache.index = Some(page);
            }
            return cache.rows.get(index % WIDTH).cloned();
        }
        self.at(index).map(DocumentOperation::to_bytes)
    }

    pub(crate) fn release_pages(&mut self) {
        self.contiguous.take();
        *self.lookup.get_mut().unwrap() = Lookup::default();
        for page in &mut self.pages {
            page.expanded.take();
        }
    }

    #[cfg(feature = "collaboration")]
    pub(crate) fn runs(&self) -> Vec<RowSpan> {
        self.ordered.clone()
    }

    fn register(&mut self, id: OperationId, len: usize) -> bool {
        let span = RowSpan {
            first: key(id),
            row: self.len(),
            len,
        };
        if !self.positions.insert(span) {
            return false;
        }
        if let Some(last) = self.ordered.last_mut()
            && last.first.writer == id.writer
            && last.first.sequence.checked_add(last.len as u64) == Some(id.sequence)
        {
            last.len += len;
        } else {
            self.ordered.push(span);
        }
        true
    }

    pub(crate) fn id_at(&self, row: usize) -> OperationId {
        let run = &self.ordered[self.ordered.partition_point(|run| run.row <= row) - 1];
        debug_assert!(row - run.row < run.len);
        OperationId {
            writer: run.first.writer,
            sequence: run.first.sequence + (row - run.row) as u64,
            operation: 0,
        }
    }

    #[cfg(any(feature = "collaboration", test))]
    pub(crate) fn has_writer(&self, writer: [u8; 16]) -> bool {
        self.positions.last(writer).is_some()
    }

    pub(crate) fn len(&self) -> usize {
        self.pages.len() * WIDTH + self.recent.len()
    }
    pub(crate) fn position(&self, id: &OperationId) -> Option<usize> {
        if id.operation != 0 {
            return None;
        }
        self.positions.get(key(*id))
    }
    pub(crate) fn contains(&self, id: &OperationId) -> bool {
        self.position(id).is_some()
    }
    pub(crate) fn index(&self, id: &OperationId) -> usize {
        self.position(id).expect("committed operation")
    }
    pub(crate) fn at(&self, index: usize) -> Option<&DocumentOperation> {
        if let Some(page) = self.pages.get(index / WIDTH) {
            return page.rows().get(index % WIDTH);
        }
        self.recent.get(index - self.pages.len() * WIDTH)
    }
    // Looking up an undo target or retry must not pin its entire page.
    // Only operation_at, which promises a borrowed record, needs OnceLock.
    pub(super) fn with_record<T>(
        &self,
        id: &OperationId,
        read: impl FnOnce(&DocumentOperation) -> T,
    ) -> Option<T> {
        let row = self.position(id)?;
        let index = row / WIDTH;
        let Some(page) = self.pages.get(index) else {
            return Some(read(self.at(row)?));
        };
        if let Some(records) = page.expanded.get() {
            return Some(read(&records[row % WIDTH]));
        }
        let mut lookup = self.lookup.lock().unwrap();
        if lookup.page != Some(index) {
            lookup.records = decode(&page.encoded).expect("validated operation page");
            lookup.page = Some(index);
        }
        Some(read(&lookup.records[row % WIDTH]))
    }
    pub(crate) fn read_row(&self, index: usize) -> Option<DocumentOperation> {
        if index >= self.len() {
            return None;
        }
        self.with_record(&self.id_at(index), Clone::clone)
    }

    pub(crate) fn sealed(&self, page: usize) -> Option<&[u8]> {
        self.pages.get(page).map(|page| page.encoded.as_slice())
    }

    #[cfg(any(feature = "collaboration", test))]
    pub(crate) fn common_prefix(&self, other: &Self) -> usize {
        if std::ptr::eq(self, other) {
            return self.len();
        }
        let pages = self
            .pages
            .iter()
            .zip(&other.pages)
            .take_while(|(a, b)| a.encoded == b.encoded)
            .count();
        let mut shared = pages * WIDTH;
        while shared < self.len().min(other.len())
            && self.id_at(shared) == other.id_at(shared)
            && self.read_row(shared) == other.read_row(shared)
        {
            shared += 1;
        }
        shared
    }

    pub(crate) fn records(&self) -> &[DocumentOperation] {
        if self.pages.is_empty() {
            return &self.recent;
        }
        self.contiguous.get_or_init(|| {
            let mut all = Vec::with_capacity(self.len());
            for page in &self.pages {
                all.extend(decode(&page.encoded).expect("validated operation page"));
            }
            all.extend_from_slice(&self.recent);
            all
        })
    }
    pub(crate) fn suffix(&self, first: usize) -> Option<&[DocumentOperation]> {
        if let Some(index) = first.checked_sub(self.pages.len() * WIDTH) {
            self.recent.get(index..)
        } else {
            self.records().get(first..)
        }
    }
    // A delayed incremental save can straddle sealed pages. Drop each
    // decoded page as soon as the caller has serialized its records.
    pub(crate) fn visit_suffix(
        &self,
        first: usize,
        mut visit: impl FnMut(&DocumentOperation) -> Option<()>,
    ) -> Option<()> {
        for (i, page) in self.pages.iter().enumerate().skip(first / WIDTH) {
            let decoded;
            let rows = if let Some(rows) = page.expanded.get() {
                rows
            } else {
                decoded = decode(&page.encoded)?;
                &decoded
            };
            for row in rows.iter().skip(first.saturating_sub(i * WIDTH)) {
                visit(row)?;
            }
        }
        for row in self
            .recent
            .get(first.saturating_sub(self.pages.len() * WIDTH)..)?
        {
            visit(row)?;
        }
        Some(())
    }
    pub(crate) fn write_pages(&self, first: usize, mut emit: impl FnMut(&[u8])) {
        for page in self.pages.iter().skip(first) {
            emit(&page.encoded);
        }
        for chunk in self
            .recent
            .chunks(WIDTH)
            .skip(first.saturating_sub(self.pages.len()))
        {
            emit(&encode_operations(chunk));
        }
    }
    // On rollback, rebuild only the accepted prefix. Move sealed pages to
    // the replacement archive and build the visible text index just once.
    pub(super) fn restore_into(
        self,
        replica: &mut super::Replica,
        len: usize,
    ) -> Result<(), String> {
        let pages = self.pages.into_iter().map(|page| Cow::Owned(page.encoded));
        let texts = Self::index_prefix(replica, len, pages, &self.recent)?;
        replica.finish_texts(texts);
        replica.log.release_pages();
        Ok(())
    }

    pub(crate) fn preview_into(
        &self,
        replica: &mut super::Replica,
        len: usize,
    ) -> Result<super::checkpoint::TextArchive, String> {
        if len > self.len() {
            return Err("Invalid operation count".into());
        }
        let pages = self
            .pages
            .iter()
            .map(|page| Cow::Borrowed(page.encoded.as_slice()));
        Self::index_prefix(replica, len, pages, &self.recent)
    }

    fn index_prefix<'a>(
        replica: &mut super::Replica,
        len: usize,
        pages: impl Iterator<Item = Cow<'a, [u8]>>,
        recent: &[DocumentOperation],
    ) -> Result<super::checkpoint::TextArchive, String> {
        let mut texts = super::checkpoint::TextArchive::new();
        let mut remaining = len;
        for encoded in pages.take(len.div_ceil(WIDTH)) {
            let size = remaining.min(WIDTH);
            remaining -= size;
            if size == WIDTH
                && let Some(run) = Run::read(&encoded)
                && replica.index_run(&run, &encoded, &mut texts)?
            {
                continue;
            }
            let operations = decode(&encoded).ok_or("Invalid operation page")?;
            replica.index_page(&operations[..size], &mut texts)?;
            if size == WIDTH {
                replica.log.freeze(encoded.into_owned());
            }
        }
        replica.index_page(&recent[..remaining], &mut texts)?;
        Ok(texts)
    }

    pub(super) fn register_run(&mut self, run: &Run, data: &[u8]) -> Result<(), String> {
        debug_assert!(self.recent.is_empty());
        if !self.register(run.first, WIDTH) {
            return Err("Duplicate checkpoint operation".into());
        }
        self.pages.push(Page {
            encoded: data.to_vec(),
            expanded: OnceLock::new(),
        });
        Ok(())
    }
    pub(crate) fn freeze(&mut self, encoded: Vec<u8>) {
        debug_assert_eq!(self.recent.len(), WIDTH);
        self.pages.push(Page {
            encoded,
            expanded: OnceLock::new(),
        });
        self.recent.clear();
    }
    pub(super) fn try_record(
        &mut self,
        id: OperationId,
        op: &DocumentOperation,
        apply: impl FnOnce(&Self) -> Result<(), ApplyError>,
    ) -> Result<ApplyOutcome, RecordError<ApplyError>> {
        if let Some(same) = self.with_record(&id, |prev| prev == op) {
            return if same {
                Ok(ApplyOutcome::Duplicate)
            } else {
                Err(RecordError::ConflictingId)
            };
        }
        apply(self).map_err(RecordError::Apply)?;
        self.contiguous.take();
        if self.recent.len() == WIDTH * 2 {
            let encoded = encode_operations(&self.recent[..WIDTH]);
            self.recent.drain(..WIDTH);
            self.pages.push(Page {
                encoded,
                expanded: OnceLock::new(),
            });
        }
        assert!(self.register(id, 1));
        self.recent.push(op.clone());
        Ok(ApplyOutcome::Applied)
    }

    #[cfg(test)]
    pub(crate) fn decoded_pages(&self) -> usize {
        if self.contiguous.get().is_some() {
            return self.pages.len();
        }
        self.pages
            .iter()
            .filter(|page| page.expanded.get().is_some())
            .count()
    }
}
