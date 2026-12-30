mod connection;
mod pack;
mod receipt;

use crate::{
    BatchOutcome, Delta, DeltaId, DeltaStore, History, PutOutcome, StoredDelta, StoredHistory,
    SyncPage, TargetId,
};
use connection::Connection;
use std::{collections::BTreeSet, io, path::Path};

// The file header contains the application ID "STDL" and the schema version.
const APPLICATION_ID: i64 = 0x5354444c;
const FORMAT_VERSION: i64 = 4;
const INSERT: &std::ffi::CStr = c"INSERT INTO deltas(target, writer, sequence, payload, raw_size)
    VALUES (?1, ?2, ?3, ?4, CAST(?5 AS INTEGER)) ON CONFLICT(target, writer, sequence) DO NOTHING";

/// SQLite calls run on the calling thread. Open a file on a persistent volume.
pub struct SqliteStore(Connection);

impl SqliteStore {
    /// Create a new store or open an existing store of a supported version.
    /// An existing file belonging to another application is rejected.
    ///
    /// ```
    /// use deltalith_store::SqliteStore;
    /// let directory = std::env::temp_dir().join(format!("deltalith-example-{}", std::process::id()));
    /// std::fs::create_dir(&directory)?;
    /// let path = directory.join("sync.sqlite3");
    ///
    /// let store = SqliteStore::open(&path)?;
    ///
    /// assert!(path.is_file());
    /// drop(store);
    /// std::fs::remove_file(path)?;
    /// std::fs::remove_dir(directory)?;
    /// # Ok::<(), std::io::Error>(())
    /// ```
    pub fn open(path: impl AsRef<Path>) -> io::Result<Self> {
        let mut db = Connection::open(path.as_ref())?;
        db.execute(c"PRAGMA synchronous = FULL", &[])?;
        db.execute(c"BEGIN IMMEDIATE", &[])?;
        let app = db.integer(c"PRAGMA application_id", &[])?;
        let version = db.integer(c"PRAGMA user_version", &[])?;
        match (app, version) {
            (APPLICATION_ID, 1..=FORMAT_VERSION) => {}
            (0, 0) if db.integer(c"SELECT count(*) FROM sqlite_schema", &[])? == 0 => {
                db.execute(
                    c"CREATE TABLE deltas (
                    target BLOB NOT NULL CHECK (length(target) = 16),
                    writer BLOB NOT NULL CHECK (length(writer) = 16),
                    sequence BLOB NOT NULL CHECK (length(sequence) = 8),
                    payload BLOB NOT NULL,
                    PRIMARY KEY (target, writer, sequence)
                ) WITHOUT ROWID",
                    &[],
                )?;
                db.execute(c"PRAGMA application_id = 0x5354444c", &[])?;
            }
            (APPLICATION_ID, _) => {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("unsupported delta store version {version}"),
                ));
            }
            _ => {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "not a Deltalith delta store",
                ));
            }
        }
        if version < 2 {
            db.execute(
                c"CREATE TABLE packs (
                    target BLOB NOT NULL, writer BLOB NOT NULL, start BLOB NOT NULL,
                    records BLOB NOT NULL, PRIMARY KEY (target, writer, start)
                ) WITHOUT ROWID",
                &[],
            )?;
        }
        if version < 3 {
            db.execute(
                c"ALTER TABLE deltas ADD COLUMN raw_size INTEGER NOT NULL DEFAULT 0",
                &[],
            )?;
        }
        if version < FORMAT_VERSION {
            db.execute(c"PRAGMA user_version = 4", &[])?;
        }
        // Closing on any earlier error rolls back the entire initialization.
        db.execute(c"COMMIT", &[])?;
        Ok(Self(db))
    }

    /// Pack the history of one target, then return free database pages to the filesystem.
    /// The target's CRDT may select IDs whose effects are subsumed by the remaining
    /// replay, including for offline replicas with concurrent edits. Return an empty
    /// set when every operation may still be needed. Only replayable records are
    /// passed to the policy, in memory under a SQLite write lock. The return
    /// value counts newly subsumed IDs. Retired writes use at most 32 bytes per payload
    /// for retry verification, in addition to their packed IDs.
    ///
    /// The replacement commits atomically. An error reclaiming disk space after
    /// that commit can be retried by calling this method again.
    ///
    /// ```
    /// use deltalith_store::{SqliteStore, TargetId};
    /// let path = std::env::temp_dir().join(format!("deltalith-pack-{}.db", std::process::id()));
    /// let mut store = SqliteStore::open(&path)?;
    ///
    /// let subsumed = store.compact(TargetId([1; 16]), |_| Default::default())?;
    ///
    /// assert_eq!(subsumed, 0);
    /// # drop(store);
    /// # std::fs::remove_file(path)?;
    /// # Ok::<(), std::io::Error>(())
    /// ```
    pub fn compact(
        &mut self,
        target: TargetId,
        subsumed: impl FnOnce(&History) -> BTreeSet<DeltaId>,
    ) -> io::Result<usize> {
        let count = self
            .0
            .write_transaction(|db| pack::compact(db, target, subsumed))?;
        if self.0.integer(c"PRAGMA freelist_count", &[])? > 0 {
            self.0.execute(c"VACUUM", &[])?;
        }
        Ok(count)
    }
}

fn decode_payload(payload: &[u8], size: i64) -> io::Result<std::borrow::Cow<'_, [u8]>> {
    if size == 0 {
        return Ok(std::borrow::Cow::Borrowed(payload));
    }
    usize::try_from(size)
        .ok()
        .and_then(|len| {
            crate::compression::decompress(payload, len).filter(|bytes| bytes.len() == len)
        })
        .map(std::borrow::Cow::Owned)
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "invalid compressed delta"))
}

// Both arms share one SQLite read snapshot during concurrent compaction.
fn visit_records(
    db: &mut Connection,
    target: TargetId,
    page_start: Option<DeltaId>,
    known: impl Fn(DeltaId) -> bool,
    mut visit: impl FnMut(DeltaId, bool, &[u8]),
) -> io::Result<()> {
    let first = page_start.unwrap_or(DeltaId {
        writer: [0; 16],
        sequence: 0,
    });
    let sequence = first.sequence.to_be_bytes();
    let base = (first.sequence & !255).to_be_bytes();
    // Both tables use (target,writer,sequence) key order. A cursor inside
    // a partially packed interval must include its pack and any loose holes.
    let mut rows = db.prepare(
        c"SELECT writer, sequence, payload, 0, raw_size FROM deltas
            WHERE target = ?1 AND (writer, sequence) >= (?2, ?3)
          UNION ALL SELECT writer, start, records, 1, 0 FROM packs
            WHERE target = ?1 AND (writer, start) >= (?2, ?4)
          ORDER BY 1,2",
        &[&target.0, &first.writer, &sequence, &base],
    )?;
    let mut block = None;
    let mut loose_bytes = 0usize;
    while let Some(row) = rows.next()? {
        let writer = row
            .blob(0)?
            .try_into()
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "invalid writer ID"))?;
        let sequence = row
            .blob(1)?
            .try_into()
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidData, "invalid sequence"))?;
        let id = DeltaId {
            writer,
            sequence: u64::from_be_bytes(sequence),
        };
        let current = DeltaId {
            sequence: id.sequence & !255,
            ..id
        };
        if page_start.is_some() && block.is_some_and(|previous| current != previous) {
            break;
        }
        let mut emit = |key, skip, bytes: &[u8]| {
            if key >= first {
                block = Some(current);
                visit(key, skip, bytes);
            }
        };
        if row.integer(3)? == 0 {
            if known(id) {
                emit(id, true, &[]);
            } else {
                let payload = decode_payload(row.blob(2)?, row.integer(4)?)?;
                loose_bytes = loose_bytes.saturating_add(payload.len());
                emit(id, false, &payload);
                if page_start.is_some() && loose_bytes > crate::PAGE_BYTES {
                    break;
                }
            }
        } else if row.blob(2)?.starts_with(pack::DENSE)
            && id.sequence & 255 == 0
            && (0..256).all(|offset| {
                known(DeltaId {
                    sequence: id.sequence + offset,
                    ..id
                })
            })
        {
            // Only dense pages guarantee there are no holes in this range.
            for offset in 0..256 {
                emit(
                    DeltaId {
                        sequence: id.sequence + offset,
                        ..id
                    },
                    true,
                    &[],
                );
            }
        } else {
            pack::visit(row.blob(2)?, id.sequence, |sequence, covered, bytes| {
                let key = DeltaId { sequence, ..id };
                emit(key, covered || known(key), bytes)
            })?;
        }
    }
    Ok(())
}

impl DeltaStore for SqliteStore {
    type Error = io::Error;
    const DURABLE: bool = true;

    async fn load(&mut self, target: TargetId) -> io::Result<StoredHistory> {
        let mut history = StoredHistory::new();
        visit_records(
            &mut self.0,
            target,
            None,
            |_| false,
            |id, covered, bytes| {
                history.insert(
                    id,
                    if covered {
                        StoredDelta::Subsumed
                    } else {
                        StoredDelta::Replay(bytes.to_vec())
                    },
                );
            },
        )?;
        Ok(history)
    }

    async fn sync_page(
        &mut self,
        target: TargetId,
        after: Option<DeltaId>,
        known: impl Fn(DeltaId) -> bool,
    ) -> io::Result<SyncPage> {
        let first = match after {
            None => DeltaId {
                writer: [0; 16],
                sequence: 0,
            },
            Some(id) if id.sequence != u64::MAX => DeltaId {
                sequence: id.sequence + 1,
                ..id
            },
            Some(id) => {
                let Some(next) = u128::from_be_bytes(id.writer).checked_add(1) else {
                    return Ok(SyncPage::new());
                };
                DeltaId {
                    writer: next.to_be_bytes(),
                    sequence: 0,
                }
            }
        };
        let mut page = SyncPage::new();
        visit_records(
            &mut self.0,
            target,
            Some(first),
            known,
            |id, skip, bytes| {
                page.insert(id, (!skip).then(|| bytes.to_vec()));
            },
        )?;
        // Packed and loose writes interleave. Trim only after sorting them so
        // no unvisited hole can fall behind the cursor. One large row may stand alone.
        let mut total = 0usize;
        let mut cutoff = None;
        for (i, (&id, payload)) in page.iter().enumerate() {
            total = total.saturating_add(payload.as_ref().map_or(0, Vec::len));
            if i > 0 && total > crate::PAGE_BYTES {
                cutoff = Some(id);
                break;
            }
        }
        if let Some(id) = cutoff {
            page.split_off(&id);
        }
        Ok(page)
    }

    async fn put(&mut self, delta: &Delta) -> io::Result<PutOutcome> {
        self.0.write_transaction(|db| insert(db, delta))
    }

    async fn put_batch(&mut self, deltas: &[Delta]) -> io::Result<BatchOutcome> {
        use std::ops::ControlFlow;
        self.0.try_write(|db| {
            let mut outcomes = Vec::with_capacity(deltas.len());
            for delta in deltas {
                let outcome = insert(db, delta)?;
                if outcome == PutOutcome::Conflict {
                    return Ok(ControlFlow::Break(BatchOutcome::Conflict(delta.id)));
                }
                outcomes.push(outcome);
            }
            Ok(ControlFlow::Continue(BatchOutcome::Committed(outcomes)))
        })
    }
}

fn insert(db: &mut Connection, delta: &Delta) -> io::Result<PutOutcome> {
    // SQLite integers are signed. Fixed-width big-endian bytes preserve
    // the complete u64 range and its ordering in the primary key.
    let sequence = delta.id.sequence.to_be_bytes();
    let compressed = crate::compression::compress(&delta.payload);
    let size = compressed
        .as_ref()
        .map_or(0, |_| delta.payload.len())
        .to_string();
    let payload = compressed.as_deref().unwrap_or(&delta.payload);
    let params: &[&[u8]] = &[
        &delta.target.0,
        &delta.id.writer,
        &sequence,
        payload,
        size.as_bytes(),
    ];
    if let Some(outcome) = pack::check_retry(db, delta)? {
        return Ok(outcome);
    }
    db.execute(INSERT, params)?;
    if db.changes() == 1 {
        pack::seal_page(db, delta)?;
        return Ok(PutOutcome::Inserted);
    }
    // Records are immutable, so this comparison remains valid across
    // connections. A conflicting retry must never replace the original.
    let keys = &params[..3];
    let mut query = db.prepare(
        c"SELECT payload, raw_size FROM deltas
            WHERE target = ?1 AND writer = ?2 AND sequence = ?3",
        keys,
    )?;
    let row = query
        .next()?
        .ok_or_else(|| io::Error::other("missing delta"))?;
    let original = decode_payload(row.blob(0)?, row.integer(1)?)?;
    Ok(if *original == delta.payload {
        PutOutcome::AlreadyPresent
    } else {
        PutOutcome::Conflict
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::path::PathBuf;
    use std::process::{self, Command};
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::task::{Context, Poll, Waker};

    struct TestDb(PathBuf);

    impl TestDb {
        fn new() -> Self {
            static NEXT: AtomicUsize = AtomicUsize::new(0);
            let path = std::env::temp_dir().join(format!(
                "deltalith-store-{}-{}",
                process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            fs::create_dir(&path).unwrap();
            Self(path)
        }

        fn path(&self) -> PathBuf {
            self.0.join("sync.sqlite3")
        }
    }

    impl Drop for TestDb {
        fn drop(&mut self) {
            fs::remove_dir_all(&self.0).unwrap();
        }
    }

    // The native adapter completes its I/O on the calling thread.
    fn run<F: Future>(future: F) -> F::Output {
        let Poll::Ready(result) = std::pin::pin!(future)
            .as_mut()
            .poll(&mut Context::from_waker(Waker::noop()))
        else {
            panic!("SQLite operation suspended");
        };
        result
    }

    fn delta(target: u8, sequence: u64, payload: &[u8]) -> Delta {
        Delta {
            target: TargetId([target; 16]),
            id: DeltaId {
                writer: [3; 16],
                sequence,
            },
            payload: payload.into(),
        }
    }

    #[test]
    fn reopening_restores_only_the_requested_targets_exact_ids_and_bytes() {
        let db = TestDb::new();
        let a = delta(1, 0, &[]);
        let b = delta(1, u64::MAX, &[0, 255, 39]);
        let other = delta(2, 0, &[7]);
        let mut store = SqliteStore::open(db.path()).unwrap();
        for record in [&b, &other, &a] {
            run(store.put(record)).unwrap();
        }
        drop(store);

        let mut reopened = SqliteStore::open(db.path()).unwrap();
        let history = run(reopened.load(a.target)).unwrap();

        assert_eq!(
            history,
            StoredHistory::from([
                (a.id, StoredDelta::Replay(a.payload)),
                (b.id, StoredDelta::Replay(b.payload))
            ])
        );
    }

    #[test]
    fn identical_and_conflicting_retries_preserve_the_first_commit_across_connections() {
        let db = TestDb::new();
        let mut store = SqliteStore::open(db.path()).unwrap();
        let mut retry = SqliteStore::open(db.path()).unwrap();
        let original = delta(1, 7, &[42]);
        let conflict = delta(1, 7, &[0]);
        run(store.put(&original)).unwrap();

        let duplicate = run(retry.put(&original)).unwrap();
        let rejected = run(retry.put(&conflict)).unwrap();
        let history = run(store.load(original.target)).unwrap();

        assert_eq!(duplicate, PutOutcome::AlreadyPresent);
        assert_eq!(rejected, PutOutcome::Conflict);
        assert_eq!(
            history,
            StoredHistory::from([(original.id, StoredDelta::Replay(original.payload))])
        );
    }

    #[test]
    fn a_failed_write_can_be_retried_without_advertising_it_as_saved() {
        let db = TestDb::new();
        let mut store = SqliteStore::open(db.path()).unwrap();
        let record = delta(1, 1, &[42]);
        store.0.execute(c"PRAGMA query_only = ON", &[]).unwrap();

        let failure = run(store.put(&record));
        let after_failure = run(store.load(record.target)).unwrap();
        store.0.execute(c"PRAGMA query_only = OFF", &[]).unwrap();
        let retry = run(store.put(&record)).unwrap();

        assert!(failure.is_err());
        assert!(after_failure.is_empty());
        assert_eq!(retry, PutOutcome::Inserted);
    }

    #[test]
    fn batch_conflict_rolls_back_a_sealed_page_and_preserves_retries() {
        let db = TestDb::new();
        let mut store = SqliteStore::open(db.path()).unwrap();
        let prefix: Vec<_> = (0..255).map(|n| delta(1, n, &[n as u8])).collect();
        let _ = run(store.put_batch(&prefix)).unwrap();
        let last = delta(1, 255, &[255]);
        let saved = delta(1, 256, &[0]);
        run(store.put(&saved)).unwrap();

        let conflict = run(store.put_batch(&[last.clone(), delta(1, 256, &[1])])).unwrap();
        drop(store);
        let mut store = SqliteStore::open(db.path()).unwrap();
        let persisted = run(store.load(last.target)).unwrap();
        let retry = run(store.put_batch(&[last.clone(), saved.clone()])).unwrap();

        assert_eq!(conflict, BatchOutcome::Conflict(saved.id));
        assert_eq!(persisted.len(), 256);
        assert!(!persisted.contains_key(&last.id));
        assert_eq!(persisted[&saved.id], StoredDelta::Replay(vec![0]));
        assert_eq!(
            retry,
            BatchOutcome::Committed(vec![PutOutcome::Inserted, PutOutcome::AlreadyPresent])
        );
    }

    #[test]
    fn a_byte_limit_inside_a_sparse_pack_keeps_late_arrivals_in_order() {
        let db = TestDb::new();
        let mut store = SqliteStore::open(db.path()).unwrap();
        let target = TargetId([1; 16]);
        for n in [0, 4, 250] {
            run(store.put(&delta(1, n, &[n as u8]))).unwrap();
        }
        store.compact(target, |_| BTreeSet::new()).unwrap();
        run(store.put(&delta(1, 1, &vec![1; crate::PAGE_BYTES]))).unwrap();
        run(store.put(&delta(1, 2, &[2]))).unwrap();
        let mut after = None;
        let mut ids = Vec::new();

        loop {
            let page = run(store.sync_page(target, after, |id| id.sequence == 250)).unwrap();
            if page.is_empty() {
                break;
            }
            after = page.last_key_value().map(|(&id, _)| id);
            ids.extend(page.keys().map(|id| id.sequence));
        }

        assert_eq!(ids, [0, 1, 2, 4, 250]);
    }

    #[test]
    fn sync_keeps_known_ids_and_reads_only_missing_payloads() {
        let db = TestDb::new();
        let mut store = SqliteStore::open(db.path()).unwrap();
        for sequence in 0..513 {
            run(store.put(&delta(1, sequence, &[sequence as u8]))).unwrap();
        }

        let mut history = SyncPage::new();
        let mut sizes = Vec::new();
        loop {
            let after = history.last_key_value().map(|(&id, _)| id);
            let page =
                run(store.sync_page(TargetId([1; 16]), after, |id| id.sequence != 258)).unwrap();
            if page.is_empty() {
                break;
            }
            sizes.push(page.len());
            history.extend(page);
        }

        assert_eq!(sizes, [256, 256, 1]);

        assert_eq!(history.len(), 513);
        assert_eq!(history.values().flatten().count(), 1);
        assert_eq!(history[&delta(1, 258, &[]).id], Some(vec![2]));
    }

    #[test]
    fn sequential_writes_pack_complete_pages_and_preserve_retries_after_restart() {
        let db = TestDb::new();
        let mut store = SqliteStore::open(db.path()).unwrap();
        let mut expected = StoredHistory::new();
        for sequence in 0..513 {
            let record = delta(1, sequence, &[sequence as u8; 512]);
            run(store.put(&record)).unwrap();
            expected.insert(record.id, StoredDelta::Replay(record.payload));
        }
        drop(store);

        let mut reopened = SqliteStore::open(db.path()).unwrap();
        let pages = reopened
            .0
            .integer(c"SELECT count(*) FROM packs", &[])
            .unwrap();
        let loose = reopened
            .0
            .integer(c"SELECT count(*) FROM deltas", &[])
            .unwrap();
        let retry = run(reopened.put(&delta(1, 255, &[255; 512]))).unwrap();
        let conflict = run(reopened.put(&delta(1, 256, &[1; 512]))).unwrap();
        let history = run(reopened.load(TargetId([1; 16]))).unwrap();

        assert_eq!(pages, 2);
        assert_eq!(loose, 1);
        assert_eq!(retry, PutOutcome::AlreadyPresent);
        assert_eq!(conflict, PutOutcome::Conflict);
        assert_eq!(history, expected);
    }

    #[test]
    fn packing_reduces_file_size_and_preserves_every_required_payload() {
        let db = TestDb::new();
        let mut store = SqliteStore::open(db.path()).unwrap();
        let target = TargetId([1; 16]);
        // Opaque operations with a common header but distinct, significant tails.
        let mut expected = StoredHistory::new();
        // Backfill the highest sequence first to exercise explicit compaction
        // of out-of-order writes that did not seal a page on insertion.
        for sequence in (0..1024).rev() {
            let mut record = delta(1, sequence, &[0xab; 200]);
            record.payload.extend(sequence.to_le_bytes());
            run(store.put(&record)).unwrap();
            expected.insert(record.id, StoredDelta::Replay(record.payload));
        }
        let before = fs::metadata(db.path()).unwrap().len();

        store.compact(target, |_| BTreeSet::new()).unwrap();
        let after = fs::metadata(db.path()).unwrap().len();
        let mut reopened = SqliteStore::open(db.path()).unwrap();
        let restored = run(reopened.load(target)).unwrap();

        assert!(after < before, "{before} -> {after} bytes");
        assert_eq!(restored, expected);
    }

    #[test]
    fn packed_ids_bind_retries_and_leave_sequence_holes_open() {
        let db = TestDb::new();
        let mut store = SqliteStore::open(db.path()).unwrap();
        let mut writer = SqliteStore::open(db.path()).unwrap();
        let old = delta(1, u64::MAX - 2, &[1]);
        let winner = delta(1, u64::MAX, &[3]);
        let late = delta(1, u64::MAX - 1, &[2]);
        let other = delta(2, old.id.sequence, &[4]);
        for record in [&old, &winner, &other] {
            run(writer.put(record)).unwrap();
        }

        store
            .compact(old.target, |_| BTreeSet::from([old.id]))
            .unwrap();
        let duplicate = run(writer.put(&old)).unwrap();
        let conflict = run(writer.put(&delta(1, old.id.sequence, &[9]))).unwrap();
        let inserted = run(writer.put(&late)).unwrap();
        store
            .compact(old.target, |_| BTreeSet::from([late.id]))
            .unwrap();
        let restored = run(writer.load(old.target)).unwrap();
        let untouched = run(writer.load(other.target)).unwrap();

        assert_eq!(duplicate, PutOutcome::AlreadyPresent);
        assert_eq!(conflict, PutOutcome::Conflict);
        assert_eq!(inserted, PutOutcome::Inserted);
        assert_eq!(
            restored,
            StoredHistory::from([
                (old.id, StoredDelta::Subsumed),
                (late.id, StoredDelta::Subsumed),
                (winner.id, StoredDelta::Replay(winner.payload)),
            ])
        );
        assert_eq!(
            untouched,
            StoredHistory::from([(other.id, StoredDelta::Replay(other.payload))])
        );
    }

    #[test]
    fn compressed_payloads_survive_packing_and_retries() {
        let db = TestDb::new();
        let mut store = SqliteStore::open(db.path()).unwrap();
        let record = delta(1, 0, &[42; 4096]);
        run(store.put(&record)).unwrap();

        let size = store
            .0
            .integer(c"SELECT length(payload) FROM deltas", &[])
            .unwrap();
        let retry = run(store.put(&record)).unwrap();
        store.compact(record.target, |_| BTreeSet::new()).unwrap();
        let mut reopened = SqliteStore::open(db.path()).unwrap();
        let packed_retry = run(reopened.put(&record)).unwrap();
        let conflict = run(reopened.put(&delta(1, 0, &[43; 4096]))).unwrap();
        let restored = run(reopened.load(record.target)).unwrap();

        assert!(size < 4096);
        assert_eq!(retry, PutOutcome::AlreadyPresent);
        assert_eq!(packed_retry, PutOutcome::AlreadyPresent);
        assert_eq!(conflict, PutOutcome::Conflict);
        assert_eq!(
            restored,
            StoredHistory::from([(record.id, StoredDelta::Replay(record.payload))])
        );
    }

    #[test]
    fn retiring_a_large_value_reclaims_its_pages_and_still_checks_retries() {
        let db = TestDb::new();
        let mut store = SqliteStore::open(db.path()).unwrap();
        // Use high-entropy bytes so the initial value occupies real pages.
        let bytes = (0u32..65_536)
            .flat_map(|i| i.wrapping_mul(0x9e37_79b1).to_le_bytes())
            .collect::<Vec<_>>();
        let old = delta(1, 0, &bytes);
        let changed = delta(1, 0, &vec![0x46; old.payload.len()]);
        let latest = delta(1, 1, &vec![0x47; 128 * 1024]);
        run(store.put(&old)).unwrap();
        run(store.put(&latest)).unwrap();
        let before = fs::metadata(db.path()).unwrap().len();

        store
            .compact(old.target, |_| BTreeSet::from([old.id]))
            .unwrap();
        store.compact(old.target, |_| BTreeSet::new()).unwrap();
        let mut reopened = SqliteStore::open(db.path()).unwrap();
        let after = fs::metadata(db.path()).unwrap().len();
        let retry = run(reopened.put(&old)).unwrap();
        let conflict = run(reopened.put(&changed)).unwrap();
        let restored = run(reopened.load(old.target)).unwrap();

        assert!(before >= after + 240 * 1024, "{before} -> {after} bytes");
        assert_eq!(retry, PutOutcome::AlreadyPresent);
        assert_eq!(conflict, PutOutcome::Conflict);
        assert_eq!(
            restored,
            StoredHistory::from([
                (old.id, StoredDelta::Subsumed),
                (latest.id, StoredDelta::Replay(latest.payload))
            ])
        );
    }

    #[test]
    fn a_version_one_store_can_be_compacted_on_open() {
        let db = TestDb::new();
        let old = delta(1, 0, &[42]);
        let mut store = SqliteStore::open(db.path()).unwrap();
        run(store.put(&old)).unwrap();
        store.0.execute(c"DROP TABLE packs", &[]).unwrap();
        store
            .0
            .execute(c"ALTER TABLE deltas DROP COLUMN raw_size", &[])
            .unwrap();
        store.0.execute(c"PRAGMA user_version = 1", &[]).unwrap();
        drop(store);

        let mut upgraded = SqliteStore::open(db.path()).unwrap();
        upgraded.compact(old.target, |_| BTreeSet::new()).unwrap();
        let history = run(upgraded.load(old.target)).unwrap();

        assert_eq!(
            history,
            StoredHistory::from([(old.id, StoredDelta::Replay(old.payload))])
        );
    }

    #[test]
    fn a_failed_compaction_rolls_back_and_can_be_retried_on_the_same_connection() {
        let db = TestDb::new();
        let mut store = SqliteStore::open(db.path()).unwrap();
        let old = delta(1, 0, &vec![0; 128 * 1024]);
        let winner = delta(1, 1, &[1]);
        let unknown = delta(1, 2, &[2]);
        run(store.put(&old)).unwrap();
        run(store.put(&winner)).unwrap();
        let before = run(store.load(old.target)).unwrap();

        let invalid = store.compact(old.target, |_| BTreeSet::from([old.id, unknown.id]));
        let after = run(store.load(old.target)).unwrap();
        let retry = store
            .compact(old.target, |_| BTreeSet::from([old.id]))
            .unwrap();

        assert_eq!(invalid.unwrap_err().kind(), io::ErrorKind::InvalidInput);
        assert_eq!(after, before);
        assert_eq!(retry, 1);
    }

    #[test]
    fn process_exit_during_compaction_recovers_previous_packs_and_loose_writes() {
        let db = TestDb::new();
        let mut store = SqliteStore::open(db.path()).unwrap();
        let old = delta(1, 0, &[0]);
        let first = delta(1, 1, &vec![1; 1024 * 1024]);
        let second = delta(1, 2, &[2]);
        run(store.put(&old)).unwrap();
        run(store.put(&first)).unwrap();
        store
            .compact(old.target, |_| BTreeSet::from([old.id]))
            .unwrap();
        run(store.put(&second)).unwrap();
        let before = run(store.load(old.target)).unwrap();
        drop(store);
        let mut child = Command::new(std::env::current_exe().unwrap());
        child
            .args([
                "--ignored",
                "--exact",
                "sqlite::tests::exit_after_replacing_compacted_rows",
            ])
            .env("DELTALITH_COMPACTION_TEST_DB", db.path());

        let status = child.status().unwrap();
        let mut reopened = SqliteStore::open(db.path()).unwrap();
        let recovered = run(reopened.load(old.target)).unwrap();
        let retry = reopened
            .compact(old.target, |_| BTreeSet::from([first.id]))
            .unwrap();

        assert_eq!(status.code(), Some(74));
        assert_eq!(recovered, before);
        assert_eq!(retry, 1);
    }

    #[test]
    #[ignore = "child process for the interrupted compaction test"]
    fn exit_after_replacing_compacted_rows() {
        let Some(path) = std::env::var_os("DELTALITH_COMPACTION_TEST_DB") else {
            return;
        };
        let mut store = SqliteStore::open(path).unwrap();
        let first = delta(1, 1, &[1]);
        store.0.execute(c"PRAGMA cache_size = 2", &[]).unwrap();

        store
            .0
            .write_transaction::<()>(|db| {
                pack::compact(db, first.target, |_| BTreeSet::from([first.id]))?;
                process::exit(74);
            })
            .unwrap();
    }

    #[test]
    fn an_unknown_format_version_is_preserved_and_rejected() {
        let db = TestDb::new();
        let mut store = SqliteStore::open(db.path()).unwrap();
        store.0.execute(c"PRAGMA user_version = 99", &[]).unwrap();

        let error = SqliteStore::open(db.path()).err().unwrap();
        let version = store.0.integer(c"PRAGMA user_version", &[]).unwrap();

        assert_eq!(error.kind(), io::ErrorKind::InvalidData);
        assert_eq!(version, 99);
    }

    #[test]
    fn transient_databases_cannot_acknowledge_durable_writes() {
        let path = ":memory:";

        let error = SqliteStore::open(path).err().unwrap();

        assert_eq!(error.kind(), io::ErrorKind::InvalidInput);
    }

    #[test]
    fn process_exit_during_a_write_restores_only_committed_history() {
        let db = TestDb::new();
        let committed = delta(1, 0, &[255]);
        let mut store = SqliteStore::open(db.path()).unwrap();
        run(store.put(&committed)).unwrap();
        drop(store);
        let mut child = Command::new(std::env::current_exe().unwrap());
        child
            .args([
                "--ignored",
                "--exact",
                "sqlite::tests::exit_with_an_open_write_transaction",
            ])
            .env("DELTALITH_CRASH_TEST_DB", db.path());

        let status = child.status().unwrap();
        let mut reopened = SqliteStore::open(db.path()).unwrap();
        let history = run(reopened.load(committed.target)).unwrap();

        assert_eq!(status.code(), Some(73));
        assert_eq!(
            history,
            StoredHistory::from([(committed.id, StoredDelta::Replay(committed.payload))])
        );
    }

    #[test]
    #[ignore = "child process for the interrupted write test"]
    fn exit_with_an_open_write_transaction() {
        let Some(path) = std::env::var_os("DELTALITH_CRASH_TEST_DB") else {
            return;
        };
        let mut store = SqliteStore::open(path).unwrap();
        let record = delta(1, 1, &vec![42; 1024 * 1024]);
        store.0.execute(c"PRAGMA cache_size = 2", &[]).unwrap();
        store.0.execute(c"BEGIN IMMEDIATE", &[]).unwrap();

        store
            .0
            .execute(
                INSERT,
                &[
                    &record.target.0,
                    &record.id.writer,
                    &record.id.sequence.to_be_bytes(),
                    &record.payload,
                    b"0",
                ],
            )
            .unwrap();

        // Terminate with dirty pages and a rollback journal, skipping all destructors.
        process::exit(73);
    }
}
