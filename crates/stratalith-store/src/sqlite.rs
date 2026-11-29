mod connection;
mod pack;
mod receipt;

use crate::{
    Delta, DeltaId, DeltaStore, History, PutOutcome, StoredDelta, StoredHistory, TargetId,
};
use connection::Connection;
use std::{collections::BTreeSet, io, path::Path};

// The file header contains the application ID "STDL" and the schema version.
const APPLICATION_ID: i64 = 0x5354444c;
const FORMAT_VERSION: i64 = 2;
const INSERT: &std::ffi::CStr = c"INSERT INTO deltas(target, writer, sequence, payload)
    VALUES (?1, ?2, ?3, ?4) ON CONFLICT(target, writer, sequence) DO NOTHING";

/// SQLite calls run on the calling thread. Open a file on a persistent volume.
pub struct SqliteStore(Connection);

impl SqliteStore {
    /// Create a new store or open an existing store of a supported version.
    /// An existing file belonging to another application is rejected.
    ///
    /// ```
    /// use stratalith_store::SqliteStore;
    /// let directory = std::env::temp_dir().join(format!("stratalith-example-{}", std::process::id()));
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
            (APPLICATION_ID, 1 | FORMAT_VERSION) => {}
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
                    "not a Stratalith delta store",
                ));
            }
        }
        if version < FORMAT_VERSION {
            db.execute(
                c"CREATE TABLE packs (
                    target BLOB NOT NULL, writer BLOB NOT NULL, start BLOB NOT NULL,
                    records BLOB NOT NULL, PRIMARY KEY (target, writer, start)
                ) WITHOUT ROWID",
                &[],
            )?;
            db.execute(c"PRAGMA user_version = 2", &[])?;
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
    /// use stratalith_store::{SqliteStore, TargetId};
    /// let path = std::env::temp_dir().join(format!("stratalith-pack-{}.db", std::process::id()));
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

// Both arms share one SQLite read snapshot during concurrent compaction.
fn visit_records(
    db: &mut Connection,
    target: TargetId,
    mut visit: impl FnMut(DeltaId, bool, &[u8]),
) -> io::Result<()> {
    let mut rows = db.prepare(
        c"SELECT writer, sequence, payload, 0 FROM deltas WHERE target = ?1
              UNION ALL SELECT writer, start, records, 1 FROM packs WHERE target = ?1",
        &[&target.0],
    )?;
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
        let payload = row.blob(2)?;
        if row.integer(3)? == 0 {
            visit(id, false, payload);
        } else {
            pack::visit(payload, id.sequence, |sequence, covered, bytes| {
                visit(DeltaId { sequence, ..id }, covered, bytes)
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
        visit_records(&mut self.0, target, |id, covered, bytes| {
            history.insert(
                id,
                if covered {
                    StoredDelta::Subsumed
                } else {
                    StoredDelta::Replay(bytes.to_vec())
                },
            );
        })?;
        Ok(history)
    }

    async fn put(&mut self, delta: &Delta) -> io::Result<PutOutcome> {
        // SQLite integers are signed. Fixed-width big-endian bytes preserve
        // the complete u64 range and its ordering in the primary key.
        let sequence = delta.id.sequence.to_be_bytes();
        let params: &[&[u8]] = &[&delta.target.0, &delta.id.writer, &sequence, &delta.payload];
        self.0.write_transaction(|db| {
            if let Some(outcome) = pack::check_retry(db, delta)? {
                return Ok(outcome);
            }
            db.execute(INSERT, params)?;
            if db.changes() == 1 {
                return Ok(PutOutcome::Inserted);
            }
            // Records are immutable, so this comparison remains valid across
            // connections. A conflicting retry must never replace the original.
            let identical = db.integer(
                c"SELECT payload = ?4 FROM deltas
            WHERE target = ?1 AND writer = ?2 AND sequence = ?3",
                params,
            )?;
            Ok(if identical == 1 {
                PutOutcome::AlreadyPresent
            } else {
                PutOutcome::Conflict
            })
        })
    }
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
                "stratalith-store-{}-{}",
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
    fn packing_reduces_file_size_and_preserves_every_required_payload() {
        let db = TestDb::new();
        let mut store = SqliteStore::open(db.path()).unwrap();
        let target = TargetId([1; 16]);
        // Opaque operations with a common header but distinct, significant tails.
        let mut expected = StoredHistory::new();
        for sequence in 0..1024 {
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
    fn retiring_a_large_value_reclaims_its_pages_and_still_checks_retries() {
        let db = TestDb::new();
        let mut store = SqliteStore::open(db.path()).unwrap();
        let old = delta(1, 0, &vec![0x45; 256 * 1024]);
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
            .env("STRATALITH_COMPACTION_TEST_DB", db.path());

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
        let Some(path) = std::env::var_os("STRATALITH_COMPACTION_TEST_DB") else {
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
            .env("STRATALITH_CRASH_TEST_DB", db.path());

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
        let Some(path) = std::env::var_os("STRATALITH_CRASH_TEST_DB") else {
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
                ],
            )
            .unwrap();

        // Terminate with dirty pages and a rollback journal, skipping all destructors.
        process::exit(73);
    }
}
