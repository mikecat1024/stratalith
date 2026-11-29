mod connection;

use crate::{Delta, DeltaId, DeltaStore, History, PutOutcome, TargetId};
use connection::Connection;
use std::{io, path::Path};

// The file header contains the application ID "STDL" and the schema version.
const APPLICATION_ID: i64 = 0x5354444c;
const FORMAT_VERSION: i64 = 1;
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
            (APPLICATION_ID, FORMAT_VERSION) => {}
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
                db.execute(c"PRAGMA user_version = 1", &[])?;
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
        // Closing on any earlier error rolls back the entire initialization.
        db.execute(c"COMMIT", &[])?;
        Ok(Self(db))
    }
}

impl DeltaStore for SqliteStore {
    type Error = io::Error;
    const DURABLE: bool = true;

    async fn load(&mut self, target: TargetId) -> io::Result<History> {
        let mut rows = self.0.prepare(
            c"SELECT writer, sequence, payload FROM deltas WHERE target = ?1",
            &[&target.0],
        )?;
        let mut history = History::new();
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
            history.insert(id, row.blob(2)?.to_vec());
        }
        Ok(history)
    }

    async fn put(&mut self, delta: &Delta) -> io::Result<PutOutcome> {
        // SQLite integers are signed. Fixed-width big-endian bytes preserve
        // the complete u64 range and its ordering in the primary key.
        let sequence = delta.id.sequence.to_be_bytes();
        let params: &[&[u8]] = &[&delta.target.0, &delta.id.writer, &sequence, &delta.payload];
        self.0.execute(INSERT, params)?;
        if self.0.changes() == 1 {
            return Ok(PutOutcome::Inserted);
        }
        // Records are immutable, so this comparison remains valid across
        // connections. A conflicting retry must never replace the original.
        let identical = self.0.integer(
            c"SELECT payload = ?4 FROM deltas
            WHERE target = ?1 AND writer = ?2 AND sequence = ?3",
            params,
        )?;
        Ok(if identical == 1 {
            PutOutcome::AlreadyPresent
        } else {
            PutOutcome::Conflict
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
            History::from([(a.id, a.payload), (b.id, b.payload)])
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
        assert_eq!(history, History::from([(original.id, original.payload)]));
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
        assert_eq!(history, History::from([(committed.id, committed.payload)]));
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
