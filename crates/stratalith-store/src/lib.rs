//! Immutable, per-target delta storage. Payloads are opaque to every adapter.

#![deny(unsafe_code)]

use std::collections::{BTreeMap, HashMap, btree_map::Entry};
use std::convert::Infallible;

#[cfg(feature = "sqlite")]
mod sqlite;
#[cfg(feature = "sqlite")]
pub use sqlite::SqliteStore;

/// Identifies a synchronized object with a shared starting state.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct TargetId(pub [u8; 16]);

/// Stable across deliveries, including forwarding by another replica.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct DeltaId {
    pub writer: [u8; 16],
    pub sequence: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Delta {
    pub target: TargetId,
    pub id: DeltaId,
    pub payload: Vec<u8>,
}

pub type History = BTreeMap<DeltaId, Vec<u8>>;

/// A subsumed ID is still bound to its original bytes for persistence retries.
/// Replaying the remaining deltas supplies its effect to any replica.
#[derive(Debug, PartialEq, Eq)]
pub enum StoredDelta {
    Replay(Vec<u8>),
    Subsumed,
}

pub type StoredHistory = BTreeMap<DeltaId, StoredDelta>;

#[derive(Debug, PartialEq, Eq)]
pub enum PutOutcome {
    Inserted,
    AlreadyPresent,
    /// The ID is already bound to different bytes. The original is preserved.
    Conflict,
}

/// A key is scoped to one target. Inserts must be atomic across all writers.
/// An identical retry succeeds even after a previous response was lost.
/// Futures may use a host's local event loop (for instance in a Worker).
#[allow(async_fn_in_trait)]
pub trait DeltaStore {
    type Error: std::error::Error;
    /// Successful writes survive a process restart if this is true.
    const DURABLE: bool;

    /// Return every known ID for this target. Include the payload for each
    /// delta needed for replay and a receipt marker for each subsumed delta.
    /// Fetch all backend pages or return an error before exposing partial history.
    ///
    /// ```
    /// use stratalith_store::{DeltaStore, MemoryStore, TargetId};
    /// # async fn example() -> Result<(), std::convert::Infallible> {
    /// let mut store = MemoryStore::default();
    ///
    /// let history = store.load(TargetId([0; 16])).await?;
    ///
    /// assert!(history.is_empty());
    /// # Ok(()) }
    /// # let ready = std::pin::pin!(example()).as_mut().poll(&mut std::task::Context::from_waker(std::task::Waker::noop()));
    /// # assert!(matches!(ready, std::task::Poll::Ready(Ok(()))));
    /// ```
    async fn load(&mut self, target: TargetId) -> Result<StoredHistory, Self::Error>;

    /// An error leaves the caller without confirmation. Retry with the same bytes.
    ///
    /// ```
    /// use stratalith_store::{Delta, DeltaId, DeltaStore, MemoryStore, PutOutcome, TargetId};
    /// # async fn example() -> Result<(), std::convert::Infallible> {
    /// let mut store = MemoryStore::default();
    /// let id = DeltaId { writer: [1; 16], sequence: 0 };
    /// let delta = Delta { target: TargetId([0; 16]), id, payload: vec![42] };
    /// store.put(&delta).await?;
    ///
    /// let retry = store.put(&delta).await?;
    ///
    /// assert_eq!(retry, PutOutcome::AlreadyPresent);
    /// # Ok(()) }
    /// # let ready = std::pin::pin!(example()).as_mut().poll(&mut std::task::Context::from_waker(std::task::Waker::noop()));
    /// # assert!(matches!(ready, std::task::Poll::Ready(Ok(()))));
    /// ```
    async fn put(&mut self, delta: &Delta) -> Result<PutOutcome, Self::Error>;
}

#[derive(Default)]
pub struct MemoryStore(HashMap<TargetId, History>);

impl DeltaStore for MemoryStore {
    type Error = Infallible;
    const DURABLE: bool = false;

    async fn load(&mut self, target: TargetId) -> Result<StoredHistory, Infallible> {
        Ok(self
            .0
            .get(&target)
            .into_iter()
            .flatten()
            .map(|(&id, bytes)| (id, StoredDelta::Replay(bytes.clone())))
            .collect())
    }

    async fn put(&mut self, delta: &Delta) -> Result<PutOutcome, Infallible> {
        let history = self.0.entry(delta.target).or_default();
        Ok(match history.entry(delta.id) {
            Entry::Vacant(entry) => {
                entry.insert(delta.payload.clone());
                PutOutcome::Inserted
            }
            Entry::Occupied(entry) if entry.get() == &delta.payload => PutOutcome::AlreadyPresent,
            Entry::Occupied(_) => PutOutcome::Conflict,
        })
    }
}
