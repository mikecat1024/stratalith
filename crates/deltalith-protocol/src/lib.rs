//! Live and reconnect delta exchange for replicas sharing a starting state.
//! Assign a distinct [`TargetId`] to each object and baseline. The default
//! [`Session`] and [`Relay`] keep payloads in memory across connections.
//! [`Session::with_archive`] can read payloads on demand from the replica.
//! Use [`batch`] to group consecutive missing deltas for transport. A subscription exchanges receipt ranges for each writer.
//! A receipt means the receiver retains the payload. Its CRDT may still be
//! waiting for a dependency.
//!
//! On each new connection send [`Session::subscribe`]. Apply replay and live
//! deliveries through [`Session::receive`]. On [`Message::Subscribed`], upload
//! the deltas returned by [`Session::backfill`]. Continue to [`Session::publish`]
//! edits while disconnected. An interrupted exchange can start again at any point.
//!
//! If application rejects a delta, or dependencies remain after every available
//! replica has exchanged its history, the application must recover a compatible
//! history from another source or initialize the replicas from a common snapshot
//! under a fresh target. Preserve outstanding local edits during recovery.
//! A relay with a durable store sends [`Message::Persisted`] to the publisher
//! after committing a delta. After a lost confirmation, retry the same delta.
//! A compacted store can keep an ID for retry verification while replaying
//! its effect through the surviving CRDT writes. Reconnect uses the same
//! subscription and backfill exchange.
//! Replica-side persistence and snapshot transfer are left to the host.
//!
//! For a native WebSocket demonstration, start
//! `cargo run -p deltalith-relay`, then run
//! `cargo run -p deltalith-relay --example sync_editors` in another terminal.

#![forbid(unsafe_code)]

pub mod batch;
mod history;
mod message;
mod relay;
mod session;

pub use deltalith_store::{Delta, DeltaId, TargetId};
pub use history::{DeltaRequest, SyncState, UploadQueue};
pub use message::Message;
pub use relay::{Delivery, Relay, RelayError, Route};
pub use session::{Apply, LocalChanges, LogEntry, ReceiveReport, RelayReply, Session, SyncError};
