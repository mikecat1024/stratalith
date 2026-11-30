//! Live and reconnect delta exchange for replicas sharing a starting state.
//! Assign a distinct [`TargetId`] to each object and baseline. Both the
//! replica's [`Session`] and the default [`Relay`] keep payloads in memory
//! across connections. A subscription exchanges receipt ranges for each writer.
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
//! `cargo run -p stratalith-sync --example sync_relay`, then run
//! `cargo run -p stratalith-sync --example sync_editors` in another terminal.

#![forbid(unsafe_code)]

mod history;
mod message;
mod relay;
mod session;

pub use history::{DeltaRequest, SyncState};
pub use message::Message;
pub use relay::{Delivery, Relay, RelayError};
pub use session::{Apply, LocalChanges, ReceiveReport, RelayReply, Session, SyncError};
pub use stratalith_store::{Delta, DeltaId, TargetId};
