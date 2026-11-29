//! Live delta exchange between replicas that share a starting state.
//! Assign a distinct [`TargetId`] to each synchronized object. A relay forwards
//! opaque deltas to current subscribers. Each receiver handles its own causal backlog.
//!
//! Use [`Relay::route`] on the server and [`Session::publish`] and [`Session::receive`]
//! on each replica. The transport carries one encoded [`Message`] per delivery.
//! For a native WebSocket demonstration, start
//! `cargo run -p stratalith-sync --example sync_relay`, then run
//! `cargo run -p stratalith-sync --example sync_editors` in another terminal.

#![forbid(unsafe_code)]

mod message;
mod relay;
mod session;

pub use message::{Delta, Message, TargetId};
pub use relay::{Delivery, Relay};
pub use session::{Apply, LocalChanges, ReceiveReport, Session, WrongTarget};
