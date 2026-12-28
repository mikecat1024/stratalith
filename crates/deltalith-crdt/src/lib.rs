//! General-purpose CRDT primitives and logical time.
//!
//! [`LwwRegister`] merges writes by their totally ordered timestamps.
//! [`LamportClock`] supplies logical timestamps for ordering writes.

mod lamport_clock;
mod lww_register;

pub use lamport_clock::LamportClock;
pub use lww_register::{ConflictingTimestamp, LwwRegister};
