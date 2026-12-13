//! General-purpose CRDT primitives and logical time.
//!
//! [`LwwRegister`] merges writes by their totally ordered timestamps.
//! [`lamport_clock::LamportClock`] supplies logical timestamps for ordering writes.

pub mod lamport_clock;
mod lww_register;

pub use lww_register::{ConflictingTimestamp, LwwRegister};
