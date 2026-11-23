//! Conflict-free replicated data types. [`LwwRegister`] merges values by a totally ordered
//! timestamp. A replica can use a [`LamportClock`] to timestamp its local edits.

mod lamport_clock;
mod lww_register;
mod undo_groups;

pub use lamport_clock::LamportClock;
pub use lww_register::{ConflictingTimestamp, LwwRegister};
pub use undo_groups::UndoneGroups;
