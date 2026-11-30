//! Local editing and draft snapshots. Enable `markdown` for Markdown I/O and
//! `sync` for document sessions that exchange operations over a host transport.

pub use stratalith_core::*;

#[cfg(feature = "markdown")]
pub use stratalith_markdown as markdown;

#[cfg(feature = "sync")]
pub mod sync;
