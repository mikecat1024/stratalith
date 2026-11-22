mod operation_state;
mod shared_text;

pub use operation_state::ConflictingOperationState;
pub use shared_text::{InsertError, ReplaceError, ResolvedTextRange, SharedText};

/// Identifies an operation within a writer's update.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct OperationId {
    pub writer: [u8; 16],
    pub sequence: u64,
    pub operation: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ElementId {
    pub insertion: OperationId,
    pub character: u32,
}
