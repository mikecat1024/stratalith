use super::OperationId;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) const ROOT_PARAGRAPH: OperationId = OperationId {
    writer: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    sequence: 0,
    operation: 0,
};
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) const CARET_PARAGRAPH: OperationId = OperationId {
    operation: 2,
    ..ROOT_PARAGRAPH
};
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) const FIRST_TEXT: OperationId = OperationId {
    operation: 1,
    ..ROOT_PARAGRAPH
};

// Operation number zero belongs to the patch. Reject a node ordinal
// before narrowing or incrementing it, including on wasm32.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() == (index < u32::MAX),
        r.is_some() ==> r.unwrap().writer == patch.writer
            && r.unwrap().sequence == patch.sequence
            && r.unwrap().operation == index + 1
            && r.unwrap().operation > 0
            && (patch.operation == 0 ==> r.unwrap() != patch),
))]
pub(super) fn created_key(patch: OperationId, index: usize) -> Option<OperationId> {
    if index >= u32::MAX as usize {
        return None;
    }
    Some(OperationId { operation: index as u32 + 1, ..patch })
}
