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
