#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// An operation within one writer's numbered update. The writer UUID is
/// unique to a tab or process that issues updates.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Clone, Copy, Debug, Hash, Eq, Ord, PartialEq, PartialOrd)]
pub struct OperationId {
    pub writer: [u8; 16],
    pub sequence: u64,
    pub operation: u32,
}

/// Identifies a Unicode scalar, ordered by insertion ID and then zero-based scalar index.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ElementId {
    pub insertion: OperationId,
    pub character: u32,
}

// The last zero-based index must fit, even if the length itself exceeds u32.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (len as int <= u32::MAX as int + 1),
))]
pub(super) fn fits(len: usize) -> bool {
    len.saturating_sub(1) <= u32::MAX as usize
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires first.character + offset <= u32::MAX,
    ensures r.insertion == first.insertion, r.character == first.character + offset,
))]
pub(super) fn at(first: ElementId, offset: usize) -> ElementId {
    ElementId {
        character: first.character + offset as u32,
        ..first
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn last_scalar_index_can_reach_the_limit() {
        assert!(fits(0));
        assert!(fits(u32::MAX as usize));
        if let Some(len) = (u32::MAX as usize).checked_add(1) {
            assert!(fits(len));
            assert!(!fits(len + 1));
        }
        let first = ElementId {
            insertion: OperationId { writer: [1; 16], sequence: 2, operation: 3 },
            character: u32::MAX - 1023,
        };
        assert_eq!(at(first, 1023), ElementId { character: u32::MAX, ..first });
        assert_eq!(at(at(first, 512), 511), at(first, 1023));
    }
}
