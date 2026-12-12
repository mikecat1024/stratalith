use crate::{Affinity, BlockSpan, TextBlockPosition};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.anchor == r.focus, r.focus.block == mapped.block,
        r.focus.offset == mapped.offset, r.focus.affinity == affinity,
))]
pub(super) fn after_mapping(mapped: TextBlockPosition, affinity: Affinity) -> BlockSpan {
    let at = TextBlockPosition { affinity, ..mapped };
    let caret = BlockSpan::caret(at);
    #[cfg(verus_keep_ghost)]
    proof! { crate::commit::unpack(caret, at, at); }
    caret
}
