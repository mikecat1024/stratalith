use crate::{Affinity, BlockSpan, PositionError, TextBlockPosition};
#[cfg(verus_keep_ghost)]
use crate::{dispatch::ChangeSet, remap};
#[cfg(not(verus_keep_ghost))]
use stratalith_document::ChangeSet;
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

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires remap::mappable(changes.records(), cursor),
    ensures r.is_ok() == remap::admissible(changes.records(), cursor),
        match r {
            Ok(span) => {
                let cs = changes.records();
                let p = remap::prefix(cs, cursor, cs.len() as int);
                &&& span.anchor == span.focus
                &&& span.focus == (TextBlockPosition { affinity, ..p })
            },
            Err(PositionError::NoCursorPosition(id)) => remap::outcome(changes.records(), cursor, Err(id)),
            _ => false,
        },
))]
pub(super) fn from_changes(
    changes: &ChangeSet,
    cursor: TextBlockPosition,
    affinity: Affinity,
) -> Result<BlockSpan, PositionError> {
    #[cfg(verus_keep_ghost)]
    proof! { changes.position_mapping(cursor); }
    let mapped: TextBlockPosition = changes.get_position_after_edits(cursor.into())?.into();
    Ok(after_mapping(mapped, affinity))
}
