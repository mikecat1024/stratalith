use crate::{BlockSpan, Edit, TextBlockPosition};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r@.len() == (if start == end { 0int } else { 1int })
            + (if text@.len() == 0 { 0int } else { 1int }),
        start != end ==> r@[0] == Edit::Delete(BlockSpan { anchor: start, focus: end }),
        text@.len() > 0 ==> r@.last() == (Edit::InsertText { at: start, text }),
))]
pub(super) fn edits(start: TextBlockPosition, end: TextBlockPosition, text: String) -> Vec<Edit> {
    let mut edits = Vec::new();
    if start != end {
        let span = BlockSpan::new(start, end);
        #[cfg(verus_keep_ghost)]
        proof! { crate::commit::unpack(span, start, end); }
        edits.push(Edit::Delete(span));
    }
    if !text.is_empty() {
        edits.push(Edit::InsertText { at: start, text });
    }
    edits
}
