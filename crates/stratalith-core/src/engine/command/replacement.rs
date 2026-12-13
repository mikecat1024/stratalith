#[cfg(verus_keep_ghost)]
use crate::splice::TextSplice;
#[cfg(not(verus_keep_ghost))]
use stratalith_replica::text::TextSplice;
use crate::{BlockSpan, Document, Edit, PositionError, TextBlockPosition};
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

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires anchor.block == focus.block,
        anchor.offset != focus.offset ==> crate::validation::checkable(*document, BlockSpan { anchor, focus }),
    ensures
        r.is_ok() == (anchor.offset == focus.offset
            || crate::validation::valid_span(*document, BlockSpan { anchor, focus })),
        r.is_ok() ==> r.unwrap()[0] == (if anchor.offset < focus.offset { anchor } else { focus }),
        r.is_ok() ==> r.unwrap()[1] == (if anchor.offset > focus.offset { anchor } else { focus }),
))]
pub(super) fn local_endpoints(
    document: &Document,
    anchor: TextBlockPosition,
    focus: TextBlockPosition,
) -> Result<[TextBlockPosition; 2], PositionError> {
    if anchor.offset == focus.offset {
        return Ok([focus, focus]);
    }
    let span = BlockSpan::new(anchor, focus);
    #[cfg(verus_keep_ghost)]
    proof! { crate::commit::unpack(span, anchor, focus); }
    span.validate(document)?;
    Ok(if anchor.offset < focus.offset {
        [anchor, focus]
    } else {
        [focus, anchor]
    })
}

// Map downstream to follow inserted text, then attach the caret to its end.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0.block == start.block, r.0.offset == start.offset,
        r.0.affinity == crate::Affinity::Downstream,
        r.1 == (if inserts_text { crate::Affinity::Upstream } else { start.affinity }),
))]
pub(super) fn cursor(
    start: TextBlockPosition,
    inserts_text: bool,
) -> (TextBlockPosition, crate::Affinity) {
    let cursor = TextBlockPosition { affinity: crate::Affinity::Downstream, ..start };
    let affinity = if inserts_text { crate::Affinity::Upstream } else { start.affinity };
    (cursor, affinity)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires start.offset + len <= usize::MAX,
    ensures r.block == start.block, r.offset == start.offset + len,
        r.affinity == (if len > 0 { crate::Affinity::Upstream } else { start.affinity }),
))]
pub(super) fn splice_cursor(start: TextBlockPosition, len: usize) -> TextBlockPosition {
    TextBlockPosition {
        offset: start.offset + len,
        affinity: if len > 0 { crate::Affinity::Upstream } else { start.affinity },
        ..start
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires start <= end <= body@.len(),
    ensures r == (end - start < body@.len()),
        r ==> (body@.take(start as int) + body@.skip(end as int)).len() > 0,
))]
pub(super) fn partial(body: &str, start: usize, end: usize) -> bool {
    !body.is_empty() && (start == end || start > 0 || end < body.chars().count())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_ok() == (start.offset + text@.len() <= usize::MAX),
        r.is_err() ==> r == Err(PositionError::UnrepresentableDocument),
        r matches Ok((splice, after)) ==> {
            &&& splice.range.start == start.offset && splice.range.end == end.offset
            &&& splice.insert == text
            &&& after.block == start.block && after.offset == start.offset + text@.len()
            &&& after.affinity == if text@.len() > 0 { crate::Affinity::Upstream } else { start.affinity }
        },
))]
pub(super) fn direct_splice(
    start: TextBlockPosition,
    end: TextBlockPosition,
    text: String,
) -> Result<(TextSplice, TextBlockPosition), PositionError> {
    let len = text.chars().count();
    if start.offset.checked_add(len).is_none() {
        return Err(PositionError::UnrepresentableDocument);
    }
    let after = splice_cursor(start, len);
    let splice = TextSplice { range: start.offset..end.offset, insert: text };
    Ok((splice, after))
}

// A surviving end block retains its suffix at the beginning of the block.
// Otherwise the remaining text follows the new caret.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires doc.can_lookup(),
    ensures
        r.0 == end,
        r.1 == if start.block != end.block && doc.arena.nodes@.contains_key(end.block.0) {
            TextBlockPosition { offset: 0, ..end }
        } else { focus },
))]
pub(super) fn suffix(
    doc: &Document,
    start: TextBlockPosition,
    end: TextBlockPosition,
    focus: TextBlockPosition,
) -> (TextBlockPosition, TextBlockPosition) {
    let after = if start.block != end.block && doc.node(end.block).is_some() {
        TextBlockPosition { offset: 0, ..end }
    } else {
        focus
    };
    (end, after)
}
