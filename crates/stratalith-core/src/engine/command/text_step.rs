use crate::{Affinity, BlockSpan, Document, Edit, EditError, NodeId, TextBlockPosition};
#[cfg(not(verus_keep_ghost))]
use super::super::caret;
#[cfg(not(verus_keep_ghost))]
use super::{empty_text, input::{StagedInput, timing}, replacement};
#[cfg(not(verus_keep_ghost))]
use stratalith_document::{ChangeSet, Transaction};
#[cfg(not(verus_keep_ghost))]
use stratalith_replica::text::TextSplice;
#[cfg(verus_keep_ghost)]
use crate::{
    TextSplice, caret, command_input::{StagedInput, timing}, command_replacement as replacement,
    dispatch::{ChangeSet, Transaction}, empty_text, leaf_effect, leaf_preview,
    structural_width::fits, wrap::sound,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) struct EditStep {
    pub(crate) document: Document,
    pub(crate) splice: Option<(NodeId, TextSplice)>,
    // Start of the preserved suffix before and after the edit.
    pub(crate) suffix: Option<(TextBlockPosition, TextBlockPosition)>,
    pub(crate) after: BlockSpan,
    pub(crate) typing_at: Option<u128>,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) enum Prepared {
    Leaf(Vec<EditStep>, ChangeSet),
    Inline {
        edits: Vec<Edit>,
        cursor: TextBlockPosition,
        affinity: Affinity,
        typing_at: Option<u128>,
    },
}

// A fresh leaf has no previous text to splice. Keep the preview's changes
// until the caret and both coordinates of the preserved suffix are known.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        sound(*doc), leaf_preview::fresh(*doc, input) ==> fits(*doc, input.text@.len()),
    ensures leaf_preview::result(*doc, input, now, r),
))]
pub(super) fn prepare(
    doc: &Document,
    input: StagedInput,
    now: Option<u128>,
) -> Result<Prepared, EditError> {
    let StagedInput { start, end, text, typing, .. } = input;
    let (cursor, affinity) = replacement::cursor(start, !text.is_empty());
    let typing_at = timing(typing, now);
    let edits = empty_text::edits(doc, start, end, text);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost xs = edits@; }
    let splice = empty_text::splice_text(&edits);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(splice.is_none() == leaf_preview::fresh(*doc, input));
    }
    if splice.is_some() {
        return Ok(Prepared::Inline { edits, cursor, affinity, typing_at });
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(xs == seq![leaf_effect::edit(*doc, start.block, text)]);
        leaf_preview::ready(*doc, input, xs);
    }
    let request = Transaction::new(edits);
    #[cfg(verus_keep_ghost)]
    proof! { assert(request.input() == xs); }
    let result = request.stage_nodes(doc);
    #[cfg(verus_keep_ghost)]
    proof! {
        let out = if result.is_ok() { Some((result.unwrap().0, result.unwrap().1.records())) }
            else { None };
        leaf_effect::populated(*doc, start.block, xs, text, out);
        assert(result.is_ok());
    }
    let (document, changes) = result?;
    #[cfg(verus_keep_ghost)]
    proof! { leaf_preview::follow(&changes, cursor, text@); }
    let after = match caret::from_changes(&changes, cursor, affinity) {
        Ok(after) => after,
        Err(error) => return Err(EditError::Position(error)),
    };
    #[cfg(verus_keep_ghost)]
    proof! { crate::selection::positions(after); }
    let suffix = Some(replacement::suffix(&document, cursor, end, after.focus()));
    let step = EditStep { document, splice: None, suffix, after, typing_at };
    Ok(Prepared::Leaf(vec![step], changes))
}
