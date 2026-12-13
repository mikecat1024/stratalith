use crate::{BlockSpan, Document, Edit, remap::Change};
#[cfg(not(verus_keep_ghost))]
use crate::document::EditHandler;
#[cfg(verus_keep_ghost)]
use crate::{
    identity::{permitted, retired}, plain,
    mixed::{batch_targets, code_batch, code_fits, code_result, exact_result},
    structural_batch as structural, structural_positions as positions,
    trace::single_replace,
    validation::{checkable, valid_span},
    wrap::{EditHandler, sound},
    wrapping::budget,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Apply a group of document changes atomically.
///
/// For example, a Markdown shortcut can delete a leading `# ` and turn the
/// paragraph into a heading in the same transaction (see [`Edit`]).
///
/// The selection is expressed in the original document and mapped on success.
///
/// ```
/// use stratalith_document::kind;
/// use stratalith_document::builder::{document, paragraph};
/// use stratalith_document::{
///     Affinity, BeforeEditPosition, TextBlockPosition, Edit, NodeKind, BlockSpan, Transaction,
/// };
///
/// let mut doc = document([paragraph([])])?;
/// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
/// let before = BeforeEditPosition::from(at);
/// let tx = Transaction::new([Edit::InsertText { at, text: "c😀".into() }]);
/// let mut selection = BlockSpan::caret(at);
///
/// let changes = tx.apply(&mut doc, Some(&mut selection))?;
/// let mapped: TextBlockPosition = changes.get_position_after_edits(before)?.into();
///
/// let children = doc.node(at.block).unwrap().children();
/// assert_eq!(children.len(), 1);
/// assert_eq!(
///     doc.node(children[0]).unwrap().kind(),
///     &NodeKind::Text(kind::Text("c😀".into())),
/// );
/// assert_eq!(selection.focus().offset, 2);
/// assert_eq!(mapped.offset, 2);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct Transaction {
    pub(super) edits: Vec<Edit>,
}

/// Carry selections or saved caret positions forward after a transaction.
/// Use [`Self::map_selection`] for another selection in the original document,
/// or [`Self::get_position_after_edits`] for a single saved position.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct ChangeSet(pub(super) Vec<Change>);

impl ChangeSet {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == self.records()))]
    pub fn changes(&self) -> &[Change] {
        self.0.as_slice()
    }
}

#[cfg(verus_keep_ghost)]
verus! {
proof fn no_supplied_ids(doc: Document, es: Seq<Edit>)
    requires code_batch(doc, es) || plain::batch(doc, es),
    ensures permitted(doc, es),
{
    assert forall|i: int| 0 <= i < es.len() implies retired(doc, #[trigger] es[i]).is_none() by {
        assert(!(es[i] is InsertNode));
    }
}
}

impl Transaction {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires sound(*old(document)),
            permitted(*old(document), self.edits@) ==>
                structural::batch(*old(document), self.edits@) || {
                &&& code_batch(*old(document), self.edits@) || plain::batch(*old(document), self.edits@)
                &&& old(document).arena.next_id + budget(self.edits@, self.edits.len() as int) <= u64::MAX
                &&& match selection {
                    Some(span) => checkable(*old(document), *span),
                    None => true,
                }
            },
        ensures
            !permitted(*old(document), self.edits@) ==> r.is_err(),
            code_batch(*old(document), self.edits@) ==> r.is_ok() == (code_fits(*old(document), self.edits@)
                && batch_targets(*old(document), self.edits@)
                && match selection {
                    Some(span) => valid_span(*old(document), *span),
                    None => true,
                }),
            r.is_err() ==> {
                &&& final(document).arena.nodes@ == old(document).arena.nodes@
                &&& final(document).blocks@ == old(document).blocks@
                &&& final(document).arena.next_id == old(document).arena.next_id
                &&& (selection.is_some() || !single_replace(self.edits@) || code_batch(*old(document), self.edits@))
                    ==> *final(document) == *old(document)
            },
            selection.is_none() && single_replace(self.edits@) ==>
                crate::trace::write_result(*old(document), *final(document), self.edits@[0],
                    match r { Ok(cs) => Some(cs.records()), Err(_) => None }),
            plain::batch(*old(document), self.edits@) ==> r.is_ok() == (plain::valid(*old(document), self.edits@)
                && match selection {
                    Some(span) => valid_span(*old(document), *span),
                    None => true,
                }),
            r.is_ok() && plain::batch(*old(document), self.edits@) ==>
                plain::result(*old(document), *final(document), self.edits@)
                && r.unwrap().records() == plain::log(self.edits@, self.edits.len() as int),
            r.is_ok() && crate::mixed::wraps(self.edits@) ==> r.unwrap().records().len() == 0,
            r.is_ok() ==> sound(*final(document)),
            selection.is_none() && !single_replace(self.edits@) && permitted(*old(document), self.edits@)
                && structural::batch(*old(document), self.edits@) ==>
                structural::outcome(*old(document), self.edits@, match r {
                    Ok(changes) => Some((*final(document), changes.records())),
                    Err(_) => None,
                }),
            r.is_ok() && (single_replace(self.edits@) || code_batch(*old(document), self.edits@)
                || plain::batch(*old(document), self.edits@)) ==>
                final(document).arena.next_id == old(document).arena.next_id
                    + budget(self.edits@, self.edits.len() as int)
                && crate::mixed::maps(*old(document), *final(document), r.unwrap().records()),
            r.is_ok() && code_batch(*old(document), self.edits@) ==>
                code_result(*old(document), *final(document), self.edits@)
                && exact_result(*old(document), *final(document), self.edits@, r.unwrap().records()),
            match selection {
                Some(span) => {
                    &&& (r.is_err() || crate::mixed::wraps(self.edits@)) ==> *final(span) == *span
                    &&& single_replace(self.edits@) && valid_span(*old(document), *span) ==>
                        structural::lone(*old(document), *final(document), self.edits@[0],
                            match r { Ok(changes) => Some(changes.records()), Err(_) => None })
                    &&& permitted(*old(document), self.edits@) && !single_replace(self.edits@)
                        && structural::batch(*old(document), self.edits@) ==> positions::selected(
                            *old(document), *final(document), self.edits@, *span, *final(span),
                            match r { Ok(changes) => Some(changes.records()), Err(_) => None },
                        )
                    &&& r.is_ok() ==> valid_span(*old(document), *span)
                        && valid_span(*final(document), *final(span))
                        && crate::commit::mapped(r.unwrap().records(), *span, Ok(*final(span)))
                },
                None => true,
            },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn apply_with<H: EditHandler>(
        self,
        document: &mut Document,
        selection: Option<&mut BlockSpan>,
    ) -> Result<ChangeSet, H::Error> {
        if let Err(error) = document.check_insertion_ids(&self.edits) {
            #[cfg(verus_keep_ghost)]
            proof! {
                if code_batch(*document, self.edits@) || plain::batch(*document, self.edits@) {
                    no_supplied_ids(*document, self.edits@);
                }
                if single_replace(self.edits@) {
                    assert(retired(*document, self.edits@[0]).is_none());
                    assert(permitted(*document, self.edits@));
                }
            }
            return Err(H::document_error(error));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if structural::batch(*document, self.edits@) {
                if let Some(span) = &selection { positions::check(*document, self.edits@, **span); }
                structural::no_wrap(self.edits@, self.edits.len() as int);
                if self.edits@.len() > 0 {
                    assert(crate::mutation::member(self.edits@[0]));
                    assert(!crate::mixed::wraps(self.edits@));
                    assert(!plain::batch(*document, self.edits@));
                }
                if single_replace(self.edits@) {
                    let xs = self.edits@;
                    assert(crate::structural_width::budget(xs, 1) == 0);
                    crate::structural_width::usable(*document, xs[0], crate::structural_width::budget(xs, 0));
                }
            }
            if plain::batch(*document, self.edits@) {
                crate::transactions::plain_conditions(*document, self.edits@, self.edits.len() as int);
            }
            if single_replace(self.edits@) && code_batch(*document, self.edits@) {
                assert(!crate::mixed::wraps(self.edits@));
                crate::mixed::single_target(*document, self.edits@);
                let target = choose|id: crate::NodeId|
                    #[trigger] crate::trace::replacement_block(*document, self.edits@[0], id);
                crate::trace::block_fits(*document, self.edits@[0], target);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost untracked = selection.is_none(); }
        let result = document.apply_edits::<H>(self.edits, selection);
        #[cfg(verus_keep_ghost)]
        proof! {
            if untracked && single_replace(self.edits@) && code_batch(*old(document), self.edits@) {
                crate::mixed::direct_write::<H::Error>(*old(document), *document, self.edits@, result);
            }
        }
        let changes = result?;
        #[cfg(verus_keep_ghost)]
        proof! {
            if single_replace(self.edits@) {
                if code_batch(*old(document), self.edits@) {
                    crate::mixed::single_widths::<H::Error>(*old(document), *document, self.edits@, Ok(changes));
                } else {
                    assert(crate::mutation::permitted(*old(document), self.edits@[0]));
                    structural::target(*old(document), self.edits@);
                }
                assert forall|p: crate::TextBlockPosition| #[trigger] crate::wrapping::in_bounds(*old(document), p)
                    implies crate::trace::mapped_replacement(*old(document), *document, self.edits@[0], changes@, p)
                    by {}
            }
        }
        Ok(ChangeSet(changes))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires sound(*document),
            permitted(*document, self.edits@) ==> structural::batch(*document, self.edits@) || {
                &&& code_batch(*document, self.edits@) || plain::batch(*document, self.edits@)
                &&& document.arena.next_id + budget(self.edits@, self.edits.len() as int) <= u64::MAX
            },
        ensures
            !permitted(*document, self.edits@) ==> r.is_err(),
            code_batch(*document, self.edits@) ==> r.is_ok() == (code_fits(*document, self.edits@) && batch_targets(*document, self.edits@)),
            plain::batch(*document, self.edits@) ==> r.is_ok() == (plain::valid(*document, self.edits@)),
            r.is_ok() && plain::batch(*document, self.edits@) ==>
                plain::result(*document, r.unwrap().0, self.edits@)
                && r.unwrap().1.records() == plain::log(self.edits@, self.edits.len() as int),
            r.is_ok() && crate::mixed::wraps(self.edits@) ==> r.unwrap().1.records().len() == 0,
            r.is_ok() ==> sound(r.unwrap().0),
            permitted(*document, self.edits@) && structural::batch(*document, self.edits@) ==>
                structural::outcome(*document, self.edits@, match r {
                    Ok((staged, changes)) => Some((staged, changes.records())),
                    Err(_) => None,
                }),
            r.is_ok() && (code_batch(*document, self.edits@) || plain::batch(*document, self.edits@)) ==>
                r.unwrap().0.arena.next_id == document.arena.next_id
                    + budget(self.edits@, self.edits.len() as int)
                && crate::mixed::maps(*document, r.unwrap().0, r.unwrap().1.records()),
            r.is_ok() && code_batch(*document, self.edits@) ==>
                code_result(*document, r.unwrap().0, self.edits@)
                && exact_result(*document, r.unwrap().0, self.edits@, r.unwrap().1.records()),
    ))]
    pub(super) fn stage_with<H: EditHandler>(
        self,
        document: &Document,
    ) -> Result<(Document, ChangeSet), H::Error> {
        if let Err(error) = document.check_insertion_ids(&self.edits) {
            #[cfg(verus_keep_ghost)]
            proof! {
                if code_batch(*document, self.edits@) || plain::batch(*document, self.edits@) {
                    no_supplied_ids(*document, self.edits@);
                }
            }
            return Err(H::document_error(error));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            if structural::batch(*document, self.edits@) {
                structural::no_wrap(self.edits@, self.edits.len() as int);
                if self.edits@.len() > 0 {
                    assert(crate::mutation::member(self.edits@[0]));
                    assert(!crate::mixed::wraps(self.edits@));
                    assert(!plain::batch(*document, self.edits@));
                }
            }
            if plain::batch(*document, self.edits@) {
                crate::transactions::plain_conditions(*document, self.edits@, self.edits.len() as int);
            }
        }
        let (staged, changes) = document.stage_edits::<H>(self.edits)?;
        Ok((staged, ChangeSet(changes)))
    }
}

#[cfg(verus_keep_ghost)]
verus! {
impl ChangeSet {
    pub closed spec fn records(&self) -> Seq<Change> {
        self.0@
    }
}
}
