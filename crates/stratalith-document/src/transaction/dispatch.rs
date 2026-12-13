use crate::{BlockSpan, Document, Edit, remap::Change};
#[cfg(not(verus_keep_ghost))]
use crate::document::{DocumentEdits, EditHandler, ProjectionEdits};
use std::marker::PhantomData;
#[cfg(verus_keep_ghost)]
use crate::{
    handler::{DocumentEdits, ProjectionEdits}, identity::{permitted, retired}, plain,
    mixed::{batch_targets, code_batch, code_fits, code_result, exact_result},
    structural_batch as structural, structural_positions as positions,
    trace::single_replace,
    validation::{checkable, valid_span},
    wrap::{EditHandler, sound},
    wrapping::budget,
};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

/// Apply a group of document changes atomically.
///
/// For example, a Markdown shortcut can delete a leading `# ` and turn the
/// paragraph into a heading in the same transaction (see [`Edit`]).
///
/// The selection is expressed in the original document and mapped on success.
/// [`Transaction::new`] selects the document command handler. Its [`Self::apply`]
/// and [`Self::stage`] methods return [`crate::EditError`] on failure.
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
pub struct Transaction<H = DocumentEdits> {
    pub(super) edits: Vec<Edit>,
    pub(super) handler: PhantomData<H>,
}

#[cfg(verus_keep_ghost)]
verus! {
impl<H> Transaction<H> {
    pub open(crate) spec fn input(&self) -> Seq<Edit> { self.edits@ }

    #[verifier::prophetic]
    pub open(crate) spec fn supported<I: IntoIterator<Item = Edit>>(edits: I) -> bool {
        forall|it: I::IntoIter| #[trigger] I::into_iter.ensures((edits,), it)
            ==> it.obeys_prophetic_iter_laws()
    }

    #[verifier::prophetic]
    pub open(crate) spec fn collected<I: IntoIterator<Item = Edit>>(&self, edits: I) -> bool {
        exists|it: I::IntoIter| #[trigger] I::into_iter.ensures((edits,), it)
            && it.obeys_prophetic_iter_laws() && self.edits@ == it.remaining()
    }
}

impl Transaction {
    pub open(crate) spec fn can_stage_nodes(&self, before: Document) -> bool {
        &&& sound(before)
        &&& structural::shape(self.input()) && permitted(before, self.input())
            ==> structural::batch(before, self.input())
    }

    pub open(crate) spec fn staged_nodes(
        &self, before: Document, r: Result<(Document, ChangeSet), crate::EditError>,
    ) -> bool {
        &&& !structural::shape(self.input()) ==> r == Err(crate::EditError::IncompatibleBlockContents)
        &&& !permitted(before, self.input()) ==> r.is_err()
        &&& r.is_ok() ==> sound(r.unwrap().0)
        &&& structural::shape(self.input()) && permitted(before, self.input()) ==>
            structural::outcome(before, self.input(), match r {
                Ok((staged, changes)) => Some((staged, changes.records())),
                Err(_) => None,
            })
    }
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl<H> Transaction<H> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires Self::supported(edits),
        ensures r.collected(edits),
    ))]
    pub(super) fn collect(edits: impl IntoIterator<Item = Edit>) -> Self {
        Self { edits: edits.into_iter().collect(), handler: PhantomData }
    }
}

// The public constructor fixes the command handler. The proofs for stage
// and apply are independent of the handler on their supported input domains.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl Transaction {
    /// Collects the edits in iteration order without applying them.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires Self::supported(edits),
        ensures r.collected(edits),
    ))]
    pub fn new(edits: impl IntoIterator<Item = Edit>) -> Self {
        Self::collect(edits)
    }

    /// Preview a batch of [`Edit::InsertNode`], [`Edit::RemoveNode`] and
    /// [`Edit::ReplaceNodeText`] operations on an independent tree.
    ///
    /// Any other edit returns [`crate::EditError::IncompatibleBlockContents`]
    /// before staging begins. Accepted batches use the same insertion ID
    /// checks as [`Self::stage`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.can_stage_nodes(*document),
        ensures self.staged_nodes(*document, r),
    ))]
    pub fn stage_nodes(
        self,
        document: &Document,
    ) -> Result<(Document, ChangeSet), crate::EditError> {
        if !only_nodes(&self.edits) {
            return Err(crate::EditError::IncompatibleBlockContents);
        }
        let nodes = Transaction::<ProjectionEdits> { edits: self.edits, handler: PhantomData };
        nodes.stage(document)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == structural::shape(edits@)))]
fn only_nodes(edits: &[Edit]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= edits.len(),
            forall|j: int| 0 <= j < i ==> crate::mutation::member(#[trigger] edits@[j]),
        decreases edits.len() - i,
    ))]
    while i < edits.len() {
        match &edits[i] {
            Edit::InsertNode { .. } | Edit::RemoveNode(_) | Edit::ReplaceNodeText { .. } => {}
            _ => return false,
        }
        i += 1;
    }
    true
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

#[cfg(verus_keep_ghost)]
verus! {
impl<H: EditHandler> Transaction<H> {
    pub open(crate) spec fn can_apply(&self, before: Document, selection: Option<&mut BlockSpan>) -> bool {
        &&& sound(before)
        &&& permitted(before, self.edits@) ==>
            structural::batch(before, self.edits@) || {
            &&& code_batch(before, self.edits@) || plain::batch(before, self.edits@)
            &&& match selection {
                Some(span) => checkable(before, *span),
                None => true,
            }
        }
    }

    #[verifier::prophetic]
    pub open(crate) spec fn applied(
        &self, before: Document, after: Document, selection: Option<&mut BlockSpan>,
        r: Result<ChangeSet, H::Error>,
    ) -> bool {
        &&& !permitted(before, self.edits@) ==> r.is_err()
        &&& code_batch(before, self.edits@) ==> r.is_ok() == (code_fits(before, self.edits@)
            && before.arena.next_id + budget(self.edits@, self.edits.len() as int) <= u64::MAX
            && batch_targets(before, self.edits@)
            && match selection {
                Some(span) => valid_span(before, *span),
                None => true,
            })
        &&& r.is_err() ==> {
            &&& after.arena.nodes@ == before.arena.nodes@
            &&& after.blocks@ == before.blocks@
            &&& after.arena.next_id == before.arena.next_id
            &&& (selection.is_some() || !single_replace(self.edits@) || code_batch(before, self.edits@))
                ==> after == before
        }
        &&& selection.is_none() && single_replace(self.edits@) ==>
            crate::trace::write_result(before, after, self.edits@[0],
                match r { Ok(cs) => Some(cs.records()), Err(_) => None })
        &&& plain::batch(before, self.edits@) ==> r.is_ok() == (plain::valid(before, self.edits@)
            && match selection {
                Some(span) => valid_span(before, *span),
                None => true,
            })
        &&& r.is_ok() && plain::batch(before, self.edits@) ==>
            plain::result(before, after, self.edits@)
            && r.unwrap().records() == plain::log(self.edits@, self.edits.len() as int)
        &&& r.is_ok() && crate::mixed::wraps(self.edits@) ==> r.unwrap().records().len() == 0
        &&& r.is_ok() ==> sound(after)
        &&& selection.is_none() && !single_replace(self.edits@) && permitted(before, self.edits@)
            && structural::batch(before, self.edits@) ==>
            structural::outcome(before, self.edits@, match r {
                Ok(changes) => Some((after, changes.records())),
                Err(_) => None,
            })
        &&& r.is_ok() && (single_replace(self.edits@) || code_batch(before, self.edits@)
            || plain::batch(before, self.edits@)) ==>
            after.arena.next_id == before.arena.next_id
                + budget(self.edits@, self.edits.len() as int)
            && crate::mixed::maps(before, after, r.unwrap().records())
        &&& r.is_ok() && code_batch(before, self.edits@) ==>
            code_result(before, after, self.edits@)
            && exact_result(before, after, self.edits@, r.unwrap().records())
        &&& match selection {
            Some(span) => {
                &&& (r.is_err() || crate::mixed::wraps(self.edits@)) ==> *final(span) == *span
                &&& single_replace(self.edits@) && valid_span(before, *span) ==>
                    structural::lone(before, after, self.edits@[0],
                        match r { Ok(changes) => Some(changes.records()), Err(_) => None })
                &&& permitted(before, self.edits@) && !single_replace(self.edits@)
                    && structural::batch(before, self.edits@) ==> positions::selected(
                        before, after, self.edits@, *span, *final(span),
                        match r { Ok(changes) => Some(changes.records()), Err(_) => None },
                    )
                &&& r.is_ok() ==> valid_span(before, *span)
                    && valid_span(after, *final(span))
                    && crate::commit::mapped(r.unwrap().records(), *span, Ok(*final(span)))
            },
            None => true
        }
    }

    pub open(crate) spec fn can_stage(&self, before: Document) -> bool {
        &&& sound(before)
        &&& permitted(before, self.edits@) ==> structural::batch(before, self.edits@)
            || code_batch(before, self.edits@) || plain::batch(before, self.edits@)
    }

    pub open(crate) spec fn staged(
        &self, before: Document, r: Result<(Document, ChangeSet), H::Error>,
    ) -> bool {
        &&& !permitted(before, self.edits@) ==> r.is_err()
        &&& code_batch(before, self.edits@) ==> r.is_ok() == (code_fits(before, self.edits@)
            && before.arena.next_id + budget(self.edits@, self.edits.len() as int) <= u64::MAX
            && batch_targets(before, self.edits@))
        &&& plain::batch(before, self.edits@) ==> r.is_ok() == (plain::valid(before, self.edits@))
        &&& r.is_ok() && plain::batch(before, self.edits@) ==>
            plain::result(before, r.unwrap().0, self.edits@)
            && r.unwrap().1.records() == plain::log(self.edits@, self.edits.len() as int)
        &&& r.is_ok() && crate::mixed::wraps(self.edits@) ==> r.unwrap().1.records().len() == 0
        &&& r.is_ok() ==> sound(r.unwrap().0)
        &&& permitted(before, self.edits@) && structural::batch(before, self.edits@) ==>
            structural::outcome(before, self.edits@, match r {
                Ok((staged, changes)) => Some((staged, changes.records())),
                Err(_) => None,
            })
        &&& r.is_ok() && (code_batch(before, self.edits@) || plain::batch(before, self.edits@)) ==>
            r.unwrap().0.arena.next_id == before.arena.next_id
                + budget(self.edits@, self.edits.len() as int)
            && crate::mixed::maps(before, r.unwrap().0, r.unwrap().1.records())
        &&& r.is_ok() && code_batch(before, self.edits@) ==>
            code_result(before, r.unwrap().0, self.edits@)
            && exact_result(before, r.unwrap().0, self.edits@, r.unwrap().1.records())
    }
}
}

impl<H: EditHandler> Transaction<H> {
    /// Apply all edits atomically. A supplied selection is validated against the
    /// original document and updated only after all edits succeed.
    ///
    /// An insertion that reuses an ID missing from the starting document and
    /// below its allocation counter returns [`crate::DocumentError::NodeUnavailable`]
    /// before selection or placement checks. Removing and reinserting a node in
    /// this transaction is allowed. During a sequence of [`Edit::InsertNode`],
    /// [`Edit::RemoveNode`] and [`Edit::ReplaceNodeText`] edits, a moved text
    /// block keeps its selection. Positions follow the difference between its
    /// text at the first removal and its text at the end of the sequence.
    /// Replicas use [`crate::ProjectedDocument::apply`] to restore hidden nodes with
    /// their original shared keys.
    ///
    /// An edit that needs a fresh node when none remain returns
    /// [`crate::DocumentError::NodeIdExhausted`] through [`crate::EditError::Document`].
    /// The document and supplied selection keep their original values even
    /// if an earlier edit in this transaction allocated the last ID.
    ///
    /// ```
    /// use stratalith_document::builder::{document, paragraph};
    /// use stratalith_document::{Affinity, TextBlockPosition, BlockSpan, Edit, Transaction};
    /// let mut doc = document([paragraph([])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    /// let typing = Transaction::new([Edit::InsertText { at, text: "猫".into() }]);
    /// let mut selection = BlockSpan::caret(at);
    ///
    /// let result: Result<_, stratalith_document::EditError> = typing.apply(&mut doc, Some(&mut selection));
    /// result?;
    ///
    /// assert_eq!(selection.focus().offset, 1);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    ///
    /// Pass `None` to edit the document without tracking a selection.
    ///
    /// ```
    /// use stratalith_document::{builder, Edit, Transaction};
    /// let mut doc = builder::document([builder::paragraph([builder::text("old")])])?;
    /// let node = doc.node(doc.blocks()[0]).unwrap().children()[0];
    ///
    /// Transaction::new([Edit::ReplaceNodeText { node, text: "new".into() }]).apply(&mut doc, None)?;
    ///
    /// assert_eq!(doc.text_content(doc.blocks()[0]).as_deref(), Some("new"));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.can_apply(*old(document), selection),
        ensures self.applied(*old(document), *final(document), selection, r),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub fn apply(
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

    /// Preview a command on an independent tree. Inspect the proposed document
    /// and its position changes before deciding whether to adopt it.
    /// The same ID checks as [`Self::apply`] run before staging.
    ///
    /// ```
    /// use stratalith_document::{builder, Affinity, TextBlockPosition, Edit, Transaction};
    /// let doc = builder::document([builder::paragraph([builder::text("abc")])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 1, affinity: Affinity::Downstream };
    /// let insert = Edit::InsertText { at, text: "!".into() };
    ///
    /// let preview: Result<_, stratalith_document::EditError> = Transaction::new([insert]).stage(&doc);
    /// let (staged, _) = preview?;
    ///
    /// assert_eq!(staged.text_content(staged.blocks()[0]).as_deref(), Some("a!bc"));
    /// assert_eq!(doc.text_content(doc.blocks()[0]).as_deref(), Some("abc"));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.can_stage(*document),
        ensures self.staged(*document, r),
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(20))]
    pub fn stage(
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
        #[cfg(verus_keep_ghost)]
        proof! {
            let es = self.edits@;
            assert(sound(staged));
            if code_batch(*document, es) {
                assert(code_result(*document, staged, es));
                assert(batch_targets(*document, es));
                assert(staged.arena.next_id == document.arena.next_id + budget(es, es.len() as int));
            }
            if plain::batch(*document, es) {
                assert(plain::valid(*document, es));
            }
        }
        Ok((staged, ChangeSet(changes)))
    }
}

#[cfg(verus_keep_ghost)]
verus! {
impl ChangeSet {
    pub open(crate) spec fn records(&self) -> Seq<Change> {
        self.0@
    }
}
}
