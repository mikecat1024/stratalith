use crate::{Document, DocumentError, EditError, NodeId};
#[cfg(not(verus_keep_ghost))]
use crate::{
    document::{BindingError, ProjectionEdits, assigned_id, publish_bindings},
    transaction::{ChangeSet, Transaction},
};
#[cfg(verus_keep_ghost)]
use crate::{
    Edit,
    assigned_prefix::{bound, seeded},
    dispatch::{ChangeSet, Transaction}, handler::ProjectionEdits,
    project::{assigned_id, supported, written},
    reservations::{BindingError, mapping, plan, publish_bindings, stable},
    reserved_ids::{covers, valid},
    seed_ids::{bindings, distinct, rejected},
    trace::single_replace, wrap::sound,
};
#[cfg(verus_keep_ghost)]
use vstd::{
    laws_cmp::{obeys_cmp, obeys_cmp_concrete_eq}, prelude::*,
    std_specs::btree::btree_map_wf,
};
use std::collections::BTreeMap;
use std::ops::Deref;

/// A Document Tree and its permanent mapping from shared keys to local IDs.
///
/// A replica may hide a node and later restore it with the same shared key.
/// Only the projection owns the mutable tree. A cloned tree does not inherit
/// permission to restore previously deleted IDs.
///
/// ```
/// use stratalith_document::{builder, kind, Edit, ProjectedDocument, Transaction};
/// let doc = builder::document([builder::paragraph([])])?;
/// let id = doc.blocks()[0];
/// let mut view = ProjectedDocument::new(doc, |_| Some(7u64))?;
/// view.apply(Transaction::new([Edit::RemoveNode(id)]), |_| None)?;
/// assert!(view.node(id).is_none());
/// assert_eq!(view.assigned(&7), Some(id));
///
/// let restore = || Transaction::new([Edit::InsertNode {
///     id, parent: None, index: 0, kind: kind::Paragraph.into(),
/// }]);
/// assert!(view.apply(restore(), |_| Some(8)).is_err());
/// view.apply(restore(), |_| Some(7))?;
/// assert_eq!(view.blocks(), &[id]);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct ProjectedDocument<K> {
    pub(super) document: Document,
    pub(super) known: BTreeMap<K, NodeId>,
}

/// A private copy of a projection for a sequence of dependent transactions.
///
/// Dropping the stage discards all staged edits, including new key assignments.
/// Call [`Self::commit`] to publish the document and assignments together.
#[must_use = "dropping the stage discards its changes"]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct ProjectionStage<'a, K> {
    owner: &'a mut ProjectedDocument<K>,
    candidate: ProjectedDocument<K>,
}

#[cfg(verus_keep_ghost)]
verus! {
impl<K> ProjectedDocument<K> {
    pub open(crate) spec fn tree(&self) -> Document { self.document }
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl<K> Deref for ProjectedDocument<K> {
    type Target = Document;

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures *r == self.tree()))]
    fn deref(&self) -> &Document {
        &self.document
    }
}

#[cfg(verus_keep_ghost)]
verus! {
impl<K: Ord + Copy> ProjectedDocument<K> {
    #[verifier::prophetic]
    pub open(crate) spec fn can_seed<F: Fn(NodeId) -> Option<K>>(document: Document, key: F) -> bool {
        sound(document) && stable(key) && obeys_cmp::<K>() && obeys_cmp_concrete_eq::<K>()
    }

    #[verifier::prophetic]
    pub open(crate) spec fn seeded<F: Fn(NodeId) -> Option<K>>(
        document: Document, key: F, r: Result<Self, DocumentError>,
    ) -> bool {
        &&& r.is_ok() == distinct(document, mapping(key))
        &&& match r {
            Err(error) => rejected(document, mapping(key), error),
            Ok(view) => {
                &&& view.document == document && view.can_lookup()
                &&& valid(document.arena.next_id, view.known@) && bound(document, view.known@)
                &&& bindings(document, mapping(key), view.known@)
                &&& view.known@.len() == document.arena.nodes@.dom().len()
            },
        }
    }

    pub open(crate) spec fn can_lookup(&self) -> bool {
        obeys_cmp::<K>() && obeys_cmp_concrete_eq::<K>() && btree_map_wf(&self.known)
    }

    pub open(crate) spec fn lookup(&self, key: K) -> Option<NodeId> {
        if self.known@.contains_key(key) { Some(self.known@[key]) } else { None }
    }

    pub open(crate) spec fn can_stage(&self) -> bool {
        self.can_lookup() && sound(self.document)
    }

    pub open(crate) spec fn copied(&self, other: Self) -> bool {
        let a = self.document;
        let b = other.document;
        &&& other.can_stage() && self.known@ == other.known@
        &&& crate::tree::same_nodes(a, b) && b.blocks@ == a.blocks@
        &&& a.arena.next_id == b.arena.next_id
        &&& bound(a, self.known@) ==> bound(b, other.known@)
        &&& forall|p: crate::TextBlockPosition| #[trigger] crate::wrapping::in_bounds(a, p)
            ==> crate::wrapping::in_bounds(b, p)
    }

    #[verifier::prophetic]
    pub open(crate) spec fn can_apply<F: Fn(NodeId) -> Option<K>>(&self, xs: Seq<Edit>, key: F) -> bool {
        stable(key) && self.allowed(xs, mapping(key))
    }

    pub open(crate) spec fn allowed(&self, xs: Seq<Edit>, keys: spec_fn(NodeId) -> Option<K>) -> bool {
        let next = self.document.arena.next_id;
        &&& self.can_lookup() && valid(next, self.known@)
        &&& plan(next, self.known@, keys, xs, xs.len() as int).is_ok()
            ==> supported(self.document, xs)
    }

    #[verifier::prophetic]
    pub open(crate) spec fn applied<F: Fn(NodeId) -> Option<K>>(
        &self, after: Self, xs: Seq<Edit>, key: F, r: Result<ChangeSet, EditError>,
    ) -> bool {
        self.transition(after, xs, mapping(key), r)
    }

    pub open(crate) spec fn transition(
        &self, after: Self, xs: Seq<Edit>, keys: spec_fn(NodeId) -> Option<K>, r: Result<ChangeSet, EditError>,
    ) -> bool {
        let a = self.document;
        let b = after.document;
        let known = self.known@;
        let n = xs.len() as int;
        &&& after.can_lookup() && known.submap_of(after.known@)
        &&& r.is_err() ==> after.known == self.known
        &&& single_replace(xs) ==> after.known@ == known
        &&& valid(b.arena.next_id, after.known@)
        &&& bound(a, known) ==> bound(b, after.known@)
        &&& match plan(a.arena.next_id, known, keys, xs, n) {
            Err(e) => after == *self && r == Err(binding_error(e)),
            Ok(fresh) => {
                &&& written(a, b, xs, match r { Ok(cs) => Ok(cs.0), Err(e) => Err(e) })
                &&& r.is_ok() ==> {
                    &&& after.known@ == known.union_prefer_right(fresh)
                    &&& b.arena.next_id == a.arena.next_id + fresh.len()
                    &&& covers(known, fresh, keys, xs, n)
                }
            },
        }
    }
}

impl<'a, K> ProjectionStage<'a, K> {
    pub closed spec fn pending(&self) -> ProjectedDocument<K> { self.candidate }

    pub closed spec fn initial(&self) -> ProjectedDocument<K> { *self.owner }

    #[verifier::prophetic]
    pub closed spec fn published(&self) -> ProjectedDocument<K> { *final(self.owner) }
}

pub(crate) open spec fn binding_error(e: BindingError) -> EditError {
    match e {
        BindingError::Unavailable(error) => EditError::Document(error),
        BindingError::Unsupported => EditError::IncompatibleBlockContents,
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == binding_error(e)))]
fn reject(e: BindingError) -> EditError {
    match e {
        BindingError::Unavailable(error) => EditError::Document(error),
        BindingError::Unsupported => EditError::IncompatibleBlockContents,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<K: Ord + Copy> ProjectedDocument<K> {
    /// Assigns a distinct shared key to each live node of the initial document.
    /// Missing or repeated keys return [`DocumentError::NodeUnavailable`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires Self::can_seed(document, key),
        ensures Self::seeded(document, key, r),
    ))]
    pub fn new(
        document: Document,
        key: impl Fn(NodeId) -> Option<K>,
    ) -> Result<Self, DocumentError> {
        let known = document.seed_ids(key)?;
        #[cfg(verus_keep_ghost)]
        proof! { seeded(document, mapping(key), known@); }
        Ok(Self { document, known })
    }

    /// Returns the original ID even while its node is hidden.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.can_lookup(),
        ensures r == self.lookup(*key),
    ))]
    pub fn assigned(&self, key: &K) -> Option<NodeId> {
        assigned_id(&self.known, key)
    }

    /// Copies the tree and all assignments, including those of hidden nodes.
    /// Use this when subsequent transactions depend on earlier results and
    /// the whole sequence must succeed before publication. For a single
    /// transaction, [`Self::apply`] avoids copying the assignment table.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).can_stage(),
        ensures r.initial() == *old(self), r.published() == *final(self),
            old(self).copied(r.pending()),
    ))]
    pub fn stage(&mut self) -> ProjectionStage<'_, K> {
        let document = self.document.staged_copy();
        let mut known = BTreeMap::new();
        publish_bindings(&mut known, &self.known);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(known@ =~= self.known@);
            if bound(self.document, self.known@) {
                assert forall|id: NodeId| #[trigger] document.arena.nodes@.contains_key(id.0)
                    implies exists|k: K| #[trigger] known@.contains_key(k) && known@[k] == id by {
                    assert(self.document.arena.nodes@.contains_key(id.0));
                }
            }
        }
        ProjectionStage { owner: self, candidate: Self { document, known } }
    }

    /// Applies a projection made up of node insertions, removals and text replacements.
    ///
    /// Each insertion must provide the original key for an issued ID or a new key
    /// for the next fresh ID. Reinsertions within the transaction keep that key.
    /// The callback must return a stable answer per ID for the entire batch.
    /// Keys and IDs are reserved only on success.
    /// Returns an error for other edits, unavailable IDs or invalid tree changes.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).can_apply(tx.input(), key),
        ensures old(self).applied(*final(self), tx.input(), key, r),
    ))]
    pub fn apply(
        &mut self,
        tx: Transaction,
        key: impl Fn(NodeId) -> Option<K>,
    ) -> Result<ChangeSet, EditError> {
        let changes = self.document.project_edits::<ProjectionEdits, K>(
            &mut self.known,
            tx.edits,
            key,
            reject,
        )?;
        Ok(ChangeSet(changes))
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a, K: Ord + Copy> ProjectionStage<'a, K> {
    /// Inspects the staged tree and assignments, including all successful edits.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures *r == self.pending()))]
    pub fn view(&self) -> &ProjectedDocument<K> {
        &self.candidate
    }

    /// Applies one transaction privately using [`ProjectedDocument::apply`].
    /// On error the previous staged edits remain available. Propagate the
    /// error before calling [`Self::commit`] to discard the entire sequence.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).pending().can_apply(tx.input(), key),
        ensures
            final(self).initial() == old(self).initial(),
            final(self).published() == old(self).published(),
            old(self).pending().applied(final(self).pending(), tx.input(), key, r),
    ))]
    pub fn apply(
        &mut self,
        tx: Transaction,
        key: impl Fn(NodeId) -> Option<K>,
    ) -> Result<ChangeSet, EditError> {
        self.candidate.apply(tx, key)
    }

    /// Publishes the staged document and assignments together.
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures self.published() == self.pending()))]
    pub fn commit(self) {
        *self.owner = self.candidate;
    }

    /// Discards every staged change and releases the original projection.
    /// Dropping the stage has the same effect.
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures self.published() == self.initial()))]
    pub fn discard(self) {}
}
