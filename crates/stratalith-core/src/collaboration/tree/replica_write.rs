use super::{Edit, EditError, NodeMap, OperationId, ProjectedDocument};
#[cfg(not(verus_keep_ghost))]
use stratalith_document::{ChangeSet, ProjectionStage, Transaction};
#[cfg(verus_keep_ghost)]
use crate::{dispatch::{ChangeSet, Transaction}, projected::ProjectionStage};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) type Projection = ProjectedDocument<OperationId>;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) enum Destination<'a> {
    Single(&'a mut Projection),
    Compound(ProjectionStage<'a, OperationId>),
}

#[cfg(verus_keep_ghost)]
verus! {
impl<'a> Destination<'a> {
    pub(crate) open spec fn compound(&self) -> bool { self is Compound }

    pub(crate) open spec fn current(&self) -> Projection {
        match self {
            Self::Single(doc) => **doc,
            Self::Compound(stage) => stage.pending(),
        }
    }

    pub(crate) open spec fn owner(&self) -> Projection {
        match self {
            Self::Single(doc) => **doc,
            Self::Compound(stage) => stage.initial(),
        }
    }

    #[verifier::prophetic]
    pub(crate) open spec fn published(&self) -> Projection {
        match self {
            Self::Single(doc) => *final(*doc),
            Self::Compound(stage) => stage.published(),
        }
    }
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl<'a> Destination<'a> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires compound ==> old(doc).can_stage(),
        ensures
            r.compound() == compound, r.owner() == *old(doc), r.published() == *final(doc),
            compound ==> old(doc).copied(r.current()),
            !compound ==> r.current() == *old(doc),
    ))]
    pub(super) fn begin(doc: &'a mut Projection, compound: bool) -> Self {
        if compound {
            Self::Compound(doc.stage())
        } else {
            Self::Single(doc)
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures *r == self.current()))]
    pub(crate) fn view(&self) -> &Projection {
        match self {
            Self::Single(doc) => doc,
            Self::Compound(stage) => stage.view(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires ids.valid(), old(self).current().allowed(edits@, ids.keys()),
        ensures
            final(self).compound() == old(self).compound(),
            final(self).published() == old(self).published(),
            old(self).compound() ==> final(self).owner() == old(self).owner(),
            old(self).current().transition(final(self).current(), edits@, ids.keys(), r),
    ))]
    pub(super) fn write(
        &mut self,
        edits: Vec<Edit>,
        ids: &NodeMap,
    ) -> Result<ChangeSet, EditError> {
        let key = ids.mapper();
        let tx = Transaction::new(edits);
        #[cfg(verus_keep_ghost)]
        proof! { assert(tx.input() == edits@); }
        match self {
            Self::Single(doc) => doc.apply(tx, key),
            Self::Compound(stage) => stage.apply(tx, key),
        }
    }

    // A structural projection computes its visible map before writing.
    // Make it current only after the tree has accepted the same bindings.
    // An empty edit list can still supply a new map for a preview.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires ids.valid(), edits@.len() > 0 ==> old(self).current().allowed(edits@, ids.keys()),
        ensures
            final(self).compound() == old(self).compound(),
            final(self).published() == old(self).published(),
            old(self).compound() ==> final(self).owner() == old(self).owner(),
            *final(active) == if r.is_ok() { ids } else { *old(active) },
            if edits@.len() == 0 {
                r == Ok(None) && *final(self) == *old(self)
            } else {
                r != Ok(None) && old(self).current().transition(
                    final(self).current(), edits@, ids.keys(),
                    match r { Ok(cs) => Ok(cs.unwrap()), Err(e) => Err(e) },
                )
            },
    ))]
    pub(super) fn install(
        &mut self,
        active: &mut NodeMap,
        edits: Vec<Edit>,
        ids: NodeMap,
    ) -> Result<Option<ChangeSet>, EditError> {
        let changes = if edits.is_empty() {
            None
        } else {
            Some(self.write(edits, &ids)?)
        };
        *active = ids;
        Ok(changes)
    }

    // Single writes are already visible. Only a compound command can
    // discard earlier successful steps after a later step fails.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures self.published() == if self.compound() && !success {
            self.owner()
        } else {
            self.current()
        },
    ))]
    pub(super) fn finish(self, success: bool) {
        if let Self::Compound(stage) = self {
            if success {
                stage.commit();
            } else {
                stage.discard();
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn opened(before: Projection, compound: bool, target: Destination<'_>) -> bool {
    &&& target.owner() == before && target.compound() == compound
    &&& if compound { before.copied(target.current()) } else { target.current() == before }
}
}

// A single write is the last fallible step for a one-step command.
// A compound command can fail after a successful write, so its callback
// sees a private candidate until the whole command succeeds.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        compound ==> old(doc).can_stage(),
        forall|t: &mut Destination<'_>| opened(*old(doc), compound, *t)
            ==> #[trigger] write.requires((t,)),
        forall|t: &mut Destination<'_>, res: Result<T, E>|
            opened(*old(doc), compound, *t) && #[trigger] write.ensures((t,), res)
            ==> {
                &&& final(t).compound() == compound
                &&& final(t).published() == t.published()
                &&& compound ==> final(t).owner() == *old(doc)
            },
    ensures
        compound && r.is_err() ==> *final(doc) == *old(doc),
        exists|t: &mut Destination<'_>| {
            &&& opened(*old(doc), compound, *t)
            &&& t.published() == *final(doc)
            &&& #[trigger] write.ensures((t,), r)
            &&& *final(doc) == if final(t).compound() && r.is_err() {
                final(t).owner()
            } else {
                final(t).current()
            }
        },
))]
pub(super) fn publish<T, E>(
    doc: &mut Projection,
    compound: bool,
    write: impl FnOnce(&mut Destination<'_>) -> Result<T, E>,
) -> Result<T, E> {
    let mut target = Destination::begin(doc, compound);
    let result = write(&mut target);
    target.finish(result.is_ok());
    result
}
