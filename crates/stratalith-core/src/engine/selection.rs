use super::UndoHistory;
use crate::collaboration::tree::{Anchor, Endpoint, SessionId};
use crate::{BlockSpan, Document, NodeId, PositionError, TextBlockPosition};
#[cfg(verus_keep_ghost)]
use crate::{commit, local_history, validation};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Directional endpoints retained across edits in one editor session.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Selection {
    pub(super) anchor: Endpoint,
    pub(super) focus: Endpoint,
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn owned(s: Selection, session: SessionId) -> bool {
    s.anchor.session == session && s.focus.session == session
}

#[verifier::prophetic]
pub(super) open spec fn captured<F: Fn(TextBlockPosition) -> Anchor>(
    session: SessionId, span: BlockSpan, make: F, s: Selection,
) -> bool {
    &&& owned(s, session)
    &&& s.anchor.affinity == span.anchor.affinity && s.focus.affinity == span.focus.affinity
    &&& make.ensures((span.anchor,), s.anchor.anchor)
    &&& make.ensures((span.focus,), s.focus.anchor)
    &&& span.anchor == span.focus ==> s.anchor == s.focus
}

#[verifier::prophetic]
pub(super) open spec fn resolved<F: Fn(Endpoint) -> (NodeId, usize)>(
    s: Selection, read: F, span: BlockSpan,
) -> bool {
    &&& read.ensures((s.anchor,), (span.anchor.block, span.anchor.offset))
    &&& read.ensures((s.focus,), (span.focus.block, span.focus.offset))
    &&& s.anchor.affinity == span.anchor.affinity && s.focus.affinity == span.focus.affinity
    &&& s.anchor == s.focus ==> span.anchor == span.focus
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl Selection {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == owned(*self, session),
    ))]
    fn belongs_to(&self, session: SessionId) -> bool {
        self.anchor.session == session && self.focus.session == session
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires make.requires((positions.anchor,)), make.requires((positions.focus,)),
        ensures captured(session, positions, make, r),
    ))]
    pub(super) fn capture<F: Fn(TextBlockPosition) -> Anchor>(
        session: SessionId,
        positions: BlockSpan,
        make: F,
    ) -> Self {
        #[cfg(verus_keep_ghost)]
        proof! { crate::selection::positions(positions); }
        let a = positions.anchor();
        let f = positions.focus();
        let anchor = Endpoint {
            session,
            anchor: make(a),
            affinity: a.affinity,
        };
        let focus = if a == f {
            anchor
        } else {
            Endpoint {
                session,
                anchor: make(f),
                affinity: f.affinity,
            }
        };
        Self { anchor, focus }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires owned(*self, session) ==> read.requires((self.anchor,)) && read.requires((self.focus,)),
        ensures
            r.is_ok() == owned(*self, session),
            r.is_err() ==> r == Err(PositionError::ForeignEndpoint),
            r.is_ok() ==> resolved(*self, read, r.unwrap()),
    ))]
    pub(super) fn resolve<F: Fn(Endpoint) -> (NodeId, usize)>(
        &self,
        session: SessionId,
        read: F,
    ) -> Result<BlockSpan, PositionError> {
        if !self.belongs_to(session) {
            return Err(PositionError::ForeignEndpoint);
        }
        let anchor = self.anchor.at(read(self.anchor));
        let focus = if self.anchor == self.focus {
            anchor
        } else {
            self.focus.at(read(self.focus))
        };
        let span = BlockSpan::new(anchor, focus);
        #[cfg(verus_keep_ghost)]
        proof! { commit::unpack(span, anchor, focus); }
        Ok(span)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            owned(*self, session), validation::valid_span(*doc, current),
            validation::checkable(*doc, positions),
            validation::valid_span(*doc, positions) && current != positions ==>
                make.requires((positions.anchor,)) && make.requires((positions.focus,)),
        ensures
            r.is_ok() == validation::valid_span(*doc, positions),
            r matches Err(e) ==> validation::validation_result(*doc, positions) == Err(e),
            r.is_ok() ==> owned(r.unwrap(), session),
            current == positions ==> r == Ok(*self),
            current != positions && r.is_ok() ==> captured(session, positions, make, r.unwrap()),
    ))]
    pub(super) fn track<F: Fn(TextBlockPosition) -> Anchor>(
        &self,
        session: SessionId,
        doc: &Document,
        current: BlockSpan,
        positions: BlockSpan,
        make: F,
    ) -> Result<Self, PositionError> {
        if positions == current {
            return Ok(*self);
        }
        positions.validate(doc)?;
        Ok(Self::capture(session, positions, make))
    }

    // A retained endpoint can move or lose its original target. Only its
    // session determines whether this editor may accept it.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r.is_ok() == owned(next, session),
            r.is_err() ==> r == Err(PositionError::ForeignEndpoint) && *final(self) == *old(self),
            r.is_ok() ==> *final(self) == next,
            *old(self) == *final(self) ==> *final(history) == *old(history),
            *old(self) != *final(self) ==> local_history::closed(*old(history), *final(history)),
            final(history).entries() == old(history).entries(),
            final(history).boundary() == old(history).boundary(),
            final(history).is_open() == (old(history).is_open() && *old(self) == *final(self)),
            old(history).valid() ==> final(history).valid(),
    ))]
    pub(super) fn install<G>(
        &mut self,
        session: SessionId,
        next: Self,
        history: &mut UndoHistory<G>,
    ) -> Result<(), PositionError> {
        if !next.belongs_to(session) {
            return Err(PositionError::ForeignEndpoint);
        }
        if next != *self {
            *self = next;
            history.close_group();
            #[cfg(verus_keep_ghost)]
            proof! { local_history::closed_properties(*old(history), *history); }
        }
        Ok(())
    }
}
