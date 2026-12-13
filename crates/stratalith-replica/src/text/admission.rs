use super::element::{self, ElementId, ElementSpan, OperationId};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, Eq, PartialEq)]
pub enum ApplyError {
    /// Retry after the referenced operation has arrived.
    MissingDependency(OperationId),
    /// The referenced operation cannot supply this element.
    InvalidElement(ElementId),
    ConflictingOperation(OperationId),
    TooManyCharacters,
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) type Present = spec_fn(ElementId) -> bool;
pub(super) type Known = spec_fn(OperationId) -> bool;

#[verifier::prophetic]
pub(super) open spec fn reads<T, F: Fn(T) -> bool>(f: F) -> spec_fn(T) -> bool {
    |id: T| choose|v: bool| f.ensures((id,), v)
}

#[verifier::prophetic]
pub(super) open spec fn stable<T, F: Fn(T) -> bool>(f: F) -> bool {
    forall|id: T| #![trigger f.requires((id,))] #![trigger reads(f)(id)] {
        &&& f.requires((id,))
        &&& forall|v: bool| f.ensures((id,), v) ==> reads(f)(id) == v
    }
}

pub(super) open spec fn reference(
    op: OperationId, id: ElementId, has: Present, known: Known,
) -> Result<(), ApplyError> {
    if has(id) { Ok(()) }
    else if id.insertion == op || known(id.insertion) { Err(ApplyError::InvalidElement(id)) }
    else { Err(ApplyError::MissingDependency(id.insertion)) }
}

pub(super) open spec fn span_check(
    op: OperationId, span: ElementSpan, has: Present, known: Known,
) -> Result<(), ApplyError> {
    let last = ElementId { insertion: span.first.insertion, character: span.last };
    if span.last < span.first.character { Err(ApplyError::InvalidElement(span.first)) }
    else if reference(op, span.first, has, known).is_err() { reference(op, span.first, has, known) }
    else { reference(op, last, has, known) }
}

// The first failing span determines the error even if later dependencies are missing.
pub(super) open spec fn remaining(
    op: OperationId, spans: Seq<ElementSpan>, i: int, has: Present, known: Known,
) -> Result<(), ApplyError>
    decreases spans.len() - i,
{
    if i >= spans.len() { Ok(()) }
    else if span_check(op, spans[i], has, known).is_err() { span_check(op, spans[i], has, known) }
    else { remaining(op, spans, i + 1, has, known) }
}

pub(super) open spec fn decision(
    op: OperationId, after: Option<ElementId>, spans: Seq<ElementSpan>, n: nat, has: Present, known: Known,
) -> Result<Option<ElementId>, ApplyError> {
    let anchor = if n == 0 { None } else { after };
    if n > u32::MAX as int + 1 { Err(ApplyError::TooManyCharacters) }
    else if anchor.is_some() && reference(op, anchor.unwrap(), has, known).is_err() {
        Err(reference(op, anchor.unwrap(), has, known).unwrap_err())
    } else {
        match remaining(op, spans, 0, has, known) {
            Ok(()) => Ok(anchor),
            Err(e) => Err(e),
        }
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires stable(has), stable(known),
    ensures r == reference(op, id, reads(has), reads(known)),
))]
fn check<C: Fn(ElementId) -> bool, K: Fn(OperationId) -> bool>(
    op: OperationId, id: ElementId, has: C, known: K,
) -> Result<(), ApplyError> {
    if has(id) {
        return Ok(());
    }
    if id.insertion == op || known(id.insertion) {
        return Err(ApplyError::InvalidElement(id));
    }
    Err(ApplyError::MissingDependency(id.insertion))
}

// A deletion has no insertion anchor. Return the effective anchor to the
// caller so validation and application always address the same element.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires stable(has), stable(known),
    ensures r == decision(op, after, deletes@, text@.len(), reads(has), reads(known)),
        text@.len() <= usize::MAX,
))]
pub(super) fn replace<C: Fn(ElementId) -> bool + Copy, K: Fn(OperationId) -> bool + Copy>(
    op: OperationId, after: Option<ElementId>, deletes: &[ElementSpan], text: &str, has: C, known: K,
) -> Result<Option<ElementId>, ApplyError> {
    if !element::fits(text.chars().count()) {
        return Err(ApplyError::TooManyCharacters);
    }
    let anchor = if text.is_empty() { None } else { after };
    if let Some(id) = anchor {
        check(op, id, has, known)?;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= deletes.len(), stable(has), stable(known),
            text@.len() <= u32::MAX as int + 1, text@.len() <= usize::MAX,
            anchor == (if text@.len() == 0 { None } else { after }),
            anchor.is_some() ==> reference(op, anchor.unwrap(), reads(has), reads(known)).is_ok(),
            remaining(op, deletes@, 0, reads(has), reads(known)) ==
                remaining(op, deletes@, i as int, reads(has), reads(known)),
        decreases deletes.len() - i,
    ))]
    while i < deletes.len() {
        let span = &deletes[i];
        if span.last < span.first.character {
            return Err(ApplyError::InvalidElement(span.first));
        }
        check(op, span.first, has, known)?;
        check(op, span.last_id(), has, known)?;
        i += 1;
    }
    Ok(anchor)
}

// An empty replica has no elements or prior operations. Use the same
// validation order and ignore the anchor when no text is inserted.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r == match decision(op, after, deletes@, text@.len(), |_| false, |_| false) {
            Ok(_) => Ok(()),
            Err(e) => Err(e),
        },
        text@.len() <= usize::MAX,
        if text@.len() > u32::MAX as int + 1 {
            r == Err(ApplyError::TooManyCharacters)
        } else {
            r.is_ok() == (deletes@.len() == 0 && (text@.len() == 0 || after.is_none()))
        },
))]
pub(super) fn initial(
    op: OperationId, after: Option<ElementId>, deletes: &[ElementSpan], text: &str,
) -> Result<(), ApplyError> {
    let has = {
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures !r))]
        |_: ElementId| -> bool { false }
    };
    let known = {
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures !r))]
        |_: OperationId| -> bool { false }
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|id: ElementId| !#[trigger] reads(has)(id) by {
            assert(has.ensures((id,), false));
        }
        assert forall|id: OperationId| !#[trigger] reads(known)(id) by {
            assert(known.ensures((id,), false));
        }
        assert(reads(has) =~= (|_: ElementId| false));
        assert(reads(known) =~= (|_: OperationId| false));
    }
    replace(op, after, deletes, text, has, known)?;
    Ok(())
}
