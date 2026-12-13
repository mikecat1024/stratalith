#[cfg(not(verus_keep_ghost))]
use super::{Document, EditStep, OperationId, Selection, publication::Record};
#[cfg(verus_keep_ghost)]
use crate::{Document, OperationId, Selection, publication::Record, text_step::EditStep};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) type Frame<'a, S, K> = (S, Option<(&'a Document, K)>);

#[verifier::prophetic]
pub(crate) open spec fn wrote<S, K, E, F>(
    write: F, a: Frame<'_, S, K>, id: OperationId, step: EditStep, b: S, r: Result<(Selection, K), E>,
) -> bool
    where F: Fn(&mut S, Option<(&Document, K)>, OperationId, &EditStep) -> Result<(Selection, K), E>,
{
    exists|s: &mut S| *s == a.0 && *final(s) == b
        && #[trigger] write.ensures((s, a.1, id, &step), r)
}

#[verifier::prophetic]
pub(crate) open spec fn edge<S, K, E, F>(
    write: F, a: Frame<'_, S, K>, b: Frame<'_, S, K>, id: OperationId, step: EditStep, x: Record,
) -> bool
    where F: Fn(&mut S, Option<(&Document, K)>, OperationId, &EditStep) -> Result<(Selection, K), E>,
{
    &&& x.0 == id && x.2 == step.typing_at
    &&& b.1.is_some() && *b.1.unwrap().0 == step.document
    &&& wrote(write, a, id, step, b.0, Ok((x.1, b.1.unwrap().1)))
}

#[verifier::prophetic]
pub(crate) open spec fn prefix<S, K, E, F>(
    write: F, initial: S, steps: Seq<EditStep>, ids: Seq<OperationId>,
    xs: Seq<Record>, path: Seq<Frame<'_, S, K>>,
) -> bool
    where F: Fn(&mut S, Option<(&Document, K)>, OperationId, &EditStep) -> Result<(Selection, K), E>,
{
    &&& xs.len() <= steps.len() == ids.len()
    &&& path.len() == xs.len() + 1 && path[0] == (initial, None)
    &&& forall|i: int| 0 <= i < xs.len() ==>
        #[trigger] edge(write, path[i], path[i+1], ids[i], steps[i], xs[i])
}

#[verifier::prophetic]
pub(crate) open spec fn ready<S, K, E, F>(
    write: F, initial: S, steps: Seq<EditStep>, ids: Seq<OperationId>,
) -> bool
    where F: Fn(&mut S, Option<(&Document, K)>, OperationId, &EditStep) -> Result<(Selection, K), E>,
{
    forall|xs: Seq<Record>, path: Seq<Frame<'_, S, K>>|
        #[trigger] prefix(write, initial, steps, ids, xs, path) && xs.len() < steps.len() ==> {
            let i = xs.len() as int;
            forall|s: &mut S| *s == path.last().0 ==>
                #[trigger] write.requires((s, path.last().1, ids[i], &steps[i]))
        }
}

#[verifier::prophetic]
pub(crate) open spec fn trace<S, K, E, F>(
    write: F, initial: S, current: S, steps: Seq<EditStep>, ids: Seq<OperationId>,
    xs: Seq<Record>, path: Seq<Frame<'_, S, K>>, r: Result<(), E>,
) -> bool
    where F: Fn(&mut S, Option<(&Document, K)>, OperationId, &EditStep) -> Result<(Selection, K), E>,
{
    let i = xs.len() as int;
    &&& prefix(write, initial, steps, ids, xs, path)
    &&& match r {
        Ok(()) => i == steps.len() && path.last().0 == current,
        Err(e) => i < steps.len() && wrote(write, path.last(), ids[i], steps[i], current, Err(e)),
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        steps.len() == ids.len(), old(records)@.len() == 0,
        ready(write, *old(state), steps@, ids@),
    ensures
        exists|path: Seq<Frame<'_, S, K>>| #[trigger] trace(write, *old(state), *final(state),
            steps@, ids@, final(records)@, path, r),
        r.is_ok() == (final(records)@.len() == steps.len()),
        r.is_err() ==> final(records)@.len() < steps.len(),
        r.is_ok() ==> crate::submission::matched(steps@, ids@, final(records)@),
        forall|i: int| 0 <= i < final(records)@.len() ==>
            (#[trigger] final(records)@[i]).0 == ids@[i]
            && final(records)@[i].2 == steps@[i].typing_at,
))]
pub(super) fn apply<S, K, E, F>(
    state: &mut S,
    steps: &[EditStep],
    ids: &[OperationId],
    records: &mut Vec<Record>,
    write: F,
) -> Result<(), E>
where
    F: Fn(&mut S, Option<(&Document, K)>, OperationId, &EditStep) -> Result<(Selection, K), E>,
{
    let mut previous: Option<(&Document, K)> = None;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost initial = *state;
        let ghost mut path: Seq<Frame<'_, S, K>> = seq![(initial, None)];
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            initial == *old(state),
            i == records@.len(), i <= steps.len(), steps.len() == ids.len(),
            ready(write, initial, steps@, ids@),
            prefix(write, initial, steps@, ids@, records@, path),
            path.last().0 == *state,
            previous == path.last().1,
            forall|j: int| 0 <= j < i ==> (#[trigger] records@[j]).0 == ids@[j]
                && records@[j].2 == steps@[j].typing_at,
        decreases steps.len() - i,
    ))]
    while i < steps.len() {
        let step = &steps[i];
        let id = ids[i];
        let (after, keys) = match write(state, previous, id, step) {
            Ok(result) => result,
            Err(error) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(wrote(write, path.last(), id, *step, *state, Err(error)));
                    assert(trace(write, initial, *state, steps@, ids@, records@, path, Err(error)));
                }
                return Err(error);
            }
        };
        records.push((id, after, step.typing_at));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(wrote(write, path.last(), id, *step, *state, Ok((after, keys))));
            let next = path.push((*state, Some((&step.document, keys))));
            assert forall|j: int| 0 <= j <= i implies
                #[trigger] edge(write, next[j], next[j+1], ids@[j], steps@[j], records@[j]) by {
                if j < i {
                    assert(edge(write, path[j], path[j+1], ids@[j], steps@[j], records@[j]));
                } else {
                    assert(next[j] == path.last());
                }
            }
            path = next;
        }
        previous = Some((&step.document, keys));
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(trace(write, initial, *state, steps@, ids@, records@, path, Ok(()))); }
    Ok(())
}
