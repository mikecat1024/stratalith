#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Only the inactive document is stored. The caller prepares its allocation
// generation before swapping it with the live document.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) struct Entry<D, S> {
    pub(crate) document: D,
    pub(crate) before: S,
    pub(crate) after: S,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() == (old(from)@.len() > 0),
        r.is_none() ==> (final(from)@ == old(from)@ && final(to)@ == old(to)@ && *final(live) == *old(live)),
        r.is_some() ==> {
            let entry = old(from)@.last();
            &&& *final(live) == entry.document
            &&& r.unwrap() == (if undo { entry.before } else { entry.after })
            &&& final(from)@ == old(from)@.drop_last()
            &&& final(to)@ == old(to)@.push(Entry { document: *old(live), ..entry })
        },
))]
pub(crate) fn transfer<D, S: Copy>(
    from: &mut Vec<Entry<D, S>>,
    to: &mut Vec<Entry<D, S>>,
    live: &mut D,
    undo: bool,
) -> Option<S> {
    let mut entry = from.pop()?;
    std::mem::swap(live, &mut entry.document);
    let selection = if undo { entry.before } else { entry.after };
    to.push(entry);
    Some(selection)
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(redo)@.len() == 0,
        final(undo)@ == if merge && old(undo)@.len() > 0 {
            old(undo)@.drop_last().push(Entry { after: entry.after, ..old(undo)@.last() })
        } else { old(undo)@.push(entry) },
))]
pub(crate) fn record<D, S>(
    undo: &mut Vec<Entry<D, S>>,
    redo: &mut Vec<Entry<D, S>>,
    entry: Entry<D, S>,
    merge: bool,
) {
    if merge && !undo.is_empty() {
        undo.last_mut().unwrap().after = entry.after;
    } else {
        undo.push(entry);
    }
    redo.clear();
}

#[cfg(verus_keep_ghost)]
verus! {
fn undo_redo<D, S: Copy>(
    undo: &mut Vec<Entry<D, S>>,
    redo: &mut Vec<Entry<D, S>>,
    live: &mut D,
)
    requires old(undo)@.len() > 0,
    ensures
        final(undo)@ == old(undo)@,
        final(redo)@ == old(redo)@,
        *final(live) == *old(live),
{
    let before = transfer(undo, redo, live, true);
    let after = transfer(redo, undo, live, false);
    assert(before == Some(undo@.last().before));
    assert(after == Some(undo@.last().after));
}
}
