use super::{LamportClock, OperationId};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_none() == (clock.time() == u64::MAX),
        r.is_some() ==> r.unwrap().writer == writer && r.unwrap().operation == 0
            && r.unwrap().sequence == clock.time() + 1,
))]
pub(super) fn next(writer: [u8; 16], clock: &LamportClock) -> Option<OperationId> {
    Some(OperationId { writer, sequence: clock.next_timestamp()?, operation: 0 })
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) proof fn fresh(ids: Seq<OperationId>, time: u64)
    requires forall|i: int| 0 <= i < ids.len() ==> (#[trigger] ids[i]).sequence == time + 1 + i,
    ensures ids.no_duplicates(),
        forall|id: OperationId| #[trigger] ids.contains(id) ==> id.sequence > time,
{
    assert forall|i: int, j: int| 0 <= i < j < ids.len() implies
        #[trigger] ids[i] != #[trigger] ids[j] by {
        assert(ids[i].sequence < ids[j].sequence);
    }
    assert forall|id: OperationId| #[trigger] ids.contains(id) implies id.sequence > time by {
        let i = ids.index_of(id);
        assert(ids[i] == id);
    }
}
}

// Check the entire sequence before allocating. The caller advances the
// clock only when the operations are committed.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_none() == (count > u64::MAX - clock.time()),
        r.is_some() ==> r.unwrap()@.len() == count && r.unwrap()@.no_duplicates(),
        r.is_some() ==> forall|id: OperationId| #[trigger] r.unwrap()@.contains(id)
            ==> id.sequence > clock.time(),
        r.is_some() ==> forall|i: int| 0 <= i < count ==> {
            let id = #[trigger] r.unwrap()@[i];
            &&& id.writer == writer && id.operation == 0
            &&& clock.time() < id.sequence == clock.time() + 1 + i
        },
))]
pub(super) fn reserve(
    writer: [u8; 16],
    clock: &LamportClock,
    count: usize,
) -> Option<Vec<OperationId>> {
    if count == 0 {
        return Some(Vec::new());
    }
    let first = clock.next_timestamp()?;
    if (count - 1) as u64 > u64::MAX - first {
        return None;
    }
    let mut ids = Vec::<OperationId>::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            first == clock.time() + 1, count <= u64::MAX - clock.time(), ids.len() <= count,
            forall|i: int| 0 <= i < ids.len() ==> {
                let id = #[trigger] ids@[i];
                &&& id.writer == writer && id.operation == 0
                &&& id.sequence == clock.time() + 1 + i
            },
        decreases count - ids.len(),
    ))]
    while ids.len() < count {
        let sequence = first + ids.len() as u64;
        ids.push(OperationId { writer, sequence, operation: 0 });
    }
    #[cfg(verus_keep_ghost)]
    proof! { fresh(ids@, clock.time()); }
    Some(ids)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_none() == (steps.len() > u64::MAX - clock.time()),
        steps.len() == 0 ==> r.is_some() && r.unwrap()@ == seq![],
        r.is_some() ==> r.unwrap()@.len() == steps.len() && r.unwrap()@.no_duplicates(),
        r.is_some() ==> forall|id: OperationId| #[trigger] r.unwrap()@.contains(id)
            ==> id.sequence > clock.time(),
        r.is_some() ==> forall|i: int| 0 <= i < steps.len() ==>
            #[trigger] r.unwrap()@[i] == crate::replay::issued(writer, clock.time() + 1 + i),
))]
pub(super) fn for_steps<T>(
    writer: [u8; 16],
    clock: &LamportClock,
    steps: &[T],
) -> Option<Vec<OperationId>> {
    let reserved = reserve(writer, clock, steps.len());
    #[cfg(verus_keep_ghost)]
    proof! {
        if reserved.is_some() {
            let ids = reserved.unwrap()@;
            if steps.len() == 0 {
                assert(ids =~= seq![]);
            }
            assert forall|i: int| 0 <= i < steps.len() implies
                #[trigger] ids[i] == crate::replay::issued(writer, clock.time() + 1 + i) by {
                assert(ids[i].sequence == clock.time() + 1 + i);
            }
        }
    }
    reserved
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reserving_the_last_two_ids_leaves_the_clock_unchanged() {
        let writer = [37; 16];
        let mut clock = LamportClock::default();
        clock.observe(u64::MAX - 2);
        let first = OperationId { writer, sequence: u64::MAX - 1, operation: 0 };
        let last = OperationId { writer, sequence: u64::MAX, operation: 0 };

        assert_eq!(reserve(writer, &clock, usize::MAX), None);
        assert_eq!(reserve(writer, &clock, 3), None);
        assert_eq!(reserve(writer, &clock, 2), Some(vec![first, last]));
        assert_eq!(next(writer, &clock), Some(first));
        assert_eq!(clock.tick(), Some(first.sequence));
        assert_eq!(reserve(writer, &clock, 1), Some(vec![last]));
        assert_eq!(clock.tick(), Some(last.sequence));
        assert_eq!(next(writer, &clock), None);
        assert_eq!(reserve(writer, &clock, 1), None);
        assert_eq!(reserve(writer, &clock, 0), Some(Vec::new()));
    }

    #[test]
    fn a_compound_command_reserves_all_its_steps_or_none() {
        let writer = [37; 16];
        let mut clock = LamportClock::default();
        clock.observe(u64::MAX - 1);
        let last = OperationId { writer, sequence: u64::MAX, operation: 0 };

        assert_eq!(for_steps(writer, &clock, &[(), ()]), None);
        assert_eq!(for_steps(writer, &clock, &[()]), Some(vec![last]));
        assert_eq!(clock.tick(), Some(u64::MAX));
        assert_eq!(for_steps(writer, &clock, &[()]), None);
        assert_eq!(for_steps::<()>(writer, &clock, &[]), Some(Vec::new()));
    }
}
