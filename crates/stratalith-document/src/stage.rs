#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

#[cfg(verus_keep_ghost)]
verus! {
#[verifier::prophetic]
pub(crate) open spec fn prefix<S, E, X, F: Fn(S, E) -> Result<S, X>>(
    initial: S, edits: Seq<E>, apply: F, states: Seq<S>,
) -> bool {
    &&& 1 <= states.len() <= edits.len() + 1
    &&& states[0] == initial
    &&& forall|i: int| 0 <= i < states.len() - 1 ==>
        apply.ensures((states[i], #[trigger] edits[i]), Ok(states[i+1]))
}

#[verifier::prophetic]
pub(crate) open spec fn completed<S, E, X, O, F: Fn(S, E) -> Result<S, X>, G: Fn(S) -> O>(
    initial: S, edits: Seq<E>, apply: F, finish: G, states: Seq<S>, result: Result<O, X>,
) -> bool {
    let count = states.len() - 1;
    &&& prefix(initial, edits, apply, states)
    &&& match result {
        Ok(output) => count == edits.len() && finish.ensures((states.last(),), output),
        Err(error) => count < edits.len() &&
            apply.ensures((states.last(), edits[count]), Err(error)),
    }
}
}

// Keep all mutable state in the staged value until the last edit succeeds.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        forall|states: Seq<S>| #[trigger] prefix(initial, edits@, apply, states) ==>
            if states.len() - 1 < edits.len() {
                apply.requires((states.last(), edits@[states.len() - 1]))
            } else { finish.requires((states.last(),)) },
    ensures
        exists|states: Seq<S>| #[trigger] completed(initial, edits@, apply, finish, states, r),
))]
pub(crate) fn run<S, E, X, O, F: Fn(S, E) -> Result<S, X>, G: Fn(S) -> O>(
    initial: S,
    edits: Vec<E>,
    apply: F,
    finish: G,
) -> Result<O, X> {
    let mut state = initial;
    let mut iter = edits.into_iter();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut states = seq![initial];
        let ghost mut left = edits@.len() as int;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            iter.obeys_prophetic_iter_laws(),
            iter.remaining() == edits@.skip(states.len() - 1),
            left == edits.len() - (states.len() - 1),
            prefix(initial, edits@, apply, states), state == states.last(),
            forall|path: Seq<S>| #[trigger] prefix(initial, edits@, apply, path) ==>
                if path.len() - 1 < edits.len() {
                    apply.requires((path.last(), edits@[path.len() - 1]))
                } else { finish.requires((path.last(),)) },
        decreases left,
    ))]
    loop {
        let Some(edit) = iter.next() else {
            let output = finish(state);
            #[cfg(verus_keep_ghost)]
            proof! { assert(completed(initial, edits@, apply, finish, states, Ok(output))); }
            return Ok(output);
        };
        state = match apply(state, edit) {
            Ok(next) => next,
            Err(error) => {
                #[cfg(verus_keep_ghost)]
                proof! { assert(completed(initial, edits@, apply, finish, states, Err(error))); }
                return Err(error);
            }
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i: int| 0 <= i < states.len() implies
                apply.ensures((states.push(state)[i], #[trigger] edits@[i]), Ok(states.push(state)[i+1])) by {
                if i < states.len() - 1 {
                    assert(apply.ensures((states[i], edits@[i]), Ok(states[i+1])));
                }
            }
            assert(iter.remaining() =~= edits@.skip(states.len() as int));
            states = states.push(state);
            left = left - 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::run;
    use std::cell::RefCell;

    #[test]
    fn first_error_stops_the_batch_without_finalizing() {
        let visited = RefCell::new(Vec::new());
        let result = run(
            0,
            vec![2, 3, 5, 7],
            |sum, edit| {
                visited.borrow_mut().push((sum, edit));
                if edit >= 5 { Err(edit) } else { Ok(sum + edit) }
            },
            |_| panic!("failed batches must not be finalized"),
        );
        assert_eq!(result, Err(5));
        assert_eq!(visited.into_inner(), [(0, 2), (2, 3), (5, 5)]);
    }

    #[test]
    fn successful_batches_finalize_once_even_when_empty() {
        for edits in [vec![], vec![2, 3, 5]] {
            let finished = RefCell::new(Vec::new());
            let result = run(
                Vec::new(),
                edits.clone(),
                |mut state, edit| {
                    state.push(edit);
                    Ok::<_, ()>(state)
                },
                |state| {
                    finished.borrow_mut().push(state);
                },
            );
            assert_eq!(result, Ok(()));
            assert_eq!(finished.into_inner(), [edits]);
        }
    }
}
