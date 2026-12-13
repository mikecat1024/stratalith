use super::element::{ElementId, OperationId};
use super::run::{self, Run};
use super::{historical, visible};
use std::collections::{BTreeMap, BTreeSet};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::{btree::*, iter::IteratorSpec}};

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn rendered(
    m: crate::run_map::Runs, order: Seq<(ElementId, usize)>, active: Set<OperationId>, n: int,
) -> Seq<char>
    decreases n,
{
    if n <= 0 { seq![] } else {
        let prior = rendered(m, order, active, n - 1);
        let run = m[order[n - 1].0];
        if historical::shown(active, run) { prior + run.text@ } else { prior }
    }
}

proof fn concatenate(
    m: crate::run_map::Runs, order: Seq<(ElementId, usize)>, active: Set<OperationId>,
    parts: Seq<(bool, &str)>, n: int,
)
    requires
        0 <= n <= order.len() == parts.len(),
        forall|i: int| 0 <= i < n ==> {
            let run = m[order[i].0];
            &&& (#[trigger] parts[i]).0 == historical::shown(active, run)
            &&& parts[i].1@ == run.text@
        },
    ensures visible::rendered(parts, n) == rendered(m, order, active, n),
    decreases n,
{
    if n > 0 {
        concatenate(m, order, active, parts, n - 1);
        assert(parts[n - 1].1@ == m[order[n - 1].0].text@);
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        btree_map_wf(runs), btree_set_wf(active),
        forall|i: int| 0 <= i < order.len() ==> {
            &&& runs@.contains_key((#[trigger] order@[i]).0)
            &&& btree_set_wf(&runs@[order@[i].0].deletions)
        },
    ensures r@ == rendered(runs@, order@, active@, order.len() as int),
))]
pub(super) fn render<'a>(
    runs: &'a BTreeMap<ElementId, Run>,
    order: &[(ElementId, usize)],
    active: &BTreeSet<OperationId>,
) -> String {
    let read = {
        #[cfg_attr(verus_keep_ghost, verus_spec(p =>
            requires btree_map_wf(runs), btree_set_wf(active),
                runs@.contains_key(row.0), btree_set_wf(&runs@[row.0].deletions),
            ensures p.0 == historical::shown(active@, runs@[row.0]), p.1@ == runs@[row.0].text@,
        ))]
        |row: &(ElementId, usize)| -> (bool, &'a str) {
            let run = run::get(runs, row.0);
            (historical::visible(active, run), run.text.as_str())
        }
    };
    let iter = order.iter();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i: int| 0 <= i < iter.remaining().len() implies
            read.requires((#[trigger] iter.remaining()[i],)) by {
            assert(*iter.remaining()[i] == order@[i]);
        }
    }
    let mapped = iter.map(read);
    let text = visible::render(mapped, order.len());
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i: int| 0 <= i < order.len() implies {
            let run = runs@[order@[i].0];
            &&& (#[trigger] mapped.remaining()[i]).0 == historical::shown(active@, run)
            &&& mapped.remaining()[i].1@ == run.text@
        } by {
            assert(*iter.remaining()[i] == order@[i]);
            assert(read.ensures((iter.remaining()[i],), mapped.remaining()[i]));
        }
        concatenate(runs@, order@, active@, mapped.remaining(), order.len() as int);
    }
    text
}
