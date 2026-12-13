use crate::attachment::forest;
use crate::element::{ElementId, OperationId};
use crate::registration::covered;
use crate::reindex::current;
use crate::replica_capacity::locate;
use crate::replica_lookup::{at, present, single, unique};
use crate::replica_offsets::count;
use crate::replica_walk::{complete, keys};
use crate::run_map::{Runs, owner};
use crate::undo::UndoneGroups;
use vstd::{iset::ISet, prelude::*};

verus! {
type Groups = UndoneGroups<OperationId, (u64, OperationId)>;

pub(crate) open spec fn shown(m: Runs, groups: &Groups) -> spec_fn(ElementId) -> bool {
    |id: ElementId| exists|k: ElementId| #[trigger] owner(m, k, id) && current(m, groups)(k)
}

pub(crate) open spec fn population(m: Runs, groups: &Groups) -> Set<ElementId> {
    Set::new(shown(m, groups)).unwrap()
}

pub(crate) open spec fn length(m: Runs, roots: Seq<ElementId>, groups: &Groups) -> nat {
    let all = keys(m, roots);
    count(m, all, current(m, groups), all.len() as int)
}

pub(crate) proof fn size(m: Runs, roots: Seq<ElementId>, groups: &Groups)
    requires forest(m, roots),
    ensures length(m, roots, groups) == population(m, groups).len(),
        Set::new(shown(m, groups)).is_some(),
        forall|id: ElementId| #[trigger] population(m, groups).contains(id) ==
            (exists|k: ElementId| #[trigger] owner(m, k, id) && current(m, groups)(k)),
{
    complete(m, roots);
    let all = keys(m, roots);
    let show = current(m, groups);
    let n = length(m, roots, groups);
    let visible = Seq::new(n, |pos: int|
        choose|id: ElementId| #[trigger] at(m, all, show, pos, id) && covered(m, id));
    assert forall|pos: int| 0 <= pos < n implies at(m, all, show, pos, #[trigger] visible[pos]) by {
        locate(m, all, show, all.len() as int, pos);
    }
    assert forall|i: int, j: int| 0 <= i < j < n implies
        #[trigger] visible[i] != #[trigger] visible[j] by {
        if visible[i] == visible[j] {
            unique(m, all, show, i, j, visible[i]);
        }
    }
    let predicate = shown(m, groups);
    assert forall|id: ElementId| #[trigger] visible.to_set().contains(id) == predicate(id) by {
        if visible.to_set().contains(id) {
            assert(visible.contains(id));
            let pos = visible.index_of(id);
            assert(at(m, all, show, pos, id));
            let i = choose|i: int| 0 <= i < all.len() && show(all[i]) && #[trigger] owner(m, all[i], id)
                && pos == count(m, all, show, i) + id.character - all[i].character;
            assert(owner(m, all[i], id));
        }
        if predicate(id) {
            let k = choose|k: ElementId| #[trigger] owner(m, k, id) && show(k);
            present(m, all, show, k, id);
            let pos = choose|pos: int| 0 <= pos < n && #[trigger] at(m, all, show, pos, id);
            single(m, all, show, pos, visible[pos], id);
            assert(visible.to_set().contains(visible[pos]));
        }
    }
    assert(visible.to_set().to_iset() =~= ISet::new(predicate));
    assert(ISet::new(predicate).finite());
    assert(Set::new(predicate).is_some());
    assert(visible.to_set() =~= population(m, groups));
    visible.unique_seq_to_set();
}
}
