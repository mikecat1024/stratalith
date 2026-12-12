use crate::attachment::forest;
use crate::element::{ElementId, OperationId};
use crate::reindex::{current, representable};
use crate::replica_population::{population, shown, size};
use crate::run_map::Runs;
use crate::scalar_index::visible;
use crate::scalar_text::text;
use crate::undo::UndoneGroups;
use vstd::prelude::*;

verus! {
type Groups = UndoneGroups<OperationId, (u64, OperationId)>;

pub(crate) proof fn equivalent(m: Runs, roots: Seq<ElementId>, a: &Groups, b: &Groups)
    requires forest(m, roots), forall|id: OperationId| #[trigger] a.inactive(id) == b.inactive(id),
    ensures current(m, a) == current(m, b),
        representable(m, roots, a) == representable(m, roots, b),
        population(m, a) == population(m, b),
        visible(m, roots, a) == visible(m, roots, b),
        text(m, roots, a) == text(m, roots, b),
{
    assert(current(m, a) =~= current(m, b));
    size(m, roots, a);
    assert(shown(m, a) =~= shown(m, b));
    assert(population(m, a) == population(m, b));
    assert((|id: ElementId| population(m, a).contains(id))
        =~= (|id: ElementId| population(m, b).contains(id)));
    assert(visible(m, roots, a) == visible(m, roots, b));
    assert(text(m, roots, a) =~= text(m, roots, b));
}
}
