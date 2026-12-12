// Compare a sequence of actual incremental updates with a full traversal.
// The group map is fixed, so a later operation may name an invisible tail.
use crate::attachment::{attached, effect, forest, site};
use crate::element::{ElementId, OperationId, TextEdit, TextOperation};
use crate::first_success::{anchor, inserted};
use crate::registration::fresh;
use crate::reindex::{self, representable};
use crate::replica_population::length;
use crate::run::Run;
use crate::run_map::Runs;
use crate::scalar_text::text;
use crate::tail_index::{cached, entries};
use crate::tail_record::Order;
use crate::tail_walk::parent;
use crate::undo::UndoneGroups;
use std::collections::BTreeMap;
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

verus! {
type Groups = UndoneGroups<OperationId, (u64, OperationId)>;
type Tree = BTreeMap<ElementId, Run>;

spec fn end(op: TextOperation) -> ElementId {
    ElementId { insertion: op.id, character: (inserted(op).len() - 1) as u32 }
}

spec fn chain(m: Runs, roots: Seq<ElementId>, ops: Seq<&TextOperation>) -> bool {
    &&& forall|i: int| 0 <= i < ops.len() ==> {
        let op = *(#[trigger] ops[i]);
        &&& fresh(m, op.id)
        &&& 0 < inserted(op).len() <= u32::MAX as int + 1
        &&& match op.edit {
            TextEdit::Replace { deletes, .. } => deletes@.len() == 0,
            _ => false,
        }
        &&& if i == 0 { site(m, anchor(op), parent(m, roots)) }
            else { anchor(op) == Some(end(*ops[i - 1])) }
    }
    &&& forall|i: int, j: int| 0 <= i < j < ops.len() ==>
        (#[trigger] ops[i]).id != (#[trigger] ops[j]).id
}

spec fn appended(ops: Seq<&TextOperation>, groups: &Groups, n: int) -> Seq<char>
    decreases n,
{
    if n <= 0 { seq![] } else {
        let op = *ops[n - 1];
        let prior = appended(ops, groups, n - 1);
        if groups.inactive(op.id) { prior } else { prior + inserted(op) }
    }
}

proof fn bound(ops: Seq<&TextOperation>, groups: &Groups, i: int, n: int)
    requires 0 <= i <= n <= ops.len(),
    ensures appended(ops, groups, i).len() <= appended(ops, groups, n).len(),
    decreases n - i,
{
    if i < n { bound(ops, groups, i, n - 1); }
}

spec fn ready(m: Runs, roots: Seq<ElementId>, ops: Seq<&TextOperation>, i: int) -> bool {
    &&& i < ops.len() ==> site(m, anchor(*ops[i]), parent(m, roots))
    &&& forall|j: int| i <= j < ops.len() ==> fresh(m, (#[trigger] ops[j]).id)
}

proof fn advance(
    initial: Runs, start: Seq<ElementId>, a: Runs, roots: Seq<ElementId>, b: Runs, out: Seq<ElementId>,
    ops: Seq<&TextOperation>, i: int,
)
    requires chain(initial, start, ops), 0 <= i < ops.len(), ready(a, roots, ops, i),
        forest(a, roots), forest(b, out),
        attached(a, roots, b, out, parent(a, roots), ElementId { insertion: ops[i].id, character: 0 },
            ops[i].timestamp, inserted(*ops[i]), 0),
    ensures ready(b, out, ops, i + 1),
{
    let op = *ops[i];
    let first = ElementId { insertion: op.id, character: 0 };
    crate::tail_site::last(a, roots, b, out, first, op.timestamp, inserted(op));
    if i + 1 < ops.len() { assert(anchor(*ops[i + 1]) == Some(end(op))); }
    assert(exists|p: usize| #[trigger] attached(a, roots, b, out, parent(a, roots), first,
        op.timestamp, inserted(op), p));
    effect(a, roots, b, out, anchor(op), parent(a, roots), first, op.timestamp, inserted(op));
    assert forall|j: int| i + 1 <= j < ops.len() implies fresh(b, (#[trigger] ops[j]).id) by {
        assert(fresh(a, ops[j].id) && ops[j].id != op.id);
    }
}

pub(crate) fn step(
    runs: &mut Tree, roots: &mut Vec<ElementId>, groups: &Groups, order: &mut Vec<(ElementId, usize)>,
    op: &TextOperation,
)
    requires btree_map_wf(old(runs)), forest(old(runs)@, old(roots)@), groups.well_formed(),
        cached(old(runs)@, old(roots)@, groups, old(order)@),
        site(old(runs)@, anchor(*op), parent(old(runs)@, old(roots)@)),
        fresh(old(runs)@, op.id), 0 < inserted(*op).len() <= u32::MAX as int + 1,
        !groups.inactive(op.id) ==> crate::visible::length(old(order)@) + inserted(*op).len() <= usize::MAX,
        match op.edit { TextEdit::Replace { deletes, .. } => deletes@.len() == 0, _ => false },
    ensures btree_map_wf(final(runs)), forest(final(runs)@, final(roots)@),
        cached(final(runs)@, final(roots)@, groups, final(order)@),
        attached(old(runs)@, old(roots)@, final(runs)@, final(roots)@, parent(old(runs)@, old(roots)@),
            ElementId { insertion: op.id, character: 0 }, op.timestamp, inserted(*op), 0),
        crate::visible::length(final(order)@) == crate::visible::length(old(order)@)
            + if groups.inactive(op.id) { 0int } else { inserted(*op).len() as int },
        text(final(runs)@, final(roots)@, groups) == text(old(runs)@, old(roots)@, groups)
            + if groups.inactive(op.id) { seq![] } else { inserted(*op) },
{
    if let TextEdit::Replace { insert_after, deletes, text: s } = &op.edit {
        let accepted = crate::tail::try_append(runs, roots, order, groups, op, *insert_after, deletes, s);
        proof { assert(accepted); }
    }
}

proof fn same(m: Runs, roots: Seq<ElementId>, groups: &Groups, a: Order, b: Order)
    requires cached(m, roots, groups, a), cached(m, roots, groups, b),
    ensures a == b,
{
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] == b[i] by {
        assert(a[i].0 == b[i].0 && a[i].1 == b[i].1);
    }
    assert(a =~= b);
}

proof fn initial(a: Runs, roots: Seq<ElementId>, ops: Seq<&TextOperation>)
    requires chain(a, roots, ops),
    ensures ready(a, roots, ops, 0),
{}

proof fn prepare(
    a: Runs, roots: Seq<ElementId>, m: Runs, current: Seq<ElementId>, ops: Seq<&TextOperation>, i: int,
    groups: &Groups, len: usize, op: TextOperation,
)
    requires chain(a, roots, ops), 0 <= i < ops.len(), op == *ops[i], ready(m, current, ops, i),
        len == length(a, roots, groups) + appended(ops, groups, i).len(),
        length(a, roots, groups) + appended(ops, groups, ops.len() as int).len() <= usize::MAX,
    ensures fresh(m, op.id), site(m, anchor(op), parent(m, current)),
        0 < inserted(op).len() <= u32::MAX as int + 1,
        match op.edit { TextEdit::Replace { deletes, .. } => deletes@.len() == 0, _ => false },
        !groups.inactive(op.id) ==> len + inserted(op).len() <= usize::MAX,
{
    assert(fresh(m, ops[i].id));
    bound(ops, groups, i + 1, ops.len() as int);
}

proof fn compose(ops: Seq<&TextOperation>, groups: &Groups, i: int, original: Seq<char>)
    requires 0 <= i < ops.len(),
    ensures ({
        let op = *ops[i];
        let extra = if groups.inactive(op.id) { seq![] } else { inserted(op) };
        &&& appended(ops, groups, i + 1).len() == appended(ops, groups, i).len() + extra.len()
        &&& original + appended(ops, groups, i + 1) == original + appended(ops, groups, i) + extra
    }),
{
    let op = *ops[i];
    let extra = if groups.inactive(op.id) { seq![] } else { inserted(op) };
    assert(original + appended(ops, groups, i + 1) =~= original + appended(ops, groups, i) + extra);
}

fn apply_all(
    runs: &mut Tree, roots: &mut Vec<ElementId>, groups: &Groups, ops: &[&TextOperation],
    mut order: Vec<(ElementId, usize)>,
) -> (result: Vec<(ElementId, usize)>)
    requires btree_map_wf(old(runs)), forest(old(runs)@, old(roots)@), groups.well_formed(),
        cached(old(runs)@, old(roots)@, groups, order@),
        chain(old(runs)@, old(roots)@, ops@),
        length(old(runs)@, old(roots)@, groups) + appended(ops@, groups, ops.len() as int).len() <= usize::MAX,
    ensures btree_map_wf(final(runs)), forest(final(runs)@, final(roots)@),
        cached(final(runs)@, final(roots)@, groups, result@),
        text(final(runs)@, final(roots)@, groups) ==
            text(old(runs)@, old(roots)@, groups) + appended(ops@, groups, ops.len() as int),
{
    hide(chain);
    hide(ready);
    hide(forest);
    hide(text);
    proof {
        assert(text(old(runs)@, old(roots)@, groups) + seq![] =~= text(old(runs)@, old(roots)@, groups));
        initial(runs@, roots@, ops@);
    }
    let mut i = 0;
    while i < ops.len()
        invariant
            i <= ops.len(), groups.well_formed(), btree_map_wf(runs), forest(runs@, roots@),
            chain(old(runs)@, old(roots)@, ops@), ready(runs@, roots@, ops@, i as int),
            cached(runs@, roots@, groups, order@),
            text(runs@, roots@, groups) == text(old(runs)@, old(roots)@, groups) + appended(ops@, groups, i as int),
            crate::visible::length(order@) == length(old(runs)@, old(roots)@, groups)
                + appended(ops@, groups, i as int).len(),
            length(old(runs)@, old(roots)@, groups) + appended(ops@, groups, ops.len() as int).len() <= usize::MAX,
        decreases ops.len() - i,
    {
        let op = ops[i];
        let ghost a = runs@;
        let ghost prior = roots@;
        proof {
            prepare(old(runs)@, old(roots)@, a, prior, ops@, i as int, groups, crate::visible::length(order@), *op);
        }
        step(runs, roots, groups, &mut order, op);
        proof {
            advance(old(runs)@, old(roots)@, a, prior, runs@, roots@, ops@, i as int);
            compose(ops@, groups, i as int, text(old(runs)@, old(roots)@, groups));
        }
        i += 1;
    }
    order
}

fn compare(
    runs: &mut Tree, roots: &mut Vec<ElementId>, groups: &Groups, ops: &[&TextOperation],
) -> (result: (String, Vec<(ElementId, usize)>, Vec<(ElementId, usize)>, String))
    requires btree_map_wf(old(runs)), forest(old(runs)@, old(roots)@), groups.well_formed(),
        chain(old(runs)@, old(roots)@, ops@),
        length(old(runs)@, old(roots)@, groups) + appended(ops@, groups, ops.len() as int).len() <= usize::MAX,
    ensures btree_map_wf(final(runs)), forest(final(runs)@, final(roots)@),
        cached(final(runs)@, final(roots)@, groups, result.1@),
        result.1@ == result.2@,
        result.0@ == text(old(runs)@, old(roots)@, groups),
        result.3@ == text(final(runs)@, final(roots)@, groups),
        result.3@ == result.0@ + appended(ops@, groups, ops.len() as int),
{
    hide(chain);
    hide(forest);
    hide(text);
    let mut order = Vec::new();
    reindex::head(runs, roots, &mut order, groups);
    proof {
        entries(runs@, roots@, groups, order@);
        crate::scalar_render::exact(runs@, roots@, groups, order@);
    }
    let original = reindex::head_text(runs, &order);
    let order = apply_all(runs, roots, groups, ops, order);
    proof {
        entries(runs@, roots@, groups, order@);
        assert(representable(runs@, roots@, groups));
        crate::scalar_render::exact(runs@, roots@, groups, order@);
    }
    let result = reindex::head_text(runs, &order);
    let mut rebuilt = Vec::new();
    reindex::head(runs, roots, &mut rebuilt, groups);
    proof { same(runs@, roots@, groups, order@, rebuilt@); }
    (original, order, rebuilt, result)
}
}
