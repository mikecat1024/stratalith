use crate::{ApplyOutcome, DocumentEdit, DocumentOperation, OperationId, TextReplica};
use crate::document_effects::result;
use crate::document_trace::{State, patches, valid};
use crate::element::ElementId;
use crate::reindex::{current, rendered};
use crate::replica_population::{population, size};
use crate::run_map::{Runs, owner};
use crate::scalar_index::visible;
use crate::scalar_text::text;
use crate::targets::{affected, changes};
use crate::undo_update::Groups;
use vstd::prelude::*;

verus! {
pub(crate) open spec fn updated_step(a: State, b: State) -> bool {
    exists|op: DocumentOperation| op.edit is SetUndone
        && #[trigger] result(&a.0, &a.1, &b.0, &b.1, op, Ok(ApplyOutcome::Applied))
}

// Each insertion and deletion mark belongs to a patch on this node.
// A node need not know about unrelated patches in the document log.
pub(crate) open spec fn origins(a: State) -> bool {
    forall|node: OperationId| #[trigger] a.1.texts@.contains_key(node) ==> {
        let m = a.1.texts@[node].state.union.runs@;
        forall|k: ElementId| #[trigger] m.contains_key(k) ==> {
            &&& changes(&a.0, m[k].first.insertion, node)
            &&& forall|id: OperationId| #[trigger] m[k].deletions@.contains(id) ==>
                changes(&a.0, id, node)
        }
    }
}

pub(crate) open spec fn matching(x: &TextReplica, y: &TextReplica) -> bool {
    let u = &x.state.union;
    let v = &y.state.union;
    let g = &x.state.undone_groups;
    let h = &y.state.undone_groups;
    &&& visible(u.runs@, u.roots@, g) == visible(v.runs@, v.roots@, h)
    &&& text(u.runs@, u.roots@, g) == text(v.runs@, v.roots@, h)
    &&& rendered(u.runs@, u.order@, u.order@.len() as int)
        == rendered(v.runs@, v.order@, v.order@.len() as int)
}

pub(crate) open spec fn same_text(a: State, c: State) -> bool {
    &&& a.1.texts@.dom() == c.1.texts@.dom()
    &&& forall|node: OperationId| #[trigger] a.1.texts@.contains_key(node)
        ==> matching(&a.1.texts@[node], &c.1.texts@[node])
}

pub(crate) open spec fn preserved(x: &TextReplica, y: &TextReplica) -> bool {
    x.state.union.runs == y.state.union.runs && x.state.union.roots == y.state.union.roots
}

pub(crate) proof fn keep(a: State, b: State)
    requires valid(a), updated_step(a, b),
    ensures a.1.texts@.dom() == b.1.texts@.dom(),
        forall|node: OperationId| #[trigger] a.1.texts@.contains_key(node)
            ==> preserved(&a.1.texts@[node], &b.1.texts@[node]),
{
    let op = choose|op: DocumentOperation| op.edit is SetUndone
        && #[trigger] result(&a.0, &a.1, &b.0, &b.1, op, Ok(ApplyOutcome::Applied));
    if let DocumentEdit::SetUndone { targets, undone } = op.edit {
        let nodes = choose|nodes: Set<OperationId>|
            (forall|node: OperationId| #[trigger] nodes.contains(node) == affected(&a.0, targets@, node))
            && #[trigger] crate::propagate::propagated(a.1.texts@, b.1.texts@, nodes, op.id, targets@, undone);
        assert forall|node: OperationId| #[trigger] a.1.texts@.contains_key(node) implies
            preserved(&a.1.texts@[node], &b.1.texts@[node]) by {
            let x = &a.1.texts@[node];
            let y = &b.1.texts@[node];
            if nodes.contains(node) {
                assert(!x.history.index().contains_key(op.id));
                crate::text_replica::expose(x, y, op.id, op.id.sequence, targets@, undone,
                    Ok(ApplyOutcome::Applied));
            } else {
                assert(*y == *x);
            }
        }
    }
}

// Only actual runs need equal visibility. Group registers for unrelated
// operations can differ even when both rendered sequences are identical.
proof fn equal_population(m: Runs, roots: Seq<ElementId>, g: &Groups, h: &Groups)
    requires crate::attachment::forest(m, roots),
        forall|k: ElementId| #[trigger] m.contains_key(k) ==>
        current(m, g)(k) == current(m, h)(k),
    ensures population(m, g) == population(m, h),
{
    size(m, roots, g);
    size(m, roots, h);
    assert forall|id: ElementId| #[trigger] population(m, g).contains(id)
        == population(m, h).contains(id) by {
        if population(m, g).contains(id) {
            let k = choose|k: ElementId| #[trigger] owner(m, k, id) && current(m, g)(k);
            assert(m.contains_key(k));
            assert(population(m, h).contains(id));
        }
        if population(m, h).contains(id) {
            let k = choose|k: ElementId| #[trigger] owner(m, k, id) && current(m, h)(k);
            assert(m.contains_key(k));
            assert(population(m, g).contains(id));
        }
    }
    assert(population(m, g) =~= population(m, h));
}

pub(crate) proof fn render(x: &TextReplica, y: &TextReplica)
    requires
        crate::undo_live::ready(&x.history, &x.state),
        crate::undo_live::ready(&y.history, &y.state),
        preserved(x, y),
        ({
            let m = x.state.union.runs@;
            let g = &x.state.undone_groups;
            let h = &y.state.undone_groups;
            forall|k: ElementId| #[trigger] m.contains_key(k) ==> {
                &&& g.inactive(m[k].first.insertion) == h.inactive(m[k].first.insertion)
                &&& forall|id: OperationId| #[trigger] m[k].deletions@.contains(id) ==>
                    g.inactive(id) == h.inactive(id)
            }
        }),
    ensures matching(x, y),
{
    let u = &x.state.union;
    let v = &y.state.union;
    let m = u.runs@;
    let roots = u.roots@;
    let g = &x.state.undone_groups;
    let h = &y.state.undone_groups;
    equal_population(m, roots, g, h);
    assert((|id: ElementId| population(m, g).contains(id))
        =~= (|id: ElementId| population(m, h).contains(id)));
    assert(visible(m, roots, g) == visible(m, roots, h));
    assert(text(m, roots, g) =~= text(m, roots, h));
    crate::scalar_render::exact(m, roots, g, u.order@);
    crate::scalar_render::exact(m, roots, h, v.order@);
}

pub(crate) proof fn restored(a: State, b: State, c: State)
    requires valid(a), valid(b), valid(c), updated_step(a, b), updated_step(b, c),
        patches(&a.0, &c.0), origins(a),
        forall|k: OperationId| #[trigger] c.1.undone.inactive(k) == a.1.undone.inactive(k),
    ensures same_text(a, c),
{
    keep(a, b);
    keep(b, c);
    assert forall|node: OperationId| #[trigger] a.1.texts@.contains_key(node) implies
        matching(&a.1.texts@[node], &c.1.texts@[node]) by {
        let x = &a.1.texts@[node];
        let y = &c.1.texts@[node];
        let g = &x.state.undone_groups;
        let h = &y.state.undone_groups;
        assert(b.1.texts@.contains_key(node));
        assert(c.1.texts@.contains_key(node));
        assert forall|id: OperationId| #[trigger] changes(&a.0, id, node) implies
            g.inactive(id) == h.inactive(id) by {
            assert(changes(&c.0, id, node));
            assert(c.1.undone.inactive(id) == a.1.undone.inactive(id));
        }
        render(x, y);
    }
}
}
