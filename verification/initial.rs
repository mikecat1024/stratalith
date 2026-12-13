// A sufficient input-only condition for mixed staging. Charge the full new
// field each time, without crediting removed or hidden text.
use crate::{Document, Edit, NodeId, ancestor::{nearest, is_block},
    cursor::{subtree_width, node_width}, forest::{forest, edge}, text::field,
    wrap::{sound, EditHandler}, wrapping::{only_wrap, budget, cost, monotone, unchanged},
    trace::{write_result, replacement_block}, mixed::{pending_empty, origin, available},
    stage::prefix, tree::Staged, remap::Change};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn charge(edit: Edit) -> nat {
    match edit {
        Edit::ReplaceNodeText { text, .. } => text@.len(),
        _ => 0,
    }
}

pub(crate) open spec fn remaining(es: Seq<Edit>, i: int) -> nat
    decreases es.len()-i,
{
    if 0 <= i < es.len() { charge(es[i]) + remaining(es, i+1) } else { 0 }
}

pub(crate) open spec fn room(doc: Document, edit: Edit, extra: nat) -> bool {
    only_wrap(edit) || exists|b: NodeId| #[trigger] replacement_block(doc, edit, b)
        && subtree_width(doc.arena.nodes@, b) + extra <= usize::MAX
}

pub(crate) open spec fn sufficient(doc: Document, es: Seq<Edit>) -> bool {
    forall|i: int| 0 <= i < es.len() ==> room(doc, #[trigger] es[i], remaining(es, 0))
}

// Wrapping may reparent a text block, but it cannot detach its inlines.
// Replacing a field cannot change which nodes carry text.
pub(crate) open spec fn stable(a: Document, b: Document) -> bool {
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    forall|k: u64| #[trigger] m.contains_key(k) ==> {
        &&& n.contains_key(k)
        &&& is_block(m[k].kind) == is_block(n[k].kind)
        &&& field(m[k].kind).is_some() == field(n[k].kind).is_some()
        &&& !is_block(m[k].kind) ==> m[k].parent == n[k].parent
    }
}

pub(crate) proof fn same_block(a: Document, b: Document, d: Map<u64, nat>, e: Map<u64, nat>, id: NodeId)
    requires stable(a, b), forest(a.arena.nodes@, d), forest(b.arena.nodes@, e),
        a.arena.nodes@.contains_key(id.0),
    ensures nearest(a.arena.nodes@, d, id) == nearest(b.arena.nodes@, e, id),
    decreases d[id.0],
{
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    if !is_block(m[id.0].kind) {
        if let Some(p) = m[id.0].parent {
            assert(edge(m, p.0, id, d));
            assert(edge(n, p.0, id, e));
            same_block(a, b, d, e, p);
        }
    }
}

pub(crate) open spec fn growth(a: Document, b: Document, amount: nat) -> bool {
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    forall|id: NodeId| m.contains_key(id.0) && is_block(m[id.0].kind) ==>
        #[trigger] subtree_width(n, id) <= subtree_width(m, id) + amount
}

proof fn copied_widths(a: Document, b: Document)
    requires sound(a), sound(b), unchanged(a.arena.nodes@, b.arena.nodes@),
    ensures growth(a, b, 0),
{
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    let e = choose|e: Map<u64, nat>| #[trigger] forest(n, e);
    assert forall|id: NodeId| m.contains_key(id.0) && is_block(m[id.0].kind) implies
        #[trigger] subtree_width(n, id) <= subtree_width(m, id) by {
        crate::wrapping::widths(m, n, d, e, id);
    }
}

pub(crate) proof fn written_widths(a: Document, b: Document, edit: Edit, cs: Seq<Change>)
    requires sound(a), write_result(a, b, edit, Some(cs)),
    ensures growth(a, b, charge(edit)),
{
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    if let Edit::ReplaceNodeText { node, text } = edit {
        assert(node_width(n[node.0].kind) == text@.len());
        assert forall|id: NodeId| m.contains_key(id.0) && is_block(m[id.0].kind) implies
            #[trigger] subtree_width(n, id) <= subtree_width(m, id) + charge(edit) by {
            crate::trace::width_after_write(m, n, d, id, node, seq![], seq![id], m.dom().len(), 0);
        }
    }
}

pub(crate) proof fn transfer(a: Document, b: Document, edit: Edit, amount: nat, rest: nat)
    requires sound(b), stable(a, b), growth(a, b, amount),
        room(a, edit, amount + rest), charge(edit) <= rest,
    ensures room(b, edit, rest),
{
    if !only_wrap(edit) {
        let m = a.arena.nodes@;
        let n = b.arena.nodes@;
        let block = choose|id: NodeId| #[trigger] replacement_block(a, edit, id)
            && subtree_width(m, id) + (amount + rest) <= usize::MAX;
        if let Edit::ReplaceNodeText { node, .. } = edit {
            let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d) && nearest(m, d, node) == Some(block);
            let e = choose|e: Map<u64, nat>| #[trigger] forest(n, e);
            same_block(a, b, d, e, node);
            assert(subtree_width(n, block) <= subtree_width(m, block) + amount);
            assert(replacement_block(b, edit, block));
        }
    }
}
}

verus! {
pub(crate) proof fn included(es: Seq<Edit>, i: int, j: int)
    requires 0 <= i <= j < es.len(),
    ensures charge(es[j]) <= remaining(es, i),
    decreases j-i,
{
    if i < j { included(es, i+1, j); }
}

pub(crate) open spec fn future(doc: Document, es: Seq<Edit>, i: int) -> bool {
    forall|j: int| i <= j < es.len() ==> room(doc, #[trigger] es[j], remaining(es, i))
}

proof fn start_copy(doc: Document, start: Staged, es: Seq<Edit>)
    requires sound(doc), origin(doc, start), sufficient(doc, es),
    ensures future(start.document, es, 0), effect(doc, start.document, 0),
{
    let m = doc.arena.nodes@;
    let n = start.document.arena.nodes@;
    assert forall|k: u64| #[trigger] m.contains_key(k) && crate::wrapping::content(m[k].kind) implies
        n.contains_key(k) && n[k].kind == m[k].kind && n[k].children@ == m[k].children@ by {
        assert(n.contains_key(k));
    }
    assert(stable(doc, start.document));
    copied_widths(doc, start.document);
    assert forall|j: int| 0 <= j < es.len() implies
        room(start.document, #[trigger] es[j], remaining(es, 0)) by {
        included(es, 0, j);
        transfer(doc, start.document, es[j], 0, remaining(es, 0));
    }
}

proof fn advance<H: EditHandler>(s: Staged, t: Staged, es: Seq<Edit>, i: int)
    requires
        0 <= i < es.len(), future(s.document, es, i),
        Staged::apply::<H>.requires((s, es[i])),
        Staged::apply::<H>.ensures((s, es[i]), Ok(t)),
    ensures future(t.document, es, i+1), effect(s.document, t.document, charge(es[i])),
{
    let edit = es[i];
    if only_wrap(edit) {
        copied_widths(s.document, t.document);
    } else {
        written_widths(s.document, t.document, edit, t.changes@.skip(s.changes@.len() as int));
    }
    assert forall|j: int| i+1 <= j < es.len() implies
        room(t.document, #[trigger] es[j], remaining(es, i+1)) by {
        included(es, i+1, j);
        transfer(s.document, t.document, es[j], charge(edit), remaining(es, i+1));
    }
}

pub(crate) proof fn reachable<H: EditHandler>(
    doc: Document, start: Staged, es: Seq<Edit>, states: Seq<Staged>, i: int,
)
    requires
        sound(doc), origin(doc, start), sufficient(doc, es),
        prefix(start, es, Staged::apply::<H>, states), 0 <= i < states.len(),
        doc.arena.next_id + budget(es, es.len() as int) <= u64::MAX,
    ensures
        pending_empty(states[i]),
        states[i].document.arena.next_id == doc.arena.next_id + budget(es, i),
        future(states[i].document, es, i),
        remaining(es, i) <= remaining(es, 0),
        effect(doc, states[i].document, (remaining(es, 0) - remaining(es, i)) as nat),
        i < es.len() ==> Staged::apply::<H>.requires((states[i], es[i])),
    decreases i,
{
    let apply = Staged::apply::<H>;
    if i == 0 {
        start_copy(doc, start, es);
    } else {
        reachable::<H>(doc, start, es, states, i-1);
        assert(apply.ensures((states[i-1], es[i-1]), Ok(states[i])));
        advance::<H>(states[i-1], states[i], es, i-1);
        assert(remaining(es, i-1) == charge(es[i-1]) + remaining(es, i));
        chain(doc, states[i-1].document, states[i].document,
            (remaining(es, 0) - remaining(es, i-1)) as nat, charge(es[i-1]));
    }
    if i < es.len() {
        monotone(es, i+1, es.len() as int);
        assert(budget(es, i+1) == budget(es, i) + cost(es[i]));
        assert(room(states[i].document, es[i], remaining(es, i)));
        assert(only_wrap(es[i]) || available(states[i].document, es[i]));
    }
}

pub(crate) proof fn discharge<H: EditHandler>(doc: Document, es: Seq<Edit>)
    requires sound(doc), sufficient(doc, es),
        doc.arena.next_id + budget(es, es.len() as int) <= u64::MAX,
    ensures crate::mixed::supported::<H>(doc, es),
{
    assert forall|start: Staged, states: Seq<Staged>|
        #[trigger] prefix(start, es, Staged::apply::<H>, states) && origin(doc, start)
        && states.len()-1 < es.len() implies {
            let edit = es[states.len()-1];
            crate::mixed::accepts(states.last().document, edit)
        } by {
        reachable::<H>(doc, start, es, states, states.len()-1);
    }
}
}

verus! {
pub(crate) open spec fn effect(a: Document, b: Document, amount: nat) -> bool {
    stable(a, b) && growth(a, b, amount) && crate::mixed::targets(a, b)
}

proof fn chain(a: Document, b: Document, c: Document, first: nat, second: nat)
    requires effect(a, b, first), effect(b, c, second),
    ensures effect(a, c, first + second),
{
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    let t = c.arena.nodes@;
    assert forall|id: NodeId| m.contains_key(id.0) && is_block(m[id.0].kind) implies
        #[trigger] subtree_width(t, id) <= subtree_width(m, id) + first + second by {
        assert(subtree_width(n, id) <= subtree_width(m, id) + first);
    }
}

pub(crate) proof fn selected_write<E>(
    doc: Document, copy: Document, after: Document, edit: Edit, changes: Vec<Change>,
)
    requires sound(doc), sound(copy), crate::tree::same_nodes(doc, copy),
        unchanged(doc.arena.nodes@, copy.arena.nodes@),
        crate::trace::replaced::<E>(copy, after, edit, Ok(changes)),
    ensures effect(doc, after, charge(edit)),
{
    assert(stable(doc, copy));
    assert(crate::mixed::targets(doc, copy));
    copied_widths(doc, copy);
    written_widths(copy, after, edit, changes@);
    assert(stable(copy, after));
    assert(crate::mixed::targets(copy, after));
    chain(doc, copy, after, 0, charge(edit));
}
}
