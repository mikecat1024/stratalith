use crate::{Document, Edit, NodeId, TextBlockPosition, remap::{Change, prefix, admissible, mappable},
    tree::Staged, wrap::sound, wrapping::{in_bounds, only_wrap}, trace::replacement_block};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn available(doc: Document, edit: Edit) -> bool {
    exists|block: NodeId| #[trigger] replacement_block(doc, edit, block)
}

pub(crate) open spec fn can_type(doc: Document, edit: Edit) -> bool {
    match crate::typing::insertion(edit) {
        Some((at, _)) => crate::typing::target(doc, edit, at).is_some()
            && at.offset <= crate::cursor::node_width(doc.arena.nodes@[crate::typing::target(doc, edit, at).unwrap().0].kind),
        None => false,
    }
}

pub(crate) open spec fn code_range(doc: Document, span: crate::BlockSpan) -> bool {
    span.anchor.block == span.focus.block && crate::typing::code(doc, span.anchor)
}

pub(crate) open spec fn offsets_valid(doc: Document, edit: Edit) -> bool {
    if let Edit::Delete(span) = edit {
        let len = crate::cursor::node_width(doc.arena.nodes@[span.anchor.block.0].kind);
        code_range(doc, span) && span.anchor.offset <= len && span.focus.offset <= len
    } else {
        crate::typing::insertion(edit).is_none() || can_type(doc, edit)
    }
}

pub(crate) open spec fn deleted(a: Document, b: Document, span: crate::BlockSpan, delta: Seq<Change>) -> bool {
    let block = span.anchor.block;
    let x = span.anchor.offset;
    let y = span.focus.offset;
    let start = if x <= y { x } else { y };
    let end = if x <= y { y } else { x };
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    let s = crate::text::field(m[block.0].kind).unwrap()@;
    let v = crate::text::field(n[block.0].kind);
    &&& offsets_valid(a, Edit::Delete(span))
    &&& b.blocks@ == a.blocks@
    &&& if start == end {
        a == b && delta.len() == 0
    } else {
        &&& v.is_some() && v.unwrap()@ == s.take(start as int) + s.skip(end as int)
        &&& n == m.insert(block.0, crate::text::written(m[block.0], v.unwrap()))
        &&& delta =~= seq![Change::Delete { block, start, end }]
    }
}

pub(crate) open spec fn accepts(doc: Document, edit: Edit) -> bool {
    if let Edit::Delete(span) = edit { code_range(doc, span) } else {
        only_wrap(edit) || available(doc, edit) || match crate::typing::insertion(edit) {
            Some((at, _)) => crate::typing::target(doc, edit, at).is_some(),
            None => false,
        }
    }
}

pub(crate) open spec fn typed(a: Document, b: Document, edit: Edit, delta: Seq<Change>) -> bool {
    let (at, input) = crate::typing::insertion(edit).unwrap();
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    let id = crate::typing::target(a, edit, at).unwrap().0;
    let s = crate::text::field(m[id].kind).unwrap()@;
    let v = crate::text::field(n[id].kind);
    &&& can_type(a, edit)
    &&& input.len() <= usize::MAX
    &&& a.blocks@ == b.blocks@
    &&& if input.len() == 0 {
        a == b && delta.len() == 0
    } else {
        &&& v.is_some() && v.unwrap()@ == s.take(at.offset as int) + input + s.skip(at.offset as int)
        &&& n == m.insert(id, crate::text::written(m[id], v.unwrap()))
        &&& delta =~= seq![Change::Insert { block: at.block, offset: at.offset, len: input.len() as usize }]
    }
}

pub(crate) open spec fn targets(a: Document, b: Document) -> bool {
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    forall|k: u64| #[trigger] m.contains_key(k) && (crate::wrap::inline_block(m[k].kind)
        || m[k].kind is List) ==> n.contains_key(k) && n[k].kind == m[k].kind
}

pub(crate) open spec fn pending_empty(s: Staged) -> bool {
    sound(s.document) && s.removed_blocks.bounded(s.changes@.len())
        && s.removed_blocks.snapshots@.len() == 0
}

pub(crate) open spec fn maps(a: Document, b: Document, cs: Seq<Change>) -> bool {
    forall|p: TextBlockPosition| #[trigger] in_bounds(a, p) ==> {
        let q = prefix(cs, p, cs.len() as int);
        &&& admissible(cs, p) && mappable(cs, p)
        &&& in_bounds(b, q) && q.block == p.block && q.affinity == p.affinity
    }
}

pub(crate) proof fn delta(
    at: Option<TextBlockPosition>, a: Seq<char>, b: Seq<char>, prior: Seq<Change>, result: Seq<Change>,
)
    requires crate::text::recorded(at, a, b, prior, result),
    ensures result == prior + result.skip(prior.len() as int), prior.len() <= result.len(),
        crate::text::recorded(at, a, b, seq![], result.skip(prior.len() as int)),
{
    if let Some(pos) = at {
        let (p, s) = choose|p: usize, s: usize|
            #[trigger] crate::remap::common_ends(a, b, p as int, s as int)
            && result == crate::remap::replacement_records(prior, pos, p,
                (a.len()-p) as usize, (b.len()-p) as usize, s);
        let tail = crate::remap::replacement_records(seq![], pos, p,
            (a.len()-p) as usize, (b.len()-p) as usize, s);
        assert(result =~= prior + tail);
        assert(result.skip(prior.len() as int) =~= tail);
    } else {
        assert(result.skip(prior.len() as int) =~= Seq::<Change>::empty());
    }
}

pub(crate) proof fn logged_write(
    a: Document, b: Document, id: NodeId, text: String, old_log: Seq<Change>, log: Seq<Change>,
)
    requires sound(a), b.arena.indexed(), a.blocks@ == b.blocks@, a.arena.next_id == b.arena.next_id,
        available(a, Edit::ReplaceNodeText { node: id, text }),
        ({
            let m = a.arena.nodes@;
            let n = b.arena.nodes@;
            let v = crate::text::field(n[id.0].kind);
            &&& v.is_some() && v.unwrap()@ == text@
            &&& n == m.insert(id.0, crate::text::written(m[id.0], v.unwrap()))
            &&& forall|d: Map<u64, nat>| #[trigger] crate::forest::forest(m, d) ==>
                crate::text::recorded(crate::offset::location(m, d, id),
                    crate::text::field(m[id.0].kind).unwrap()@, text@, old_log, log)
        }),
    ensures sound(b), log == old_log + log.skip(old_log.len() as int), old_log.len() <= log.len(),
        maps(a, b, log.skip(old_log.len() as int)),
        crate::trace::write_result(a, b, Edit::ReplaceNodeText { node: id, text },
            Some(log.skip(old_log.len() as int))),
{
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    let v = crate::text::field(n[id.0].kind).unwrap();
    let edit = Edit::ReplaceNodeText { node: id, text };
    let target = choose|block: NodeId| #[trigger] replacement_block(a, edit, block);
    let d = choose|d: Map<u64, nat>| #[trigger] crate::forest::forest(m, d);
    let tail = log.skip(old_log.len() as int);
    crate::trace::write_preserves(m, d, a.blocks@, id, v);
    crate::placement_invariant::after_write(m, n, d, id, v);
    assert forall|e: Map<u64, nat>| #[trigger] crate::forest::forest(m, e) implies
        crate::forest::forest(n, e) && crate::text::recorded(crate::offset::location(m, e, id),
            crate::text::field(m[id.0].kind).unwrap()@, text@, seq![], tail) by {
        crate::trace::write_preserves(m, e, a.blocks@, id, v);
        delta(crate::offset::location(m, e, id), crate::text::field(m[id.0].kind).unwrap()@,
            text@, old_log, log);
    }
    delta(crate::offset::location(m, d, id), crate::text::field(m[id.0].kind).unwrap()@,
        text@, old_log, log);
    assert(crate::trace::write_result(a, b, edit, Some(tail)));
    assert forall|p: TextBlockPosition| #[trigger] in_bounds(a, p) implies {
        let q = prefix(tail, p, tail.len() as int);
        &&& admissible(tail, p) && mappable(tail, p)
        &&& in_bounds(b, q) && q.block == p.block && q.affinity == p.affinity
    } by {
        crate::trace::selected_endpoint(a, b, edit, target, p, tail);
    }
}
}

use crate::{wrap::EditHandler, stage::prefix as staged_prefix, transactions::{end, left, right},
    wrapping::{budget, monotone, cost, clean}, remap::valid};

verus! {
pub(crate) open spec fn wraps(es: Seq<Edit>) -> bool {
    forall|i: int| 0 <= i < es.len() ==> only_wrap(#[trigger] es[i])
}

pub(crate) open spec fn origin(doc: Document, s: Staged) -> bool {
    clean(s) && crate::tree::same_nodes(doc, s.document) && s.document.blocks@ == doc.blocks@
        && s.document.arena.next_id == doc.arena.next_id
}

// Check insertion and replacement targets against the tree at the time of the write.
// No cursor mapping or document invariant is assumed for intermediate states.
#[verifier::prophetic]
pub(crate) open spec fn supported<H: EditHandler>(doc: Document, es: Seq<Edit>) -> bool {
    forall|start: Staged, states: Seq<Staged>|
        #[trigger] staged_prefix(start, es, Staged::apply::<H>, states) && origin(doc, start)
        && states.len()-1 < es.len() ==> {
            let edit = es[states.len()-1];
            accepts(states.last().document, edit)
        }
}

// Offset validity is needed for guaranteed success, not for rollback.
#[verifier::prophetic]
pub(crate) open spec fn offsets_ok<H: EditHandler>(doc: Document, es: Seq<Edit>) -> bool {
    forall|start: Staged, states: Seq<Staged>|
        #[trigger] staged_prefix(start, es, Staged::apply::<H>, states) && origin(doc, start)
        && states.len()-1 < es.len() ==> {
            let edit = es[states.len()-1];
            offsets_valid(states.last().document, edit)
        }
}

pub(crate) proof fn compose(a: Document, b: Document, c: Document, x: Seq<Change>, y: Seq<Change>)
    requires maps(a, b, x), maps(b, c, y),
    ensures maps(a, c, x+y),
{
    assert forall|p: TextBlockPosition| #[trigger] in_bounds(a, p) implies {
        let z = end(x+y, p);
        &&& admissible(x+y, p) && mappable(x+y, p)
        &&& in_bounds(c, z) && z.block == p.block && z.affinity == p.affinity
    } by {
        let q = end(x, p);
        assert(in_bounds(b, q));
        right(x, y, p, y.len() as int);
        assert forall|i: int| 0 <= i < (x+y).len() implies
            #[trigger] valid(prefix(x+y, p, i), (x+y)[i]) by {
            if i < x.len() {
                left(x, y, p, i);
                assert(valid(prefix(x, p, i), x[i]));
            } else {
                right(x, y, p, i-x.len());
                assert(valid(prefix(y, q, i-x.len()), y[i-x.len()]));
            }
        }
    }
}

pub(crate) proof fn excludes_node_edit(doc: Document, e: Edit)
    requires accepts(doc, e),
    ensures !crate::mutation::node_edit(e),
{
    if available(doc, e) {
        let block = choose|block: NodeId| #[trigger] crate::trace::replacement_block(doc, e, block);
        assert(e is ReplaceNodeText);
    }
}

pub(crate) proof fn path<H: EditHandler>(doc: Document, start: Staged, es: Seq<Edit>, states: Seq<Staged>)
    requires
        origin(doc, start), supported::<H>(doc, es),
        staged_prefix(start, es, Staged::apply::<H>, states),
        doc.arena.next_id + budget(es, es.len() as int) <= u64::MAX,
    ensures
        pending_empty(states.last()), targets(doc, states.last().document),
        states.last().document.arena.next_id == doc.arena.next_id + budget(es, states.len()-1),
        maps(start.document, states.last().document, states.last().changes@),
        states.len()-1 < es.len() ==>
            !crate::mutation::node_edit(es[states.len()-1])
            && Staged::apply::<H>.requires((states.last(), es[states.len()-1])),
    decreases states.len(),
{
    hide(sound);
    hide(available);
    let i = states.len()-1;
    let apply = Staged::apply::<H>;
    if i > 0 {
        let prior = states.drop_last();
        assert forall|j: int| 0 <= j < prior.len()-1 implies
            apply.ensures((prior[j], #[trigger] es[j]), Ok(prior[j+1])) by {
            assert(apply.ensures((states[j], es[j]), Ok(states[j+1])));
        }
        path::<H>(doc, start, es, prior);
        let s = prior.last();
        let t = states.last();
        assert(!crate::mutation::node_edit(es[i-1]));
        assert(apply.ensures((s, es[i-1]), Ok(t)));
        let delta = t.changes@.skip(s.changes@.len() as int);
        compose(start.document, s.document, t.document, s.changes@, delta);
        assert(targets(s.document, t.document));
    }
    if i < es.len() {
        excludes_node_edit(states.last().document, es[i]);
        monotone(es, i+1, es.len() as int);
        assert(budget(es, i+1) == budget(es, i) + cost(es[i]));
    }
}
}

verus! {
// Compute each block's scalar width from the input alone. This prediction is
// used only up to the first failure, since a failed batch never commits.
pub(crate) open spec fn code_width(doc: Document, es: Seq<Edit>, i: int, id: NodeId) -> nat
{
    width_from(crate::cursor::node_width(doc.arena.nodes@[id.0].kind), es, i, id)
}

pub(crate) open spec fn range_fits(span: crate::BlockSpan, width: nat) -> bool {
    span.anchor.offset <= width && span.focus.offset <= width
}

pub(crate) open spec fn remaining_width(span: crate::BlockSpan, width: nat) -> nat {
    let a = span.anchor.offset;
    let b = span.focus.offset;
    if !range_fits(span, width) { width }
    else if a <= b { (width - (b - a)) as nat }
    else { (width - (a - b)) as nat }
}

pub(crate) open spec fn width_from(initial: nat, es: Seq<Edit>, i: int, id: NodeId) -> nat
    decreases i,
{
    if i <= 0 { initial }
    else {
        let prior = width_from(initial, es, i-1, id);
        match crate::typing::insertion(es[i-1]) {
            Some((at, input)) if at.block == id => prior + input.len(),
            _ => match es[i-1] {
                Edit::ReplaceNodeText { node, text } if node == id => text@.len(),
                Edit::Delete(span) if span.anchor.block == id => remaining_width(span, prior),
                _ => prior,
            },
        }
    }
}

pub(crate) open spec fn code_node(doc: Document, node: NodeId) -> bool {
    doc.arena.nodes@.contains_key(node.0) && doc.arena.nodes@[node.0].kind is CodeBlock
}

pub(crate) open spec fn code_batch(doc: Document, es: Seq<Edit>) -> bool {
    forall|i: int| 0 <= i < es.len() ==> match crate::typing::insertion(#[trigger] es[i]) {
        Some((at, _)) => crate::typing::code(doc, at),
        None => match es[i] {
            Edit::ReplaceNodeText { node, text } => code_node(doc, node)
                && code_width(doc, es, i, node) <= usize::MAX && text@.len() <= usize::MAX,
            Edit::Delete(span) => code_range(doc, span),
            _ => only_wrap(es[i]),
        },
    }
}

pub(crate) open spec fn code_fits(doc: Document, es: Seq<Edit>) -> bool {
    code_batch(doc, es) && forall|i: int| 0 <= i < es.len() ==> {
        match crate::typing::insertion(#[trigger] es[i]) {
            Some((at, _)) => at.offset <= code_width(doc, es, i, at.block),
            None => match es[i] {
                Edit::Delete(span) => range_fits(span, code_width(doc, es, i, span.anchor.block)),
                _ => true,
            },
        }
    }
}

pub(crate) proof fn code_prefix<H: EditHandler>(
    doc: Document, start: Staged, states: Seq<Staged>, es: Seq<Edit>, i: int, block: NodeId,
)
    requires code_batch(doc, es), origin(doc, start), code_node(doc, block),
        staged_prefix(start, es, Staged::apply::<H>, states), 0 <= i < states.len(),
    ensures code_node(states[i].document, block),
        crate::cursor::node_width(states[i].document.arena.nodes@[block.0].kind)
            == code_width(doc, es, i, block),
    decreases i,
{
    let id = block.0;
    if i == 0 {
        assert(start.document.arena.nodes@.contains_key(id));
    } else {
        code_prefix::<H>(doc, start, states, es, i-1, block);
        let a = states[i-1];
        let b = states[i];
        let edit = es[i-1];
        assert(Staged::apply::<H>.ensures((a, edit), Ok(b)));
        if let Some((at, input)) = crate::typing::insertion(edit) {
            code_prefix::<H>(doc, start, states, es, i-1, at.block);
            assert(can_type(a.document, edit));
            assert(typed(a.document, b.document, edit, b.changes@.skip(a.changes@.len() as int)));
            assert(code_width(doc, es, i, block) == code_width(doc, es, i-1, block)
                + if at.block == block { input.len() } else { 0nat });
        } else if let Edit::Delete(span) = edit {
            let target = span.anchor.block;
            code_prefix::<H>(doc, start, states, es, i-1, target);
            assert(deleted(a.document, b.document, span, b.changes@.skip(a.changes@.len() as int)));
            let prior = code_width(doc, es, i-1, block);
            assert(code_width(doc, es, i, block) == if target == block {
                remaining_width(span, prior)
            } else { prior });
        } else if let Edit::ReplaceNodeText { node, text } = edit {
            code_prefix::<H>(doc, start, states, es, i-1, node);
            assert(crate::trace::write_result(a.document, b.document, edit,
                Some(b.changes@.skip(a.changes@.len() as int))));
            assert(code_width(doc, es, i, block) == if node == block { text@.len() }
                else { code_width(doc, es, i-1, block) });
        } else {
            assert(only_wrap(edit));
            assert(crate::wrapping::retained_kinds(a.document, b.document));
            assert(code_width(doc, es, i, block) == code_width(doc, es, i-1, block));
        }
    }
}

pub(crate) open spec fn code_splice(s: Seq<char>, block: NodeId, e: Edit) -> Seq<char> {
    if let Some((at, input)) = crate::typing::insertion(e) {
        if at.block == block && input.len() > 0 {
            s.take(at.offset as int) + input + s.skip(at.offset as int)
        } else { s }
    } else if let Edit::Delete(span) = e {
        let x = span.anchor.offset as int;
        let y = span.focus.offset as int;
        if span.anchor.block != block || x == y { s }
        else if x < y { s.take(x) + s.skip(y) }
        else { s.take(y) + s.skip(x) }
    } else if let Edit::ReplaceNodeText { node, text } = e {
        if node == block { text@ } else { s }
    } else { s }
}

pub(crate) open spec fn code_delta(e: Edit) -> Seq<Change> {
    if let Some((at, input)) = crate::typing::insertion(e) {
        if input.len() == 0 { seq![] }
        else { seq![Change::Insert { block: at.block, offset: at.offset, len: input.len() as usize }] }
    } else if let Edit::Delete(span) = e {
        let block = span.anchor.block;
        let x = span.anchor.offset;
        let y = span.focus.offset;
        if x == y { seq![] }
        else if x < y { seq![Change::Delete { block, start: x, end: y }] }
        else { seq![Change::Delete { block, start: y, end: x }] }
    } else { seq![] }
}

pub(crate) type Texts = IMap<NodeId, Seq<char>>;

pub(crate) open spec fn seed(doc: Document, es: Seq<Edit>, values: Texts) -> bool {
    forall|j: int| 0 <= j < es.len() ==> match #[trigger] es[j] {
        Edit::ReplaceNodeText { node, .. } => values.contains_key(node)
            && values[node] == crate::plain::content(doc, node),
        _ => true,
    }
}

pub(crate) open spec fn code_history(values: Texts, es: Seq<Edit>, n: int)
    -> (Texts, Seq<Change>)
    decreases n,
{
    if n <= 0 { (values, seq![]) } else {
        let (prior, log) = code_history(values, es, n-1);
        let e = es[n-1];
        let delta = match e {
            Edit::ReplaceNodeText { node, text } => crate::replacement::log(node, prior[node], text@),
            _ => code_delta(e),
        };
        (IMap::new(|id: NodeId| prior.contains_key(id),
            |id: NodeId| code_splice(prior[id], id, e)), log + delta)
    }
}

pub(crate) open spec fn tracked(doc: Document, block: NodeId, values: Texts) -> bool {
    values.contains_key(block) && values[block] == crate::plain::content(doc, block)
}

pub(crate) proof fn exact_prefix<H: EditHandler>(
    doc: Document, start: Staged, states: Seq<Staged>, es: Seq<Edit>, i: int, block: NodeId,
    values: Texts,
)
    requires code_batch(doc, es), origin(doc, start), code_node(doc, block),
        staged_prefix(start, es, Staged::apply::<H>, states), 0 <= i < states.len(),
        seed(doc, es, values), tracked(doc, block, values),
    ensures tracked(states[i].document, block, code_history(values, es, i).0),
        states[i].changes@ == code_history(values, es, i).1,
    decreases i,
{
    code_prefix::<H>(doc, start, states, es, i, block);
    if i == 0 {
        assert(start.changes@ =~= Seq::<Change>::empty());
    } else {
        exact_prefix::<H>(doc, start, states, es, i-1, block, values);
        let prior = code_history(values, es, i-1).0;
        code_prefix::<H>(doc, start, states, es, i-1, block);
        let a = states[i-1];
        let b = states[i];
        let e = es[i-1];
        let d = b.changes@.skip(a.changes@.len() as int);
        assert(Staged::apply::<H>.ensures((a, e), Ok(b)));
        if let Some((at, input)) = crate::typing::insertion(e) {
            code_prefix::<H>(doc, start, states, es, i-1, at.block);
            assert(typed(a.document, b.document, e, d));
        } else if let Edit::Delete(span) = e {
            assert(deleted(a.document, b.document, span, d));
        } else if let Edit::ReplaceNodeText { node, text } = e {
            code_prefix::<H>(doc, start, states, es, i-1, node);
            exact_prefix::<H>(doc, start, states, es, i-1, node, values);
            if i > 1 {
                assert(Staged::apply::<H>.ensures((states[i-2], es[i-2]), Ok(a)));
            }
            assert(crate::trace::write_result(a.document, b.document, e, Some(d)));
            crate::replacement::code_write(a.document, b.document, node, text, d);
            assert(d == crate::replacement::log(node, prior[node], text@));
        } else {
            assert(only_wrap(e));
            assert(crate::wrapping::retained_kinds(a.document, b.document));
        }
        if !(e is ReplaceNodeText) { assert(d =~= code_delta(e)); }
        assert(b.changes@ =~= a.changes@ + d);
        assert(crate::plain::content(b.document, block)
            == code_splice(crate::plain::content(a.document, block), block, e));
    }
}

proof fn code_replacement(doc: Document, node: NodeId, text: String)
    requires sound(doc), code_node(doc, node), text@.len() <= usize::MAX,
        crate::cursor::node_width(doc.arena.nodes@[node.0].kind) <= usize::MAX,
    ensures available(doc, Edit::ReplaceNodeText { node, text }),
{
    let m = doc.arena.nodes@;
    let d = choose|d: Map<u64, nat>| #[trigger] crate::forest::forest(m, d);
    assert(m.dom().len() > 0);
    assert(crate::traversal::advance(m, seq![node], false) =~= Seq::<NodeId>::empty());
    reveal_with_fuel(crate::cursor::pending_width, 2);
    assert(crate::ancestor::nearest(m, d, node) == Some(node));
    assert(replacement_block(doc, Edit::ReplaceNodeText { node, text }, node));
}

pub(crate) proof fn code_conditions<H: EditHandler>(doc: Document, es: Seq<Edit>)
    requires code_batch(doc, es),
    ensures supported::<H>(doc, es), code_fits(doc, es) ==> offsets_ok::<H>(doc, es),
{
    assert forall|start: Staged, states: Seq<Staged>|
        #[trigger] staged_prefix(start, es, Staged::apply::<H>, states) && origin(doc, start)
        && states.len()-1 < es.len() implies {
            let edit = es[states.len()-1];
            &&& accepts(states.last().document, edit)
            &&& code_fits(doc, es) ==> offsets_valid(states.last().document, edit)
        } by {
        let i = states.len()-1;
        if let Some((at, _)) = crate::typing::insertion(es[i]) {
            code_prefix::<H>(doc, start, states, es, i, at.block);
        } else if let Edit::Delete(span) = es[i] {
            code_prefix::<H>(doc, start, states, es, i, span.anchor.block);
        } else if let Edit::ReplaceNodeText { node, text } = es[i] {
            code_prefix::<H>(doc, start, states, es, i, node);
            if i > 0 {
                assert(Staged::apply::<H>.ensures((states[i-1], es[i-1]), Ok(states[i])));
            }
            code_replacement(states[i].document, node, text);
        }
    }
}
}

verus! {
// Wrapping can change links and allocate containers. Only a code block's
// text may change within the kind of a node that already existed.
pub(crate) open spec fn kept(a: Document, b: Document, k: u64) -> bool {
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    &&& n.contains_key(k)
    &&& match (m[k].kind, n[k].kind) {
        (crate::NodeKind::CodeBlock(x), crate::NodeKind::CodeBlock(y)) => x.language == y.language,
        _ => m[k].kind == n[k].kind,
    }
}

pub(crate) open spec fn preserves_kinds(a: Document, b: Document) -> bool {
    forall|k: u64| #[trigger] a.arena.nodes@.contains_key(k) ==> kept(a, b, k)
}

pub(crate) proof fn compose_kinds(a: Document, b: Document, c: Document)
    requires preserves_kinds(a, b), preserves_kinds(b, c),
    ensures preserves_kinds(a, c),
{
    assert forall|k: u64| #[trigger] a.arena.nodes@.contains_key(k) implies kept(a, c, k) by {
        assert(kept(a, b, k));
        assert(kept(b, c, k));
    }
}

proof fn kinds_prefix<H: EditHandler>(
    doc: Document, start: Staged, states: Seq<Staged>, es: Seq<Edit>, i: int, k: u64,
)
    requires code_batch(doc, es), origin(doc, start), doc.arena.nodes@.contains_key(k),
        staged_prefix(start, es, Staged::apply::<H>, states), 0 <= i < states.len(),
    ensures kept(doc, states[i].document, k),
    decreases i,
{
    if i == 0 {
        assert(start.document.arena.nodes@.contains_key(k));
    } else {
        kinds_prefix::<H>(doc, start, states, es, i-1, k);
        kind_step::<H>(doc, start, states, es, i, k);
    }
}

proof fn kind_step<H: EditHandler>(
    doc: Document, start: Staged, states: Seq<Staged>, es: Seq<Edit>, i: int, k: u64,
)
    requires code_batch(doc, es), origin(doc, start),
        staged_prefix(start, es, Staged::apply::<H>, states), 0 < i < states.len(),
        states[i-1].document.arena.nodes@.contains_key(k),
    ensures kept(states[i-1].document, states[i].document, k),
{
    let a = states[i-1];
    let b = states[i];
    let e = es[i-1];
    let d = b.changes@.skip(a.changes@.len() as int);
    assert(Staged::apply::<H>.ensures((a, e), Ok(b)));
    if let Some((at, _)) = crate::typing::insertion(e) {
        code_prefix::<H>(doc, start, states, es, i-1, at.block);
        assert(typed(a.document, b.document, e, d));
        assert(crate::typing::target(a.document, e, at) == Some(at.block));
    } else if let Edit::Delete(span) = e {
        code_prefix::<H>(doc, start, states, es, i-1, span.anchor.block);
        assert(deleted(a.document, b.document, span, d));
    } else if let Edit::ReplaceNodeText { node, .. } = e {
        code_prefix::<H>(doc, start, states, es, i-1, node);
        assert(crate::trace::write_result(a.document, b.document, e, Some(d)));
    } else {
        assert(only_wrap(e));
        assert(crate::wrapping::retained_kinds(a.document, b.document));
    }
}

pub(crate) open spec fn created(doc: Document, e: Edit, base: int) -> bool {
    let m = doc.arena.nodes@;
    let first = base as u64;
    let second = (base + 1) as u64;
    match e {
        Edit::WrapInQuote(_) => m.contains_key(first) && m[first].kind is BlockQuote,
        Edit::WrapInList { list: crate::ListTarget::Existing(_), .. } =>
            m.contains_key(first) && m[first].kind is ListItem,
        Edit::WrapInList { list: crate::ListTarget::New(k), .. } => {
            &&& m.contains_key(first) && m.contains_key(second)
            &&& m[first].kind == crate::NodeKind::List(crate::kind::List { kind: k, tight: true })
            &&& m[second].kind is ListItem
        },
        _ => true,
    }
}

pub(crate) proof fn retain_created(a: Document, b: Document, e: Edit, base: int)
    requires preserves_kinds(a, b), created(a, e, base),
    ensures created(b, e, base),
{
    let m = a.arena.nodes@;
    if m.contains_key(base as u64) { assert(kept(a, b, base as u64)); }
    if m.contains_key((base+1) as u64) { assert(kept(a, b, (base+1) as u64)); }
}

proof fn created_prefix<H: EditHandler>(
    doc: Document, start: Staged, states: Seq<Staged>, es: Seq<Edit>, i: int, j: int,
)
    requires code_batch(doc, es), origin(doc, start),
        staged_prefix(start, es, Staged::apply::<H>, states), 0 <= j < i < states.len(),
    ensures created(states[i].document, es[j], doc.arena.next_id + budget(es, j)),
    decreases i,
{
    let a = states[i-1];
    let b = states[i];
    assert(Staged::apply::<H>.ensures((a, es[i-1]), Ok(b)));
    if i == j+1 {
        next_after::<H>(doc, start, states, es, j);
    } else {
        created_prefix::<H>(doc, start, states, es, i-1, j);
        assert forall|k: u64| #[trigger] a.document.arena.nodes@.contains_key(k) implies
            kept(a.document, b.document, k) by {
            kind_step::<H>(doc, start, states, es, i, k);
        }
        retain_created(a.document, b.document, es[j], doc.arena.next_id + budget(es, j));
    }
}

pub(crate) open spec fn earlier_list(es: Seq<Edit>, base: int, i: int, id: NodeId) -> bool {
    exists|j: int| j < i && #[trigger] crate::transactions::creates_list(es, base, j, id)
}

pub(crate) open spec fn batch_targets(doc: Document, es: Seq<Edit>) -> bool {
    forall|i: int| 0 <= i < es.len() && only_wrap(#[trigger] es[i]) ==>
        crate::wrapping::eligible(doc, es[i]) || match es[i] {
            Edit::WrapInList { block, list: crate::ListTarget::Existing(id) } =>
                crate::wrapping::eligible(doc, Edit::WrapInQuote(block))
                    && earlier_list(es, doc.arena.next_id as int, i, id),
            _ => false,
        }
}

pub(crate) proof fn staged_target<H: EditHandler>(
    doc: Document, start: Staged, states: Seq<Staged>, es: Seq<Edit>, i: int,
)
    requires code_batch(doc, es), batch_targets(doc, es), origin(doc, start),
        staged_prefix(start, es, Staged::apply::<H>, states), 0 <= i < es.len(),
        i == states.len()-1, only_wrap(es[i]), targets(doc, states.last().document),
    ensures crate::wrapping::eligible(states.last().document, es[i]),
{
    if !crate::wrapping::eligible(doc, es[i]) {
        if let Edit::WrapInList { block, list: crate::ListTarget::Existing(id) } = es[i] {
            let base = doc.arena.next_id as int;
            assert(earlier_list(es, base, i, id));
            let j = choose|j: int| j < i && #[trigger] crate::transactions::creates_list(es, base, j, id);
            created_prefix::<H>(doc, start, states, es, i, j);
            assert(states[i].document.arena.nodes@[id.0].kind is List);
        }
    }
}

proof fn next_after<H: EditHandler>(
    doc: Document, start: Staged, states: Seq<Staged>, es: Seq<Edit>, i: int,
)
    requires code_batch(doc, es), origin(doc, start), staged_prefix(start, es, Staged::apply::<H>, states),
        0 <= i < states.len(),
    ensures states[i].document.arena.next_id == doc.arena.next_id + budget(es, i),
    decreases i,
{
    if i > 0 {
        next_after::<H>(doc, start, states, es, i-1);
        assert(!crate::mutation::node_edit(es[i-1]));
        assert(Staged::apply::<H>.ensures((states[i-1], es[i-1]), Ok(states[i])));
    }
}

pub(crate) open spec fn same_shape(a: Document, b: Document) -> bool {
    a.blocks@ == b.blocks@ && crate::trace::same_tree(a.arena.nodes@, b.arena.nodes@)
}

pub(crate) proof fn compose_shape(a: Document, b: Document, c: Document)
    requires same_shape(a, b), same_shape(b, c),
    ensures same_shape(a, c),
{
    assert forall|k: u64| #[trigger] a.arena.nodes@.contains_key(k) implies {
        let x = a.arena.nodes@[k];
        let z = c.arena.nodes@[k];
        &&& x.id == z.id
        &&& x.parent == z.parent
        &&& x.children@ == z.children@
    } by {
        assert(b.arena.nodes@.contains_key(k));
    }
}

pub(crate) open spec fn allocated(a: Document, b: Document) -> bool {
    &&& a.arena.next_id <= b.arena.next_id
    &&& forall|k: u64| #[trigger] b.arena.nodes@.contains_key(k) ==
        (a.arena.nodes@.contains_key(k) || a.arena.next_id <= k < b.arena.next_id)
}

pub(crate) proof fn compose_allocated(a: Document, b: Document, c: Document)
    requires allocated(a, b), allocated(b, c),
    ensures allocated(a, c),
{
    assert forall|k: u64| #[trigger] c.arena.nodes@.contains_key(k) ==
        (a.arena.nodes@.contains_key(k) || a.arena.next_id <= k < c.arena.next_id) by {
        assert(b.arena.nodes@.contains_key(k) ==
            (a.arena.nodes@.contains_key(k) || a.arena.next_id <= k < b.arena.next_id));
    }
}

pub(crate) type Parents = Map<u64, Option<NodeId>>;

pub(crate) open spec fn parents(doc: Document) -> Parents {
    let m = doc.arena.nodes@;
    Map::new(m.dom(), |k: u64| m[k].parent)
}

pub(crate) open spec fn reparent(p: Parents, e: Edit, base: int) -> Parents {
    let first = NodeId(base as u64);
    let second = NodeId((base+1) as u64);
    match e {
        Edit::WrapInQuote(b) => p.insert(first.0, p[b.0]).insert(b.0, Some(first)),
        Edit::WrapInList { block: b, list: crate::ListTarget::Existing(list) } =>
            p.insert(first.0, Some(list)).insert(b.0, Some(first)),
        Edit::WrapInList { block: b, list: crate::ListTarget::New(_) } =>
            p.insert(first.0, p[b.0]).insert(second.0, Some(first)).insert(b.0, Some(second)),
        _ => p,
    }
}

pub(crate) open spec fn parent_batch(p: Parents, base: int, es: Seq<Edit>, i: int) -> Parents
    decreases i,
{
    if i <= 0 { p } else {
        reparent(parent_batch(p, base, es, i-1), es[i-1], base + budget(es, i-1))
    }
}

proof fn same_parents(a: Document, b: Document)
    requires same_shape(a, b),
    ensures parents(a) == parents(b), crate::order::order(a) == crate::order::order(b),
{
    assert(parents(a) =~= parents(b));
    crate::order::same(a, b);
}

proof fn shape_prefix<H: EditHandler>(
    doc: Document, start: Staged, states: Seq<Staged>, es: Seq<Edit>, i: int,
)
    requires code_batch(doc, es), origin(doc, start), staged_prefix(start, es, Staged::apply::<H>, states),
        0 <= i < states.len(),
    ensures allocated(doc, states[i].document),
        crate::order::order(states[i].document) == crate::order::batch(
            crate::order::order(doc), parents(doc), doc.arena.next_id as int, es, i),
        parents(states[i].document) == parent_batch(parents(doc), doc.arena.next_id as int, es, i),
        budget(es, i) == 0 ==> same_shape(doc, states[i].document),
    decreases i,
{
    if i == 0 {
        assert(crate::tree::same_nodes(doc, start.document));
        same_parents(doc, start.document);
    } else {
        let a = states[i-1];
        let b = states[i];
        let e = es[i-1];

        shape_prefix::<H>(doc, start, states, es, i-1);
        next_after::<H>(doc, start, states, es, i-1);
        assert(!crate::mutation::node_edit(e));
        assert(Staged::apply::<H>.ensures((a, e), Ok(b)));
        if only_wrap(e) {
            compose_allocated(doc, a.document, b.document);
            assert(budget(es, i) > 0);
            return;
        }
        let d = b.changes@.skip(a.changes@.len() as int);
        if let Some((at, _)) = crate::typing::insertion(e) {
            assert(typed(a.document, b.document, e, d));
            let k = crate::typing::target(a.document, e, at).unwrap().0;
            assert(a.document.arena.nodes@.contains_key(k));
        } else if let Edit::Delete(span) = e {
            assert(deleted(a.document, b.document, span, d));
            assert(a.document.arena.nodes@.contains_key(span.anchor.block.0));
        } else {
            assert(crate::trace::write_result(a.document, b.document, e, Some(d)));
        }
        assert(a.document.arena.nodes@.dom() =~= b.document.arena.nodes@.dom());
        assert(same_shape(a.document, b.document));
        same_parents(a.document, b.document);
        compose_allocated(doc, a.document, b.document);
        if budget(es, i) == 0 {
            compose_shape(doc, a.document, b.document);
        }
    }
}

// Locate the edit responsible for an ID allocated during a successful prefix.
pub(crate) proof fn allocation_index(es: Seq<Edit>, i: int, offset: int) -> (j: int)
    requires 0 <= i <= es.len(), 0 <= offset < budget(es, i),
    ensures 0 <= j < i, budget(es, j) <= offset < budget(es, j) + cost(es[j]),
    decreases i,
{
    if offset < budget(es, i-1) {
        allocation_index(es, i-1, offset)
    } else { i-1 }
}

proof fn target_origin<H: EditHandler>(
    doc: Document, start: Staged, states: Seq<Staged>, es: Seq<Edit>, i: int, id: NodeId,
)
    requires code_batch(doc, es), origin(doc, start),
        staged_prefix(start, es, Staged::apply::<H>, states), 0 <= i < states.len(),
        states[i].document.arena.nodes@.contains_key(id.0),
    ensures ({
        let kind = states[i].document.arena.nodes@[id.0].kind;
        let m = doc.arena.nodes@;
        &&& crate::wrap::inline_block(kind) ==> m.contains_key(id.0) && m[id.0].kind == kind
        &&& kind is List ==> (m.contains_key(id.0) && m[id.0].kind is List)
            || earlier_list(es, doc.arena.next_id as int, i, id)
    }),
{
    hide(code_batch);
    hide(origin);
    let base = doc.arena.next_id as int;
    if doc.arena.nodes@.contains_key(id.0) {
        kinds_prefix::<H>(doc, start, states, es, i, id.0);
    } else {
        shape_prefix::<H>(doc, start, states, es, i);
        next_after::<H>(doc, start, states, es, i);
        let j = allocation_index(es, i, id.0 - base);
        created_prefix::<H>(doc, start, states, es, i, j);
        assert(states[i].document.arena.next_id == base + budget(es, i));
        monotone(es, j+1, i);
        assert(budget(es, j+1) == budget(es, j) + cost(es[j]));
        let first = base + budget(es, j);
        if id.0 != first {
            assert(id.0 == first+1 && cost(es[j]) == 2);
            assert(states[i].document.arena.nodes@[id.0].kind is ListItem);
        } else if states[i].document.arena.nodes@[id.0].kind is List {
            assert(crate::transactions::creates_list(es, base, j, id));
            assert(earlier_list(es, base, i, id));
        }
    }
}

proof fn successful_targets<H: EditHandler>(
    doc: Document, start: Staged, states: Seq<Staged>, es: Seq<Edit>,
)
    requires code_batch(doc, es), origin(doc, start),
        staged_prefix(start, es, Staged::apply::<H>, states), states.len() == es.len()+1,
    ensures batch_targets(doc, es),
{
    assert forall|i: int| 0 <= i < es.len() && only_wrap(#[trigger] es[i]) implies
        crate::wrapping::eligible(doc, es[i]) || match es[i] {
            Edit::WrapInList { block, list: crate::ListTarget::Existing(id) } =>
                crate::wrapping::eligible(doc, Edit::WrapInQuote(block))
                    && earlier_list(es, doc.arena.next_id as int, i, id),
            _ => false,
        } by {
        assert(Staged::apply::<H>.ensures((states[i], es[i]), Ok(states[i+1])));
        assert(crate::wrapping::eligible(states[i].document, es[i]));
        match es[i] {
            Edit::WrapInQuote(block) => target_origin::<H>(doc, start, states, es, i, block),
            Edit::WrapInList { block, list } => {
                target_origin::<H>(doc, start, states, es, i, block);
                if let crate::ListTarget::Existing(id) = list {
                    target_origin::<H>(doc, start, states, es, i, id);
                }
            },
            _ => { assert(false); },
        }
    }
}

pub(crate) open spec fn code_result(a: Document, b: Document, es: Seq<Edit>) -> bool {
    batch_targets(a, es)
        && (forall|j: int| 0 <= j < es.len() ==> created(b, #[trigger] es[j], a.arena.next_id + budget(es, j)))
        && crate::order::order(b) == crate::order::batch(
            crate::order::order(a), parents(a), a.arena.next_id as int, es, es.len() as int)
        && parents(b) == parent_batch(parents(a), a.arena.next_id as int, es, es.len() as int)
        && allocated(a, b) && (budget(es, es.len() as int) == 0 ==> same_shape(a, b)) && preserves_kinds(a, b)
        && forall|id: NodeId| #[trigger] code_node(a, id) ==> code_node(b, id)
        && crate::cursor::node_width(b.arena.nodes@[id.0].kind) == code_width(a, es, es.len() as int, id)
}

pub(crate) open spec fn exact_result(a: Document, b: Document, es: Seq<Edit>, log: Seq<Change>) -> bool {
    &&& crate::replacement::committed(a, b, es, log)
    &&& forall|id: NodeId, v: Texts| code_node(a, id) && seed(a, es, v) && #[trigger] tracked(a, id, v)
        ==> tracked(b, id, code_history(v, es, es.len() as int).0)
            && log == code_history(v, es, es.len() as int).1
}

pub(crate) proof fn completed_code<H: EditHandler>(
    doc: Document, start: Staged, states: Seq<Staged>, es: Seq<Edit>,
)
    requires code_batch(doc, es), origin(doc, start),
        staged_prefix(start, es, Staged::apply::<H>, states), states.len() == es.len() + 1,
    ensures code_fits(doc, es), code_result(doc, states.last().document, es),
        exact_result(doc, states.last().document, es, states.last().changes@),
{
    hide(width_from);
    hide(origin);
    hide(typed);
    crate::replacement::commit_staged::<H>(doc, start, states, es);
    shape_prefix::<H>(doc, start, states, es, es.len() as int);
    successful_targets::<H>(doc, start, states, es);
    assert forall|j: int| 0 <= j < es.len() implies
        created(states.last().document, #[trigger] es[j], doc.arena.next_id + budget(es, j)) by {
        created_prefix::<H>(doc, start, states, es, es.len() as int, j);
    }
    assert forall|k: u64| #[trigger] doc.arena.nodes@.contains_key(k) implies
        kept(doc, states.last().document, k) by {
        kinds_prefix::<H>(doc, start, states, es, es.len() as int, k);
    }
    assert forall|id: NodeId, v: Texts| code_node(doc, id) && seed(doc, es, v)
        && #[trigger] tracked(doc, id, v) implies
        tracked(states.last().document, id, code_history(v, es, es.len() as int).0)
        && states.last().changes@ == code_history(v, es, es.len() as int).1 by {
        exact_prefix::<H>(doc, start, states, es, es.len() as int, id, v);
    }
    assert forall|id: NodeId| #[trigger] code_node(doc, id) implies code_node(states.last().document, id)
        && crate::cursor::node_width(states.last().document.arena.nodes@[id.0].kind)
            == code_width(doc, es, es.len() as int, id) by {
        code_prefix::<H>(doc, start, states, es, es.len() as int, id);
    }
    assert forall|i: int| 0 <= i < es.len() implies {
        match crate::typing::insertion(#[trigger] es[i]) {
            Some((at, _)) => at.offset <= code_width(doc, es, i, at.block),
            None => match es[i] {
                Edit::Delete(span) => range_fits(span, code_width(doc, es, i, span.anchor.block)),
                _ => true,
            },
        }
    } by {
        if let Some((at, _)) = crate::typing::insertion(es[i]) {
            code_prefix::<H>(doc, start, states, es, i, at.block);
            assert(Staged::apply::<H>.ensures((states[i], es[i]), Ok(states[i+1])));
            assert(can_type(states[i].document, es[i]));
        } else if let Edit::Delete(span) = es[i] {
            code_prefix::<H>(doc, start, states, es, i, span.anchor.block);
            assert(Staged::apply::<H>.ensures((states[i], es[i]), Ok(states[i+1])));
            assert(offsets_valid(states[i].document, es[i]));
        }
    }
}
}

verus! {
pub(crate) proof fn single_target(doc: Document, es: Seq<Edit>)
    requires sound(doc), code_batch(doc, es), crate::trace::single_replace(es),
    ensures available(doc, es[0]),
{
    if let Edit::ReplaceNodeText { node, text } = es[0] {
        assert(code_width(doc, es, 0, node) <= usize::MAX);
        code_replacement(doc, node, text);
    }
}

// With a selection, the single-write path commits a copy after remapping.
// Node kinds in the copy agree with the original even when storage differs.
pub(crate) proof fn single_widths<E: std::fmt::Debug>(
    a: Document, b: Document, es: Seq<Edit>, result: Result<Vec<Change>, E>,
)
    requires code_batch(a, es), crate::trace::single_replace(es), result.is_ok(),
        exists|copy: Document| sound(copy) && crate::tree::same_nodes(a, copy)
            && copy.blocks@ == a.blocks@ && copy.arena.next_id == a.arena.next_id
            && #[trigger] crate::trace::replaced(copy, b, es[0], result),
    ensures exact_result(a, b, es, result.unwrap()@), code_result(a, b, es), code_fits(a, es), targets(a, b),
        b.arena.next_id == a.arena.next_id, budget(es, es.len() as int) == 0,
{
    let copy = choose|copy: Document| sound(copy) && crate::tree::same_nodes(a, copy)
            && copy.blocks@ == a.blocks@ && copy.arena.next_id == a.arena.next_id
        && #[trigger] crate::trace::replaced(copy, b, es[0], result);
    if let Edit::ReplaceNodeText { node, text } = es[0] {
        reveal_with_fuel(budget, 2);
        reveal_with_fuel(width_from, 2);
        assert(code_node(a, node));
        assert(copy.arena.nodes@.contains_key(node.0));
        crate::replacement::commit_single(a, copy, b, es, result.unwrap()@);
        crate::replacement::code_write(copy, b, node, text, result.unwrap()@);
        assert(same_shape(a, copy));
        compose_shape(a, copy, b);
        same_parents(a, b);
        reveal_with_fuel(parent_batch, 2);
        reveal_with_fuel(crate::order::batch, 2);
        assert forall|k: u64| #[trigger] a.arena.nodes@.contains_key(k) implies kept(a, b, k) by {
            assert(copy.arena.nodes@.contains_key(k));
        }
        assert forall|id: NodeId, v: Texts| code_node(a, id) && seed(a, es, v)
            && #[trigger] tracked(a, id, v) implies
            tracked(b, id, code_history(v, es, 1).0)
            && result.unwrap()@ == code_history(v, es, 1).1 by {
            reveal_with_fuel(code_history, 2);
            assert(copy.arena.nodes@.contains_key(id.0));
            assert(v[node] == crate::plain::content(copy, node));
            assert(seq![] + result.unwrap()@ =~= result.unwrap()@);
        }
        assert forall|id: NodeId| #[trigger] code_node(a, id) implies code_node(b, id)
            && crate::cursor::node_width(b.arena.nodes@[id.0].kind) == code_width(a, es, 1, id) by {
            assert(copy.arena.nodes@.contains_key(id.0));
            reveal_with_fuel(width_from, 2);
            assert(code_width(a, es, 1, id) == if node == id { text@.len() }
                else { crate::cursor::node_width(a.arena.nodes@[id.0].kind) });
        }
    }
}
}

verus! {
// In-place replacement uses the original document itself as the
// pre-write tree in the shared single-write contract.
pub(crate) proof fn direct_write<E: std::fmt::Debug>(
    a: Document, b: Document, es: Seq<Edit>, result: Result<Vec<Change>, E>,
)
    requires sound(a), code_batch(a, es), crate::trace::single_replace(es),
        crate::trace::replaced(a, b, es[0], result),
    ensures result.is_ok(),
        exists|copy: Document| sound(copy) && crate::tree::same_nodes(a, copy)
            && copy.blocks@ == a.blocks@ && copy.arena.next_id == a.arena.next_id
            && #[trigger] crate::trace::replaced(copy, b, es[0], result),
{
    if let Edit::ReplaceNodeText { node, .. } = es[0] {
        assert(code_node(a, node));
        assert(crate::text::field(a.arena.nodes@[node.0].kind).is_some());
    }
    assert(crate::tree::same_nodes(a, a));
}
}
