use crate::{Document, Edit, NodeId, mixed, stage::prefix, tree::Staged, wrap::EditHandler};
use crate::{remap::Change, typing::insertion};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn plain(doc: Document, block: NodeId) -> bool {
    let m = doc.arena.nodes@;
    &&& m.contains_key(block.0)
    &&& m[block.0].kind is CodeBlock || single_text(doc, block)
}

pub(crate) open spec fn single_text(doc: Document, block: NodeId) -> bool {
    let m = doc.arena.nodes@;
    &&& crate::wrap::inline_block(m[block.0].kind)
    &&& m[block.0].children@.len() == 1
    &&& ({
        let id = m[block.0].children@[0].0;
        m.contains_key(id) && (m[id].kind is Text || m[id].kind is Code) && m[id].parent == Some(block)
    })
}

pub(crate) open spec fn leaf(doc: Document, block: NodeId) -> NodeId {
    if mixed::code_node(doc, block) { block } else { doc.arena.nodes@[block.0].children@[0] }
}

pub(crate) open spec fn inline_code(doc: Document, block: NodeId) -> bool {
    doc.arena.nodes@[leaf(doc, block).0].kind is Code
}

pub(crate) open spec fn metadata(a: Document, b: Document, block: NodeId) -> bool {
    let before = a.arena.nodes@[block.0].kind;
    let after = b.arena.nodes@[block.0].kind;
    &&& inline_code(a, block) == inline_code(b, block)
    &&& match (before, after) {
        (crate::NodeKind::CodeBlock(x), crate::NodeKind::CodeBlock(y)) => x.language == y.language,
        _ => before == after,
    }
}

pub(crate) open spec fn content(doc: Document, block: NodeId) -> Seq<char> {
    crate::text::field(doc.arena.nodes@[leaf(doc, block).0].kind).unwrap()@
}

pub(crate) open spec fn batch(doc: Document, es: Seq<Edit>) -> bool {
    forall|i: int| 0 <= i < es.len() ==> match #[trigger] es[i] {
        Edit::InsertText { at, .. } => plain(doc, at.block)
            && (inline_code(doc, at.block) && at.affinity == crate::Affinity::Downstream
                ==> at.offset != expected(doc, at.block, es, i).len()),
        Edit::InsertHardBreak(at) => mixed::code_node(doc, at.block),
        _ => false,
    }
}

// This fold follows only edits to the requested block. Ignore invalid
// offsets here: the first one rejects the batch before it can commit.
pub(crate) open spec fn expected(doc: Document, block: NodeId, es: Seq<Edit>, i: int) -> Seq<char>
{
    splice(content(doc, block), block, es, i)
}

pub(crate) open spec fn splice(initial: Seq<char>, block: NodeId, es: Seq<Edit>, i: int) -> Seq<char>
    decreases i,
{
    if i <= 0 { initial } else {
        let prior = splice(initial, block, es, i-1);
        match insertion(es[i-1]) {
            Some((at, text)) if at.block == block && at.offset <= prior.len() =>
                prior.take(at.offset as int) + text + prior.skip(at.offset as int),
            _ => prior,
        }
    }
}

pub(crate) open spec fn valid(doc: Document, es: Seq<Edit>) -> bool {
    batch(doc, es) && forall|i: int| 0 <= i < es.len() ==> match insertion(#[trigger] es[i]) {
        Some((at, _)) => at.offset <= expected(doc, at.block, es, i).len(),
        _ => false,
    }
}

pub(crate) open spec fn retained(a: Document, b: Document, block: NodeId, es: Seq<Edit>, i: int) -> bool {
    &&& plain(b, block)
    &&& leaf(b, block) == leaf(a, block)
    &&& metadata(a, b, block)
    &&& content(b, block) == expected(a, block, es, i)
}

proof fn follow<H: EditHandler>(
    doc: Document, start: Staged, states: Seq<Staged>, es: Seq<Edit>, i: int, block: NodeId,
)
    requires batch(doc, es), plain(doc, block), mixed::origin(doc, start),
        prefix(start, es, Staged::apply::<H>, states), 0 <= i < states.len(),
    ensures retained(doc, states[i].document, block, es, i),
    decreases i,
{
    if i == 0 {
        assert(start.document.arena.nodes@.contains_key(block.0));
        assert(start.document.arena.nodes@.contains_key(leaf(doc, block).0));
    } else {
        follow::<H>(doc, start, states, es, i-1, block);
        let a = states[i-1];
        let b = states[i];
        let e = es[i-1];
        if let Some((at, text)) = insertion(e) {
            follow::<H>(doc, start, states, es, i-1, at.block);
            assert(Staged::apply::<H>.ensures((a, e), Ok(b)));
            assert(crate::typing::target(a.document, e, at) == Some(leaf(a.document, at.block)));
            assert(mixed::can_type(a.document, e));
            assert(mixed::typed(a.document, b.document, e, b.changes@.skip(a.changes@.len() as int)));
            let s = content(a.document, block);
            if at.block == block {
                assert(at.offset <= s.len());
                assert(expected(doc, block, es, i) == s.take(at.offset as int) + text + s.skip(at.offset as int));
                if text.len() == 0 {
                    assert(expected(doc, block, es, i) =~= s);
                }
            } else {
                assert(leaf(a.document, block) != leaf(a.document, at.block));
                assert(expected(doc, block, es, i) == s);
            }
        }
    }
}

pub(crate) proof fn conditions<H: EditHandler>(doc: Document, es: Seq<Edit>)
    requires batch(doc, es),
    ensures mixed::supported::<H>(doc, es), valid(doc, es) ==> mixed::offsets_ok::<H>(doc, es),
{
    assert forall|start: Staged, states: Seq<Staged>|
        #[trigger] prefix(start, es, Staged::apply::<H>, states) && mixed::origin(doc, start)
        && states.len()-1 < es.len() implies {
            let e = es[states.len()-1];
            &&& mixed::accepts(states.last().document, e)
            &&& valid(doc, es) ==> mixed::offsets_valid(states.last().document, e)
        } by {
        let i = states.len()-1;
        if let Some((at, _)) = insertion(es[i]) {
            follow::<H>(doc, start, states, es, i, at.block);
        }
    }
}

pub(crate) open spec fn sized(es: Seq<Edit>, n: int) -> bool {
    forall|i: int| 0 <= i < n ==> match insertion(#[trigger] es[i]) {
        Some((_, input)) => input.len() <= usize::MAX,
        None => false,
    }
}

// Only a direct leaf of an initially plain block can change its value.
pub(crate) open spec fn frame(doc: Document, after: Document) -> bool {
    &&& mixed::same_shape(doc, after)
    &&& forall|k: u64| #[trigger] doc.arena.nodes@.contains_key(k) ==>
        doc.arena.nodes@[k].kind == after.arena.nodes@[k].kind
        || exists|id: NodeId| plain(doc, id) && #[trigger] leaf(doc, id).0 == k
}

proof fn frame_prefix<H: EditHandler>(
    doc: Document, start: Staged, states: Seq<Staged>, es: Seq<Edit>, n: int,
)
    requires batch(doc, es), mixed::origin(doc, start),
        prefix(start, es, Staged::apply::<H>, states), 0 <= n < states.len(),
    ensures frame(doc, states[n].document),
    decreases n,
{
    let b = states[n];
    if n == 0 {
        assert forall|k: u64| #[trigger] doc.arena.nodes@.contains_key(k) implies
            b.document.arena.nodes@.contains_key(k) && b.document.arena.nodes@[k].kind == doc.arena.nodes@[k].kind by {}
    } else {
        let a = states[n-1];
        let e = es[n-1];
        frame_prefix::<H>(doc, start, states, es, n-1);
        if let Some((at, _)) = insertion(e) {
            follow::<H>(doc, start, states, es, n-1, at.block);
            assert(Staged::apply::<H>.ensures((a, e), Ok(b)));
            assert(crate::typing::target(a.document, e, at) == Some(leaf(doc, at.block)));
            assert(mixed::can_type(a.document, e));
            assert(mixed::typed(a.document, b.document, e, b.changes@.skip(a.changes@.len() as int)));
            assert(a.document.arena.nodes@.contains_key(leaf(doc, at.block).0));
            assert(a.document.arena.nodes@.dom() =~= b.document.arena.nodes@.dom());
            assert(mixed::same_shape(a.document, b.document));
            mixed::compose_shape(doc, a.document, b.document);
            assert forall|k: u64| #[trigger] doc.arena.nodes@.contains_key(k) implies
                doc.arena.nodes@[k].kind == b.document.arena.nodes@[k].kind
                || exists|id: NodeId| plain(doc, id) && #[trigger] leaf(doc, id).0 == k by {
                if k == leaf(doc, at.block).0 {
                    assert(plain(doc, at.block));
                }
            }
        }
    }
}

pub(crate) open spec fn result(doc: Document, after: Document, es: Seq<Edit>) -> bool {
    frame(doc, after) && valid(doc, es) && sized(es, es.len() as int) && forall|block: NodeId| #[trigger] plain(doc, block)
        ==> retained(doc, after, block, es, es.len() as int)
}

// Predict the ordered cursor records directly from the requested edits.
pub(crate) open spec fn log(es: Seq<Edit>, n: int) -> Seq<Change>
    decreases n,
{
    if n <= 0 { seq![] } else {
        let prior = log(es, n-1);
        match es[n-1] {
            Edit::InsertText { at, text } if text@.len() > 0 =>
                prior.push(Change::Insert {
                    block: at.block, offset: at.offset, len: text@.len() as usize,
                }),
            Edit::InsertHardBreak(at) =>
                prior.push(Change::Insert { block: at.block, offset: at.offset, len: 1 }),
            _ => prior,
        }
    }
}

proof fn logged<H: EditHandler>(
    doc: Document, start: Staged, states: Seq<Staged>, es: Seq<Edit>, n: int,
)
    requires batch(doc, es), mixed::origin(doc, start),
        prefix(start, es, Staged::apply::<H>, states), 0 <= n < states.len(),
    ensures states[n].changes@ == log(es, n), sized(es, n),
    decreases n,
{
    if n == 0 {
        assert(start.changes@ =~= Seq::<Change>::empty());
    } else {
        let i = n-1;
        logged::<H>(doc, start, states, es, i);
        let a = states[i];
        let b = states[n];
        let e = es[i];
        let delta = b.changes@.skip(a.changes@.len() as int);
        assert(Staged::apply::<H>.ensures((a, e), Ok(b)));
        if let Some((at, input)) = insertion(e) {
            assert(mixed::can_type(a.document, e));
            assert(mixed::typed(a.document, b.document, e, delta));
            assert(input.len() <= usize::MAX);
            assert(b.changes@ == a.changes@ + delta);
            if input.len() == 0 {
                assert(b.changes@ =~= a.changes@);
            } else {
                assert(b.changes@ =~= a.changes@.push(Change::Insert {
                    block: at.block, offset: at.offset, len: input.len() as usize,
                }));
            }
        }
    }
}

pub(crate) proof fn completed<H: EditHandler>(
    doc: Document, start: Staged, states: Seq<Staged>, es: Seq<Edit>,
)
    requires batch(doc, es), mixed::origin(doc, start),
        prefix(start, es, Staged::apply::<H>, states), states.len() == es.len()+1,
    ensures result(doc, states.last().document, es),
        states.last().changes@ == log(es, es.len() as int),
{
    hide(frame);
    hide(mixed::created);
    hide(mixed::typed);
    hide(mixed::deleted);
    hide(mixed::origin);
    frame_prefix::<H>(doc, start, states, es, es.len() as int);
    logged::<H>(doc, start, states, es, es.len() as int);
    assert forall|block: NodeId| #[trigger] plain(doc, block) implies
        retained(doc, states.last().document, block, es, es.len() as int) by {
        follow::<H>(doc, start, states, es, es.len() as int, block);
    }
    assert forall|i: int| 0 <= i < es.len() implies match insertion(#[trigger] es[i]) {
        Some((at, _)) => at.offset <= expected(doc, at.block, es, i).len(),
        _ => false,
    } by {
        if let Some((at, _)) = insertion(es[i]) {
            follow::<H>(doc, start, states, es, i, at.block);
            assert(Staged::apply::<H>.ensures((states[i], es[i]), Ok(states[i+1])));
            assert(mixed::can_type(states[i].document, es[i]));
        }
    }
}
}
