use crate::{
    Document, NodeId, TextBlockPosition, ancestor::{is_block, nearest},
    cursor::{atomic, lookup, node_width, pending_width, subtree_width}, forest::forest,
    resolve_choice::{self, Point, Site, accepts, selected}, resolve_lookup::{self, Tree, remaining},
    resolve_path, traversal::{self, advance, frontier}, wrap::sound,
};
use vstd::prelude::*;

verus! {
// Project the ordered tree onto the sites the host can address. A site
// records an ID, its start within the block and its scalar width.
pub(crate) open spec fn sites(m: Tree, pending: Seq<NodeId>, fuel: nat, base: nat) -> Seq<Site>
    decreases fuel,
{
    if pending.len() == 0 || fuel == 0 { seq![] } else {
        let id = pending.last();
        let k = m[id.0].kind;
        let w = node_width(k);
        let tail = sites(m, advance(m, pending, !atomic(k)), (fuel - 1) as nat, base+w);
        if atomic(k) { seq![(id,base,w)] + tail } else { tail }
    }
}
}

verus! {
pub(crate) open spec fn projection(doc: Document, root: NodeId) -> Seq<Site> {
    let m = doc.arena.nodes@;
    sites(m, seq![root], m.dom().len(), 0)
}

pub(crate) open spec fn inverse(m: Tree, root: NodeId, pos: nat, q: Point) -> bool {
    let (id, local) = q;
    &&& m.contains_key(id.0)
    &&& local <= node_width(m[id.0].kind)
    &&& local <= pos
    &&& lookup(m, root, Some(id)) == Some((pos - local) as nat)
    &&& forall|d: Map<u64, nat>| #[trigger] forest(m,d) ==> nearest(m,d,id) == Some(root)
}

pub(crate) open spec fn correct(doc: Document, p: TextBlockPosition, q: Point) -> bool {
    &&& selected(p, projection(doc, p.block), (p.block,0), q)
    &&& inverse(doc.arena.nodes@, p.block, p.offset as nat, q)
    &&& crate::wrapping::in_bounds(doc,p)
}

pub(crate) open spec fn ready(doc: Document, root: NodeId) -> bool {
    let m = doc.arena.nodes@;
    &&& sound(doc)
    &&& m.contains_key(root.0)
    &&& is_block(m[root.0].kind)
    &&& subtree_width(m, root) <= usize::MAX
}

pub(crate) open spec fn fuel(m: Tree, seen: Seq<NodeId>) -> nat {
    (m.dom().len() - seen.len()) as nat
}

// The previously visited sites cannot match. A solution on the remaining
// sites with the current fallback therefore solves the original query.
pub(crate) open spec fn scanning(
    doc: Document, p: TextBlockPosition, d: Map<u64,nat>, seen: Seq<NodeId>,
    stack: Seq<NodeId>, base: nat, last: Point,
) -> bool {
    let m = doc.arena.nodes@;
    let root = p.block;
    let n = fuel(m,seen);
    &&& ready(doc, root) && forest(m,d)
    &&& frontier(m,d,root,seen,stack) && resolve_path::belongs(doc,root,stack)
    &&& remaining(m,root,seen,stack,base)
    &&& base <= p.offset
    &&& base + pending_width(m,stack,n) == subtree_width(m,root)
    &&& inverse(m,root,base,last)
    &&& forall|q: Point| #[trigger] selected(p,sites(m,stack,n,base),last,q)
        ==> selected(p,projection(doc,root),(root,0),q)
}

pub(crate) proof fn start(doc: Document, p: TextBlockPosition, d: Map<u64,nat>)
    requires ready(doc,p.block), forest(doc.arena.nodes@,d),
    ensures scanning(doc,p,d,seq![],seq![p.block],0,(p.block,0)),
{
    let m = doc.arena.nodes@;
    resolve_path::start(doc,p.block);
    resolve_lookup::start(m,p.block);
    resolve_lookup::origin(m,p.block);
    assert forall|x: NodeId| #[trigger] seq![p.block].contains(x) implies x == p.block by {}
    assert forall|e: Map<u64,nat>| #[trigger] forest(m,e) implies nearest(m,e,p.block) == Some(p.block) by {}
}

pub(crate) proof fn current(
    doc: Document, p: TextBlockPosition, d: Map<u64,nat>, seen: Seq<NodeId>,
    stack: Seq<NodeId>, base: nat, last: Point,
)
    requires scanning(doc,p,d,seen,stack,base,last), stack.len()>0,
    ensures ({
        let m = doc.arena.nodes@;
        let id = stack.last();
        let w = node_width(m[id.0].kind);
        &&& m.contains_key(id.0)
        &&& seen.len() < m.dom().len()
        &&& base + w <= subtree_width(m,p.block) <= usize::MAX
        &&& lookup(m,p.block,Some(id)) == Some(base)
        &&& forall|e: Map<u64,nat>| #[trigger] forest(m,e) ==> nearest(m,e,id)==Some(p.block)
    }),
{
    let m = doc.arena.nodes@;
    traversal::frontier_bound(m,d,p.block,seen,stack);
    assert(stack.contains(stack.last()));
    resolve_lookup::step(m,p.block,seen,stack,base);
}

pub(crate) proof fn found(
    doc: Document, p: TextBlockPosition, d: Map<u64,nat>, seen: Seq<NodeId>,
    stack: Seq<NodeId>, base: nat, last: Point, local: nat,
)
    requires scanning(doc,p,d,seen,stack,base,last), stack.len()>0,
        atomic(doc.arena.nodes@[stack.last().0].kind),
        accepts(p,(stack.last(), base, node_width(doc.arena.nodes@[stack.last().0].kind))),
        base + local == p.offset,
    ensures correct(doc,p,(stack.last(),local)),
{
    let m = doc.arena.nodes@;
    let id = stack.last();
    let w = node_width(m[id.0].kind);
    let n = fuel(m,seen);
    current(doc,p,d,seen,stack,base,last);
    let tail = sites(m,advance(m,stack,false),(n-1) as nat,base+w);
    resolve_choice::hit(p,(id,base,w),tail,last);
    assert(selected(p,sites(m,stack,n,base),last,(id,local)));
}

pub(crate) proof fn skip(
    doc: Document, p: TextBlockPosition, d: Map<u64,nat>, seen: Seq<NodeId>,
    stack: Seq<NodeId>, base: nat, last: Point,
)
    requires scanning(doc,p,d,seen,stack,base,last), stack.len()>0,
        atomic(doc.arena.nodes@[stack.last().0].kind) ==>
            !accepts(p,(stack.last(),base,node_width(doc.arena.nodes@[stack.last().0].kind))),
    ensures ({
        let m = doc.arena.nodes@;
        let id = stack.last();
        let k = m[id.0].kind;
        let w = node_width(k);
        scanning(doc,p,d,seen.push(id),advance(m,stack,!atomic(k)),base+w,
            if atomic(k) { (id,w) } else { last })
    }),
{
    let m = doc.arena.nodes@;
    let id = stack.last();
    let k = m[id.0].kind;
    let w = node_width(k);
    let next = advance(m,stack,!atomic(k));
    let n = fuel(m,seen);
    current(doc,p,d,seen,stack,base,last);
    traversal::preserve(m,d,p.block,seen,stack,!atomic(k));
    resolve_path::advance(doc,p.block,stack);
    assert(stack.contains(id));
    resolve_lookup::step(m,p.block,seen,stack,base);
    let tail = sites(m,next,(n-1) as nat,base+w);
    assert(fuel(m,seen.push(id)) == n-1);
    if atomic(k) {
        assert forall|q: Point| #[trigger] selected(p,tail,(id,w),q)
            implies selected(p,projection(doc,p.block),(p.block,0),q) by {
            resolve_choice::miss(p,(id,base,w),tail,last,q);
            assert(selected(p,sites(m,stack,n,base),last,q));
        }
    } else {
        assert(w == 0);
        assert(sites(m,stack,n,base) == tail);
    }
}

pub(crate) proof fn finish(
    doc: Document, p: TextBlockPosition, d: Map<u64,nat>, seen: Seq<NodeId>,
    stack: Seq<NodeId>, base: nat, last: Point,
)
    requires scanning(doc,p,d,seen,stack,base,last), stack.len()==0,
    ensures base == subtree_width(doc.arena.nodes@,p.block), base <= p.offset,
        base == p.offset ==> correct(doc,p,last),
{
    let m = doc.arena.nodes@;
    resolve_choice::empty(p,last);
    assert(selected(p,sites(m,stack,fuel(m,seen),base),last,last));
}
}
