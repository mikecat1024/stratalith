use super::{id::NodeId, node::Node, store::Store};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn detached<K>(m: Map<u64, Node<K>>, root: NodeId) -> bool {
    &&& m.contains_key(root.0)
    &&& forall|k: u64| m.contains_key(k) && k != root.0 && #[trigger] m[k].parent.is_some() ==> m.contains_key(m[k].parent.unwrap().0)
    &&& forall|p: u64| m.contains_key(p) ==> #[trigger] m[p].children@.no_duplicates()
    &&& forall|p: u64, c: NodeId| m.contains_key(p) ==>
        (#[trigger] m[p].children@.contains(c) ==
            (c != root && m.contains_key(c.0) && m[c.0].parent == Some(NodeId(p))))
}

pub(super) open spec fn cut<K>(
    m: Map<u64, Node<K>>, n: Map<u64, Node<K>>, root: NodeId, stack: Seq<NodeId>,
) -> bool {
    &&& n.submap_of(m)
    &&& stack.no_duplicates()
    &&& forall|c: NodeId| #[trigger] stack.contains(c) ==
        (n.contains_key(c.0) && (c == root ||
            (m[c.0].parent.is_some() && !n.contains_key(m[c.0].parent.unwrap().0))))
    &&& forall|k: u64| m.contains_key(k) && !#[trigger] n.contains_key(k) && k != root.0 ==>
        m[k].parent.is_some() && !n.contains_key(m[k].parent.unwrap().0)
}

proof fn start<K>(m: Map<u64, Node<K>>, root: NodeId)
    requires detached(m, root),
    ensures cut(m, m, root, seq![root]),
{
    assert forall|c: NodeId| #[trigger] seq![root].contains(c) ==
        (m.contains_key(c.0) && (c == root ||
            (m[c.0].parent.is_some() && !m.contains_key(m[c.0].parent.unwrap().0)))) by {
        assert(seq![root][0] == root);
        if m.contains_key(c.0) && c != root && m[c.0].parent.is_some() {
            assert(m.contains_key(m[c.0].parent.unwrap().0));
        }
        if seq![root].contains(c) { assert(c == root); }
    }
}

proof fn advance<K>(
    m: Map<u64, Node<K>>, n: Map<u64, Node<K>>, root: NodeId, stack: Seq<NodeId>,
)
    requires detached(m, root), cut(m, n, root, stack), stack.len() > 0,
    ensures cut(m, n.remove(stack.last().0), root,
        stack.drop_last() + n[stack.last().0].children@),
{
    let x = stack.last();
    assert(stack.contains(x));
    assert(n.contains_key(x.0));
    assert(m[x.0] == n[x.0]);
    let rest = stack.drop_last();
    let kids = n[x.0].children@;
    let next = rest + kids;
    let after = n.remove(x.0);
    assert forall|c: NodeId| #[trigger] next.contains(c) ==
        (after.contains_key(c.0) && (c == root ||
            (m[c.0].parent.is_some() && !after.contains_key(m[c.0].parent.unwrap().0)))) by {
        assert(stack.contains(c) == (n.contains_key(c.0) && (c == root ||
            (m[c.0].parent.is_some() && !n.contains_key(m[c.0].parent.unwrap().0)))));
        assert(m[x.0].children@.contains(c) == (c != root && m.contains_key(c.0) && m[c.0].parent == Some(x)));
        assert(rest.contains(c) == (stack.contains(c) && c != x)) by {
            if stack.contains(c) && c != x {
                let i = choose|i: int| 0 <= i < stack.len() && stack[i] == c;
                assert(rest[i] == c);
            }
            if rest.contains(c) {
                let i = choose|i: int| 0 <= i < rest.len() && rest[i] == c;
                assert(stack[i] == c);
            }
        }
        vstd::seq_lib::lemma_seq_concat_contains_all_elements(rest, kids, c);
    }
    assert forall|i: int, j: int| 0 <= i < j < next.len()
        implies #[trigger] next[i] != #[trigger] next[j] by {
        if j < rest.len() {
            assert(next[i] == stack[i] && next[j] == stack[j]);
        } else if i >= rest.len() {
            assert(m[x.0].children@.no_duplicates());
            assert(next[i] == kids[i-rest.len()] && next[j] == kids[j-rest.len()]);
        } else {
            assert(stack.contains(next[i])) by { assert(next[i] == stack[i]); }
            assert(m[x.0].children@.contains(next[j])) by { assert(next[j] == kids[j-rest.len()]); }
        }
    }
}
}

impl<K> Store<Node<K>> {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).indexed(), detached(old(self).nodes@, root),
        ensures final(self).indexed(), final(self).next_id == old(self).next_id,
            cut(old(self).nodes@, final(self).nodes@, root, Seq::empty()),
    ))]
    pub(super) fn prune(&mut self, root: NodeId) {
        let mut stack = Vec::new();
        stack.push(root);
        #[cfg(verus_keep_ghost)]
        proof! { start(self.nodes@, root); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.indexed(), self.next_id == old(self).next_id,
                detached(old(self).nodes@, root),
                cut(old(self).nodes@, self.nodes@, root, stack@),
            decreases self.nodes@.len(),
        ))]
        while !stack.is_empty() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(stack@.contains(stack@.last()));
                advance(old(self).nodes@, self.nodes@, root, stack@);
            }
            let id = stack.pop().unwrap();
            let mut node = self.remove(id).expect("linked nodes exist in the arena");
            stack.append(&mut node.children);
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(stack@ =~= Seq::empty()); }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn unlinked(a: Seq<NodeId>, b: Seq<NodeId>, id: NodeId) -> bool {
    &&& exists|i: int| 0 <= i < a.len() && a[i] == id && b == #[trigger] a.remove(i)
    &&& b.no_duplicates()
    &&& forall|x: NodeId| #[trigger] b.contains(x) == (a.contains(x) && x != id)
}

pub(super) proof fn erase(a: Seq<NodeId>, i: int)
    requires a.no_duplicates(), 0 <= i < a.len(),
    ensures unlinked(a, a.remove(i), a[i]),
{
    let b = a.remove(i);
    a.remove_ensures(i);
    assert forall|j: int, k: int| 0 <= j < k < b.len()
        implies #[trigger] b[j] != #[trigger] b[k] by {
        assert(b[j] == a[if j < i { j } else { j + 1 }]);
        assert(b[k] == a[if k < i { k } else { k + 1 }]);
    }
    assert forall|x: NodeId| #[trigger] b.contains(x) == (a.contains(x) && x != a[i]) by {
        if b.contains(x) {
            let j = choose|j: int| 0 <= j < b.len() && b[j] == x;
            assert(a[if j < i { j } else { j + 1 }] == x);
        }
        if a.contains(x) && x != a[i] {
            let j = choose|j: int| 0 <= j < a.len() && a[j] == x;
            assert(b[if j < i { j } else { j - 1 }] == x);
        }
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires old(siblings)@.contains(id), old(siblings)@.no_duplicates(),
    ensures unlinked(old(siblings)@, final(siblings)@, id),
))]
fn unlink(siblings: &mut Vec<NodeId>, id: NodeId) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            siblings@ == old(siblings)@, i <= siblings.len(),
            siblings@.no_duplicates(), siblings@.contains(id),
            forall|j: int| 0 <= j < i ==> #[trigger] siblings@[j] != id,
        decreases siblings.len() - i,
    ))]
    while i < siblings.len() {
        if siblings[i] == id {
            #[cfg(verus_keep_ghost)]
            proof! { erase(siblings@, i as int); }
            siblings.remove(i);
            return;
        }
        i += 1;
    }
}

impl<K> Store<Node<K>> {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).indexed(), old(self).nodes@.contains_key(root.0),
            parent == old(self).nodes@[root.0].parent,
            match parent {
                None => old(roots)@.no_duplicates() && old(roots)@.contains(root),
                Some(p) => old(self).nodes@.contains_key(p.0)
                    && old(self).nodes@[p.0].children@.no_duplicates()
                    && old(self).nodes@[p.0].children@.contains(root),
            },
        ensures
            final(self).indexed(), final(self).next_id == old(self).next_id,
            ({
                let m = old(self).nodes@;
                let n = final(self).nodes@;
                match m[root.0].parent {
                    None => n == m && unlinked(old(roots)@, final(roots)@, root),
                    Some(p) => {
                        &&& final(roots)@ == old(roots)@
                        &&& n == m.insert(p.0, n[p.0])
                        &&& n[p.0].parent == m[p.0].parent
                        &&& n[p.0].kind == m[p.0].kind
                        &&& unlinked(m[p.0].children@, n[p.0].children@, root)
                    },
                }
            }),
    ))]
    pub(super) fn detach(
        &mut self,
        roots: &mut Vec<NodeId>,
        root: NodeId,
        parent: Option<NodeId>,
    ) {
        match parent {
            Some(p) => unlink(&mut self.get_mut(p).expect("parent exists").children, root),
            None => unlink(roots, root),
        }
    }
}

#[cfg(verus_keep_ghost)]
use crate::forest::{children, edge, forest, roots_match, subtree_cut};

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        old(arena).indexed(), exists|d: Map<u64, nat>| #[trigger] forest(old(arena).nodes@, d),
        roots_match(old(arena).nodes@, old(roots)@),
    ensures
        r == old(arena).nodes@.contains_key(root.0),
        final(arena).indexed(), final(arena).next_id == old(arena).next_id,
        !r ==> final(arena).nodes@ == old(arena).nodes@ && final(roots)@ == old(roots)@,
        r ==> subtree_cut(old(arena).nodes@, final(arena).nodes@, root),
        r ==> if old(arena).nodes@[root.0].parent.is_none() {
            unlinked(old(roots)@, final(roots)@, root)
        } else { final(roots)@ == old(roots)@ },
        forall|k: u64| #[trigger] final(arena).nodes@.contains_key(k) ==>
            old(arena).nodes@.contains_key(k)
            && final(arena).nodes@[k].parent == old(arena).nodes@[k].parent
            && final(arena).nodes@[k].kind == old(arena).nodes@[k].kind,
        r ==> forall|p: NodeId| #[trigger] final(arena).nodes@.contains_key(p.0)
            && old(arena).nodes@[root.0].parent == Some(p) ==>
            final(arena).nodes@[p.0].kind == old(arena).nodes@[p.0].kind
            && unlinked(old(arena).nodes@[p.0].children@, final(arena).nodes@[p.0].children@, root),
        roots_match(final(arena).nodes@, final(roots)@),
        exists|d: Map<u64, nat>| #[trigger] forest(final(arena).nodes@, d),
))]
pub(super) fn remove_subtree<K>(
    arena: &mut Store<Node<K>>,
    roots: &mut Vec<NodeId>,
    root: NodeId,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m = arena.nodes@;
        let ghost prior = roots@;
        let ghost depth = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    }
    let Some(node) = arena.get(root) else {
        return false;
    };
    let parent = node.parent;
    #[cfg(verus_keep_ghost)]
    proof! {
        if let Some(p) = m[root.0].parent {
            assert(edge(m, p.0, root, depth));
            assert(children(m, p.0).no_duplicates());
        }
    }
    arena.detach(roots, root, parent);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost a = arena.nodes@; }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(a.dom() =~= m.dom());
        assert forall|k: u64| a.contains_key(k) implies #[trigger] a[k].parent == m[k].parent by {}
        assert forall|k: u64| a.contains_key(k) && k != root.0 && #[trigger] a[k].parent.is_some()
            implies a.contains_key(a[k].parent.unwrap().0) by {
            assert(edge(m, a[k].parent.unwrap().0, NodeId(k), depth));
        }
        assert forall|p: u64| a.contains_key(p) implies #[trigger] a[p].children@.no_duplicates() by {
            assert(children(m, p).no_duplicates());
        }
        assert forall|p: u64, c: NodeId| a.contains_key(p) implies
            (#[trigger] a[p].children@.contains(c) ==
                (c != root && a.contains_key(c.0) && a[c.0].parent == Some(NodeId(p)))) by {
            assert(edge(m, p, c, depth));
        }
        assert(detached(a, root));
    }
    arena.prune(root);
    #[cfg(verus_keep_ghost)]
    proof! {
        let n = arena.nodes@;
        let d = depth.restrict(n.dom());
        assert(n.dom().subset_of(m.dom()));
        assert forall|k: u64| #[trigger] n.contains_key(k) implies m.contains_key(k) && n[k].parent == m[k].parent by { assert(n[k] == a[k]); }
        assert(d.dom() =~= n.dom());
        assert forall|k: u64| m.contains_key(k) implies (!#[trigger] n.contains_key(k) ==
            (k == root.0 || (m[k].parent.is_some() && !n.contains_key(m[k].parent.unwrap().0)))) by {
            assert(!Seq::<NodeId>::empty().contains(NodeId(k)));
        }
        assert forall|p: u64| #[trigger] children(n, p).no_duplicates() by {
            if n.contains_key(p) { assert(a[p].children@.no_duplicates()); }
        }
        assert forall|p: u64, c: NodeId| #[trigger] edge(n, p, c, d) by {
            assert(edge(m, p, c, depth));
            if n.contains_key(c.0) {
                assert(c != root);
                assert(m.contains_key(c.0) && n[c.0].parent == m[c.0].parent);
                if n[c.0].parent == Some(NodeId(p)) {
                    assert(n.contains_key(p));
                }
            }
            if n.contains_key(p) {
                assert(children(n, p) == a[p].children@);
                assert(a[p].children@.contains(c) ==
                    (c != root && a.contains_key(c.0) && a[c.0].parent == Some(NodeId(p))));
                if children(n, p).contains(c) {
                    assert(m.contains_key(c.0) && m[c.0].parent == Some(NodeId(p)));
                    assert(n.contains_key(c.0));
                    assert(depth[p] < depth[c.0]);
                }
            }
        }
        assert forall|c: NodeId| #[trigger] roots@.contains(c) ==
            (n.contains_key(c.0) && n[c.0].parent.is_none()) by {
            assert(prior.contains(c) == (m.contains_key(c.0) && m[c.0].parent.is_none()));
            if m.contains_key(c.0) && m[c.0].parent.is_none() {
                assert(n.contains_key(c.0) == (c != root));
            }
            if n.contains_key(c.0) { assert(n[c.0].parent == m[c.0].parent); }
            if m[root.0].parent.is_none() { assert(roots@.contains(c) == (prior.contains(c) && c != root)); }
        }
        assert(forest(n, d));
    }
    true
}
