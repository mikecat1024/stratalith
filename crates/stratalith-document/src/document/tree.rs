use super::{NodeArena, NodeId};

/// Inspect `Node::kind()` to decide how to render its children.
/// For example, a strong inline wraps its children in bold formatting.
pub type Node = super::node::Node<crate::NodeKind>;

/// The block and inline tree shared by editor commands, renderers, and serializers.
///
/// For nested output such as HTML, follow [`Self::blocks()`] and `Node::children()`
/// to preserve containment. For a search such as collecting every heading,
/// [`Self::walk`] visits the entire tree in reading order, parent before child.
///
/// ```
/// use stratalith_document::builder::{document, paragraph, strong, text};
///
/// let (mut bold, mut content) = (None, None);
///
/// let doc = document([paragraph([
///     strong([text("Hello").capture(&mut content)]).capture(&mut bold),
/// ])]).unwrap();
///
/// assert_eq!(doc.node(bold.unwrap()).unwrap().children(), &[content.unwrap()]);
/// assert_eq!(doc.walk().count(), 3);
/// ```
///
/// Parent-child relationships cannot be changed through a borrowed node:
///
/// ```compile_fail
/// use stratalith_document::builder::{document, paragraph};
/// let doc = document([paragraph([])]).unwrap();
/// let id = doc.blocks()[0];
/// doc.node(id).unwrap().children.push(id);
/// ```
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Clone)]
pub struct Document {
    pub(super) blocks: Vec<NodeId>,
    pub(super) arena: NodeArena,
}

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
impl Node {
    pub open(crate) spec fn spec_id(&self) -> NodeId { self.id }
    pub open(crate) spec fn spec_parent(&self) -> Option<NodeId> { self.parent }
    pub open(crate) spec fn spec_kind(&self) -> crate::NodeKind { self.kind }
    pub open(crate) spec fn spec_children(&self) -> Seq<NodeId> { self.children@ }
}
}

impl Node {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.spec_id()))]
    pub fn id(&self) -> NodeId {
        self.id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.spec_parent()))]
    pub fn parent(&self) -> Option<NodeId> {
        self.parent
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures *r == self.spec_kind()))]
    pub fn kind(&self) -> &crate::NodeKind {
        &self.kind
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == self.spec_children()))]
    pub fn children(&self) -> &[NodeId] {
        self.children.as_slice()
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.blocks@.len() == 0, r.arena.indexed(), r.arena.next_id == 0,
        r.arena.nodes@ == Map::empty(),
        crate::forest::forest(r.arena.nodes@, Map::empty()),
        crate::forest::roots_match(r.arena.nodes@, r.blocks@),
        crate::placement_invariant::valid(r.arena.nodes@),
))]
pub(crate) fn empty() -> Document {
    Document {
        blocks: Vec::new(),
        arena: super::store::empty(),
    }
}

#[cfg(verus_keep_ghost)]
use crate::{forest::{children, edge, forest, roots_match}, wrap::sound, wrapping};

#[cfg(verus_keep_ghost)]
verus! {
impl Document {
    pub open(crate) spec fn spec_blocks(&self) -> Seq<NodeId> { self.blocks@ }

    pub open(crate) spec fn can_lookup(&self) -> bool {
        self.arena.indexed()
    }

    pub open(crate) spec fn lookup(&self, id: NodeId, r: Option<&Node>) -> bool {
        let nodes = self.arena.nodes@;
        &&& r.is_some() == nodes.contains_key(id.0)
        &&& r matches Some(node) ==> *node == nodes[id.0] && node.id == id
    }
}

pub(crate) open spec fn same_nodes(a: Document, b: Document) -> bool {
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    &&& m.dom() == n.dom()
    &&& forall|k: u64| #[trigger] n.contains_key(k) ==> {
        &&& n[k].id == m[k].id
        &&& n[k].parent == m[k].parent
        &&& n[k].kind == m[k].kind
        &&& n[k].children@ == m[k].children@
    }
}

pub(crate) proof fn copy_structure(a: Document, b: Document)
    requires sound(a), b.arena.indexed(), same_nodes(a, b), a.blocks@ == b.blocks@,
    ensures sound(b), wrapping::unchanged(a.arena.nodes@, b.arena.nodes@),
{
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    assert forall|p: u64| #[trigger] children(n, p) == children(m, p) by {
        if m.contains_key(p) { assert(n.contains_key(p)); }
    }
    assert forall|p: u64, c: NodeId| #[trigger] edge(n, p, c, d) by {
        assert(edge(m, p, c, d));
        if m.contains_key(c.0) { assert(n.contains_key(c.0)); }
    }
    assert(forest(n, d));
    assert forall|id: NodeId| #[trigger] b.blocks@.contains(id) ==
        (n.contains_key(id.0) && n[id.0].parent.is_none()) by {
        assert(a.blocks@.contains(id) == (m.contains_key(id.0) && m[id.0].parent.is_none()));
    }
    assert(roots_match(n, b.blocks@));
    crate::placement_invariant::after_removal(m, n, d);
    assert forall|k: u64| #[trigger] m.contains_key(k) && wrapping::content(m[k].kind) implies
        n.contains_key(k) && n[k].kind == m[k].kind && n[k].children@ == m[k].children@ by {
        assert(n.contains_key(k));
    }
}
}

impl Document {
    /// IDs of top-level blocks in document order.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == self.spec_blocks()))]
    pub fn blocks(&self) -> &[NodeId] {
        self.blocks.as_slice()
    }

    /// Looks up a live node in this document. Deleted IDs return None.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.can_lookup(),
        ensures self.lookup(id, r),
    ))]
    pub fn node(&self, id: NodeId) -> Option<&Node> {
        self.arena.get(id)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires sound(*self),
        ensures sound(r), r.blocks@ == self.blocks@, same_nodes(*self, r),
            wrapping::unchanged(self.arena.nodes@, r.arena.nodes@),
            r.arena.next_id == self.arena.next_id,
            forall|p: crate::TextBlockPosition| #[trigger] wrapping::in_bounds(*self, p)
                ==> wrapping::in_bounds(r, p),
    ))]
    pub(crate) fn staged_copy(&self) -> Self {
        let copy = self.clone();
        #[cfg(verus_keep_ghost)]
        proof! {
            let m = self.arena.nodes@;
            let n = copy.arena.nodes@;
            assert(vstd::pervasive::obeys_clone_eq::<u64>());
            assert(n.dom() == m.dom());
            assert forall|k: u64| #[trigger] n.contains_key(k) implies {
                &&& n[k].id == m[k].id
                &&& n[k].parent == m[k].parent
                &&& n[k].kind == m[k].kind
                &&& n[k].children@ == m[k].children@
            } by {
                assert(cloned(m[k], n[k]));
            }
            copy_structure(*self, copy);
            wrapping::preserve_positions(*self, copy);
        }
        copy
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) struct Staged {
    pub(crate) document: Document,
    pub(crate) changes: Vec<crate::remap::Change>,
    pub(crate) removed_blocks: super::removals::Pending,
}

impl Document {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires sound(*self),
        ensures
            sound(r.document), same_nodes(*self, r.document),
            r.document.blocks@ == self.blocks@, r.document.arena.next_id == self.arena.next_id,
            r.changes@.len() == 0, r.removed_blocks.bounded(0),
            r.removed_blocks.snapshots@.len() == 0,
            forall|p: crate::TextBlockPosition| #[trigger] wrapping::in_bounds(*self, p)
                ==> wrapping::in_bounds(r.document, p),
    ))]
    pub(crate) fn begin_stage(&self) -> Staged {
        Staged {
            document: self.staged_copy(),
            changes: Vec::new(),
            removed_blocks: super::removals::empty(),
        }
    }
}

impl Staged {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.removed_blocks.valid(), roots_match(self.document.arena.nodes@, self.document.blocks@),
            self.removed_blocks.snapshots@.len() > 0 ==> super::removals::readable(self.document.arena),
        ensures r.0 == self.document,
            super::removals::finalized(self.document, self.removed_blocks, self.changes@, r.1@),
    ))]
    pub(crate) fn finish(mut self) -> (Document, Vec<crate::remap::Change>) {
        self.removed_blocks.finalize(&mut self.changes, &self.document);
        (self.document, self.changes)
    }
}

#[cfg(verus_keep_ghost)]
use crate::{mixed::{self, wraps}, stage::{prefix, completed}, wrapping::{budget, eligible, in_bounds, only_wrap,
    path, retained_kinds}};

#[cfg(verus_keep_ghost)]
use crate::{mutation, structural_batch as structural, structural_positions as positions, structural_width as width};
#[cfg(verus_keep_ghost)]
verus! {
#[verifier::prophetic]
pub(crate) open spec fn content_batch<H: super::wrap::EditHandler>(doc: Document, xs: Seq<crate::Edit>) -> bool {
    crate::initial::sufficient(doc, xs) || mixed::code_batch(doc, xs)
        || crate::plain::batch(doc, xs) || mixed::supported::<H>(doc, xs)
}
}

impl Document {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires sound(*self), content_batch::<H>(*self, edits@) || structural::batch(*self, edits@),
        ensures
            structural::batch(*self, edits@) ==> structural::outcome(*self, edits@, match r {
                Ok((doc, cs)) => Some((doc, cs@)),
                Err(_) => None,
            }),
            content_batch::<H>(*self, edits@)
            && self.arena.next_id + budget(edits@, edits.len() as int) <= u64::MAX
            && (crate::initial::sufficient(*self, edits@) || mixed::code_fits(*self, edits@)
                || crate::plain::valid(*self, edits@) || mixed::offsets_ok::<H>(*self, edits@))
            && (forall|i: int| 0 <= i < edits.len() && only_wrap(#[trigger] edits@[i])
                ==> eligible(*self, edits@[i])) ==> r.is_ok(),
            r.is_ok() && crate::plain::batch(*self, edits@) ==> crate::plain::result(*self, r.unwrap().0, edits@)
                && r.unwrap().1@ == crate::plain::log(edits@, edits.len() as int),
            mixed::code_fits(*self, edits@) && mixed::batch_targets(*self, edits@)
                && self.arena.next_id + budget(edits@, edits.len() as int) <= u64::MAX ==> r.is_ok(),
            r.is_ok() && mixed::code_batch(*self, edits@) ==> mixed::code_fits(*self, edits@)
                && mixed::code_result(*self, r.unwrap().0, edits@)
                && mixed::exact_result(*self, r.unwrap().0, edits@, r.unwrap().1@),
            content_batch::<H>(*self, edits@) && r.is_ok() ==> {
                let (doc, changes) = r.unwrap();
                &&& sound(doc)
                &&& mixed::targets(*self, doc)
                &&& mixed::maps(*self, doc, changes@)
                &&& crate::initial::sufficient(*self, edits@) ==>
                    crate::initial::effect(*self, doc, crate::initial::remaining(edits@, 0))
                &&& doc.arena.next_id == self.arena.next_id + budget(edits@, edits.len() as int)
                &&& wraps(edits@) ==> {
                    &&& retained_kinds(*self, doc)
                    &&& wrapping::unchanged(self.arena.nodes@, doc.arena.nodes@)
                    &&& changes@.len() == 0
                    &&& forall|p: crate::TextBlockPosition| #[trigger] in_bounds(*self, p) ==> in_bounds(doc, p)
                }
            },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(20))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(crate) fn stage_edits<H: super::wrap::EditHandler>(
        &self,
        edits: Vec<crate::Edit>,
    ) -> Result<(Document, Vec<crate::remap::Change>), H::Error> {
        let initial = self.begin_stage();
        let apply = Staged::apply::<H>;
        let finish = Staged::finish;
        #[cfg(verus_keep_ghost)]
        proof! {
            if structural::batch(*self, edits@) {
                structural::no_wrap(edits@, edits.len() as int);
            }
            if crate::plain::batch(*self, edits@) {
                crate::plain::conditions::<H>(*self, edits@);
            }
            if mixed::code_batch(*self, edits@) {
                mixed::code_conditions::<H>(*self, edits@);
            }
            if crate::initial::sufficient(*self, edits@) {
                crate::initial::discharge::<H>(*self, edits@);
            }
            assert forall|states: Seq<Staged>| #[trigger] prefix(initial, edits@, apply, states) implies
                if states.len() - 1 < edits.len() {
                    apply.requires((states.last(), edits@[states.len() - 1]))
                } else { finish.requires((states.last(),)) } by {
                if content_batch::<H>(*self, edits@) {
                    mixed::path::<H>(*self, initial, edits@, states);
                } else {
                    structural::path::<H>(*self, initial, edits@, states);
                }
            }
        }
        let output = crate::stage::run(initial, edits, apply, finish);
        #[cfg(verus_keep_ghost)]
        proof! {
            if structural::batch(*self, edits@) {
                let states = choose|states: Seq<Staged>|
                    #[trigger] completed(initial, edits@, apply, finish, states, output);
                structural::conclude::<H>(*self, initial, edits@, states, output);
            }
        }
        let (staged, changes) = match output {
            Ok(pair) => pair,
            Err(error) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let states = choose|states: Seq<Staged>|
                        #[trigger] completed(initial, edits@, apply, finish, states, output);
                    if content_batch::<H>(*self, edits@)
                        && self.arena.next_id + budget(edits@, edits.len() as int) <= u64::MAX {
                        mixed::path::<H>(*self, initial, edits@, states);
                        let i = states.len()-1;
                        wrapping::monotone(edits@, i+1, edits.len() as int);
                        assert(budget(edits@, i+1) == budget(edits@, i) + wrapping::cost(edits@[i]));
                        assert(mixed::accepts(states[i].document, edits@[i]));
                        assert(apply.ensures((states.last(), edits@[i]), Err(error)));
                        if only_wrap(edits@[i]) {
                            assert(!eligible(states.last().document, edits@[i]));
                            assert(!eligible(*self, edits@[i]));
                            if mixed::code_batch(*self, edits@) && mixed::batch_targets(*self, edits@) {
                                mixed::staged_target::<H>(*self, initial, states, edits@, i);
                            }
                        } else {
                            assert(!mixed::offsets_ok::<H>(*self, edits@));
                            assert(!crate::initial::sufficient(*self, edits@));
                        }
                    }
                }
                return Err(error);
            }
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let states = choose|states: Seq<Staged>| #[trigger] completed(initial, edits@, apply, finish, states, output);
            if content_batch::<H>(*self, edits@) {
                mixed::path::<H>(*self, initial, edits@, states);
                if crate::plain::batch(*self, edits@) {
                    crate::plain::completed::<H>(*self, initial, states, edits@);
                }
                if mixed::code_batch(*self, edits@) {
                    mixed::completed_code::<H>(*self, initial, states, edits@);
                }
                assert(finish.ensures((states.last(),), (staged, changes)));
                assert(changes@ == states.last().changes@);
                if crate::initial::sufficient(*self, edits@) {
                    crate::initial::reachable::<H>(*self, initial, edits@, states, states.len()-1);
                    assert(crate::initial::remaining(edits@, states.len()-1) == 0);
                }
                assert forall|p: crate::TextBlockPosition| #[trigger] in_bounds(*self, p) implies {
                    let q = crate::transactions::end(changes@, p);
                    &&& crate::remap::admissible(changes@, p) && crate::remap::mappable(changes@, p)
                    &&& in_bounds(staged, q) && q.block == p.block && q.affinity == p.affinity
                } by {
                    assert(in_bounds(initial.document, p));
                }
                if wraps(edits@) {
                    path::<H>(initial, edits@, states, states.len()-1);
                    assert(retained_kinds(*self, initial.document));
                    assert(wrapping::unchanged(self.arena.nodes@, initial.document.arena.nodes@));
                    wrapping::compose(self.arena.nodes@, initial.document.arena.nodes@, staged.arena.nodes@);
                }
            }
        }
        Ok((staged, changes))
    }
}

use super::validation::PositionError;
#[cfg(verus_keep_ghost)]
use crate::validation::{checkable, valid_span, span_bounds};

#[cfg(verus_keep_ghost)]
use crate::trace::{single_replace, replacement_fits, replaced, write_preserves};

#[cfg(verus_keep_ghost)]
verus! {
// A selected replacement validates the target on a private copy. The
// width bound also covers attempts that will fail before any text write.
proof fn replacement_copy(a: Document, b: Document, xs: Seq<crate::Edit>)
    requires
        sound(a), sound(b), same_nodes(a, b), wrapping::unchanged(a.arena.nodes@, b.arena.nodes@),
        a.blocks@ == b.blocks@, a.arena.next_id == b.arena.next_id, single_replace(xs),
        mixed::available(a, xs[0]) || structural::batch(a, xs),
    ensures
        replacement_fits(b, xs[0]),
        mutation::permitted(a, xs[0]) == mutation::permitted(b, xs[0]),
        mutation::permitted(a, xs[0]) == mixed::available(a, xs[0]),
{
    let edit = xs[0];
    if let crate::Edit::ReplaceNodeText { node, text } = edit {
        assert(a.arena.nodes@.contains_key(node.0) == b.arena.nodes@.contains_key(node.0));
        if structural::batch(a, xs) {
            reveal_with_fuel(width::budget, 2);
            assert(width::budget(xs, 0) == text@.len());
            width::copied(a, b, text@.len());
            width::usable(b, edit, text@.len());
            if mutation::permitted(a, edit) {
                structural::target(a, xs);
            }
        }
        if mixed::available(a, edit) {
            let target = choose|id: NodeId| #[trigger] crate::trace::replacement_block(a, edit, id);
            crate::trace::copy_block(a, b, edit, target);
            crate::trace::block_fits(b, edit, target);
        }
    }
}
}

impl Document {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires sound(*old(self)), single_replace(edits@), replacement_fits(*old(self), edits@[0]),
        ensures replaced(*old(self), *final(self), edits@[0], r), sound(*final(self)),
    ))]
    fn replace_one<H: super::wrap::EditHandler>(
        &mut self,
        mut edits: Vec<crate::Edit>,
    ) -> Result<Vec<crate::remap::Change>, H::Error> {
        // Replacing a leaf validates the target before its single write.
        let mut changes = Vec::new();
        let crate::Edit::ReplaceNodeText { node, text } = edits.pop().unwrap() else {
            unreachable!()
        };
        if let Err(error) = super::text::replace(&mut self.arena, node, text, &mut changes) {
            return Err(H::replace_error(error));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let m = old(self).arena.nodes@;
            let n = self.arena.nodes@;
            let value = crate::text::field(n[node.0].kind).unwrap();
            assert forall|d: Map<u64, nat>| #[trigger] forest(m, d) implies forest(n, d) by {
                write_preserves(m, d, self.blocks@, node, value);
            }
            let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
            write_preserves(m, d, self.blocks@, node, value);
            crate::placement_invariant::after_write(m, n, d, node, value);
        }
        Ok(changes)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            sound(*old(self)),
            if single_replace(edits@) {
                match selection {
                    None => replacement_fits(*old(self), edits@[0]),
                    Some(_) => mixed::available(*old(self), edits@[0])
                        || structural::batch(*old(self), edits@),
                }
            } else {
                content_batch::<H>(*old(self), edits@)
                    || structural::batch(*old(self), edits@)
            },
            match selection {
                Some(span) => checkable(*old(self), *span),
                None => true,
            },
        ensures
            match selection {
                Some(span) => {
                    &&& r.is_ok() ==> valid_span(*old(self), *span) && valid_span(*final(self), *final(span))
                    &&& (r.is_err() || wraps(edits@)) ==> *final(span) == *span
                    &&& !single_replace(edits@) && structural::batch(*old(self), edits@) ==> positions::selected(
                        *old(self), *final(self), edits@, *span, *final(span),
                        match r { Ok(cs) => Some(cs@), Err(_) => None },
                    )
                    &&& (single_replace(edits@) || content_batch::<H>(*old(self), edits@)) ==> {
                        &&& final(span).anchor.block == span.anchor.block
                        &&& final(span).focus.block == span.focus.block
                    }
                    &&& final(span).anchor.affinity == span.anchor.affinity
                    &&& final(span).focus.affinity == span.focus.affinity
                    &&& r.is_ok() ==> crate::commit::mapped(r.unwrap()@, *span, Ok(*final(span)))
                },
                None => true,
            },
            selection.is_some() && r.is_ok() && crate::initial::sufficient(*old(self), edits@) ==>
                crate::initial::effect(*old(self), *final(self), crate::initial::remaining(edits@, 0))
                && final(self).arena.next_id == old(self).arena.next_id + budget(edits@, edits.len() as int),
            if single_replace(edits@) {
                &&& sound(*final(self))
                &&& r.is_ok() && (exists|block: NodeId|
                    #[trigger] crate::trace::replacement_block(*old(self), edits@[0], block))
                    ==> forall|p: crate::TextBlockPosition| #[trigger] in_bounds(*old(self), p)
                        ==> crate::trace::mapped_replacement(*old(self), *final(self), edits@[0], r.unwrap()@, p)
                &&& match selection {
                    None => replaced(*old(self), *final(self), edits@[0], r),
                    Some(span) => {
                        &&& r.is_ok() == (valid_span(*old(self), *span)
                            && mutation::permitted(*old(self), edits@[0]))
                        &&& mixed::available(*old(self), edits@[0]) ==> r.is_ok() == valid_span(*old(self), *span)
                        &&& r.is_err() ==> *final(self) == *old(self)
                        &&& r.is_ok() ==> exists|copy: Document| sound(copy) && same_nodes(*old(self), copy)
                            && copy.blocks@ == old(self).blocks@ && copy.arena.next_id == old(self).arena.next_id
                            && #[trigger] replaced(copy, *final(self), edits@[0], r)
                    },
                }
            } else {
                &&& structural::batch(*old(self), edits@) && selection.is_none() ==> {
                    &&& r.is_err() ==> *final(self) == *old(self)
                    &&& structural::outcome(*old(self), edits@, match r {
                        Ok(cs) => Some((*final(self), cs@)),
                        Err(_) => None,
                    })
                }
                &&& content_batch::<H>(*old(self), edits@) ==> {
                    &&& (match selection {
                        Some(span) => valid_span(*old(self), *span),
                        None => true,
                    }) && old(self).arena.next_id + budget(edits@, edits.len() as int) <= u64::MAX
                    && (crate::initial::sufficient(*old(self), edits@) || mixed::code_fits(*old(self), edits@)
                    || crate::plain::valid(*old(self), edits@) || mixed::offsets_ok::<H>(*old(self), edits@))
                    && (forall|i: int| 0 <= i < edits.len() && only_wrap(#[trigger] edits@[i])
                        ==> eligible(*old(self), edits@[i])) ==> r.is_ok()
                    &&& (match selection {
                        Some(span) => valid_span(*old(self), *span),
                        None => true,
                    }) && old(self).arena.next_id + budget(edits@, edits.len() as int) <= u64::MAX
                        && mixed::code_fits(*old(self), edits@)
                        && mixed::batch_targets(*old(self), edits@) ==> r.is_ok()
                    &&& r.is_err() ==> *final(self) == *old(self)
                    &&& r.is_ok() ==> sound(*final(self))
                        && mixed::targets(*old(self), *final(self))
                        && mixed::maps(*old(self), *final(self), r.unwrap()@)
                        && final(self).arena.next_id == old(self).arena.next_id + budget(edits@, edits.len() as int)
                    &&& r.is_ok() && crate::plain::batch(*old(self), edits@)
                        ==> crate::plain::result(*old(self), *final(self), edits@)
                            && r.unwrap()@ == crate::plain::log(edits@, edits.len() as int)
                    &&& r.is_ok() && mixed::code_batch(*old(self), edits@) ==> mixed::code_fits(*old(self), edits@)
                        && mixed::code_result(*old(self), *final(self), edits@)
                        && mixed::exact_result(*old(self), *final(self), edits@, r.unwrap()@)
                    &&& r.is_ok() && wraps(edits@) ==> r.unwrap()@.len() == 0
                        && retained_kinds(*old(self), *final(self))
                        && wrapping::unchanged(old(self).arena.nodes@, final(self).arena.nodes@)
                }
            },
    ))]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(crate) fn apply_edits<H: super::wrap::EditHandler>(
        &mut self,
        edits: Vec<crate::Edit>,
        selection: Option<&mut crate::BlockSpan>,
    ) -> Result<Vec<crate::remap::Change>, H::Error> {
        #[cfg(verus_keep_ghost)]
        proof! {
            if structural::batch(*self, edits@) {
                structural::no_wrap(edits@, edits.len() as int);
                if edits.len() > 0 {
                    assert(mutation::member(edits@[0]));
                    assert(!wraps(edits@));
                }
            }
        }
        if let Some(span) = &selection {
            #[cfg(verus_keep_ghost)]
            proof! { span_bounds(*self, **span); }
            if let Err(error) = span.validate(self) {
                return Err(H::position_error(error));
            }
        }
        if edits.len() == 1 && matches!(&edits[0], crate::Edit::ReplaceNodeText { .. }) {
            let Some(span) = selection else {
                let result = self.replace_one::<H>(edits);
                #[cfg(verus_keep_ghost)]
                proof! {
                    if let Ok(changes) = &result {
                        if exists|block: NodeId| #[trigger] crate::trace::replacement_block(*old(self), edits@[0], block) {
                            let target = choose|block: NodeId|
                                #[trigger] crate::trace::replacement_block(*old(self), edits@[0], block);
                            crate::trace::replacement_log::<H::Error>(*old(self), *old(self), *self,
                                edits@[0], target, *changes);
                        }
                    }
                }
                return result;
            };
            let mut staged = self.staged_copy();
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost before = staged;
                replacement_copy(*self, staged, edits@);
            }
            let changes = staged.replace_one::<H>(edits)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(mutation::permitted(before, edits@[0]));
                let target = choose|block: NodeId|
                    #[trigger] crate::trace::replacement_block(*self, edits@[0], block);
                crate::trace::copy_block(*self, before, edits@[0], target);
                crate::trace::replacement_log::<H::Error>(*self, before, staged, edits@[0], target, changes);
                crate::initial::selected_write::<H::Error>(*self, before, staged, edits@[0], changes);
                assert(crate::initial::remaining(edits@, 1) == 0);
                assert(budget(edits@, 0) == 0);
                assert(in_bounds(*self, span.anchor));
                assert(in_bounds(*self, span.focus));
                span_bounds(staged, *span);
                assert(exists|copy: Document| sound(copy) && same_nodes(*self, copy)
                    && copy.blocks@ == self.blocks@ && copy.arena.next_id == self.arena.next_id
                    && #[trigger] replaced::<H::Error>(copy, staged, edits@[0], Ok(changes)));
            }
            if let Err(id) = crate::commit::commit(self, Some(span), staged, changes.as_slice()) {
                return Err(H::position_error(PositionError::NoCursorPosition(id)));
            }
            #[cfg(verus_keep_ghost)]
            proof! { span_bounds(*self, *span); }
            return Ok(changes);
        }
        let (staged, changes) = self.stage_edits::<H>(edits)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            if let Some(span) = &selection {
                if structural::batch(*self, edits@) {
                    positions::endpoints(*self, edits@, staged, changes@, **span);
                }
                assert(in_bounds(*self, span.anchor));
                assert(in_bounds(*self, span.focus));
            }
        }
        if let Some(span) = selection {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost before = *span; }
            if let Err(id) = crate::commit::commit(self, Some(span), staged, changes.as_slice()) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    if structural::batch(*old(self), edits@) {
                        positions::rejected(*old(self), edits@, staged, changes@, before, id);
                    }
                }
                return Err(H::position_error(PositionError::NoCursorPosition(id)));
            }
            #[cfg(verus_keep_ghost)]
            proof! { span_bounds(*self, *span); }
        } else {
            *self = staged;
        }
        Ok(changes)
    }
}
