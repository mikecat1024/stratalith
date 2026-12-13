use std::cmp::Ordering;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::cmp::{OrdSpec, PartialOrdSpec}};

/// An operation within one writer's numbered update. The writer UUID is
/// unique to a tab or process that issues updates.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Clone, Copy, Debug, Hash, Eq, PartialEq)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
pub struct OperationId {
    pub writer: [u8; 16],
    pub sequence: u64,
    pub operation: u32,
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn compare(a: OperationId, b: OperationId, i: int) -> Ordering
    decreases 16 - i,
{
    if i >= 16 {
        if a.sequence < b.sequence { Ordering::Less }
        else if a.sequence > b.sequence { Ordering::Greater }
        else if a.operation < b.operation { Ordering::Less }
        else if a.operation > b.operation { Ordering::Greater }
        else { Ordering::Equal }
    } else if a.writer[i] < b.writer[i] { Ordering::Less }
    else if a.writer[i] > b.writer[i] { Ordering::Greater }
    else { compare(a, b, i+1) }
}

impl vstd::std_specs::cmp::OrdSpecImpl for OperationId {
    open spec fn obeys_cmp_spec() -> bool { true }
    open spec fn cmp_spec(&self, other: &Self) -> Ordering { compare(*self, *other, 0) }
}

impl vstd::std_specs::cmp::PartialOrdSpecImpl for OperationId {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> {
        Some(compare(*self, *other, 0))
    }
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl Ord for OperationId {
    fn cmp(&self, other: &Self) -> Ordering {
        // Most keys in a local update have the same writer. Compare the
        // whole UUID once before falling back to byte order for peers.
        let mut i = if self.writer == other.writer {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(self.writer =~= other.writer);
                reveal_with_fuel(compare, 17);
                assert(compare(*self, *other, 0) == compare(*self, *other, 16));
            }
            16
        } else {
            0
        };
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= 16, compare(*self, *other, 0) == compare(*self, *other, i as int),
            decreases 16 - i,
        ))]
        while i < 16 {
            match self.writer[i].cmp(&other.writer[i]) {
                Ordering::Equal => i += 1,
                result => return result,
            }
        }
        match self.sequence.cmp(&other.sequence) {
            Ordering::Equal => self.operation.cmp(&other.operation),
            result => result,
        }
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl PartialOrd for OperationId {
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(<OperationId as vstd::std_specs::cmp::OrdSpec>::obeys_cmp_spec());
            assert(self.partial_cmp_spec(other) == Some(self.cmp_spec(other)));
        }
        Some(self.cmp(other))
    }
}

/// Identifies a Unicode scalar, ordered by insertion ID and then zero-based scalar index.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ElementId {
    pub insertion: OperationId,
    pub character: u32,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl Ord for ElementId {
    fn cmp(&self, other: &Self) -> Ordering {
        match self.insertion.cmp(&other.insertion) {
            Ordering::Equal => self.character.cmp(&other.character),
            order => order,
        }
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl PartialOrd for ElementId {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

// The last zero-based index must fit, even if the length itself exceeds u32.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (len as int <= u32::MAX as int + 1),
))]
pub(super) fn fits(len: usize) -> bool {
    len.saturating_sub(1) <= u32::MAX as usize
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires first.character + offset <= u32::MAX,
    ensures r.insertion == first.insertion, r.character == first.character + offset,
))]
pub(super) fn at(first: ElementId, offset: usize) -> ElementId {
    ElementId {
        character: first.character + offset as u32,
        ..first
    }
}

#[cfg(verus_keep_ghost)]
use vstd::{std_specs::iter::IteratorSpec, utf8::*};

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0 == if limit < text@.len() { limit as int } else { text@.len() as int },
        r.1 == encode_utf8(text@.take(r.0 as int)).len(),
))]
fn scan(text: &str, limit: usize) -> (usize, usize) {
    let mut byte = 0;
    #[cfg(verus_keep_ghost)]
    let _bytes = text.as_bytes().len();
    let mut chars = text.chars();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= limit, i <= text@.len(),
            chars.remaining() == text@.skip(i as int),
            byte == encode_utf8(text@.take(i as int)).len(),
            encode_utf8(text@).len() <= usize::MAX,
        decreases limit - i,
    ))]
    while i < limit {
        let Some(c) = chars.next() else { return (i, byte); };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(text@.take(i as int).push(c) =~= text@.take(i+1));
            encode_utf8_push(text@.take(i as int), c);
            assert(text@.take(i+1) + text@.skip(i+1) =~= text@);
            encode_utf8_concat(text@.take(i+1), text@.skip(i+1));
            assert(chars.remaining() =~= text@.skip(i+1));
        }
        byte += c.len_utf8();
        i += 1;
    }
    (i, byte)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires _offset <= text@.len(), byte == encode_utf8(text@.take(_offset as int)).len(),
    ensures r.0@ == text@.take(_offset as int), r.1@ == text@.skip(_offset as int),
))]
fn slices(text: &str, _offset: usize, byte: usize) -> (&str, &str) {
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(byte == encode_utf8(text@.take(_offset as int)).len());
        crate::coordinates::scalar_boundary(text@, _offset as int);
        assert(text@.take(_offset as int) + text@.skip(_offset as int) =~= text@);
        encode_utf8_concat(text@.take(_offset as int), text@.skip(_offset as int));
    }
    let (prefix, suffix) = text.split_at(byte);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(encode_utf8(prefix@) + encode_utf8(suffix@) == encode_utf8(text@));
        crate::typing::split(text@, prefix@, suffix@, _offset as int);
    }
    (prefix, suffix)
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) struct Chunk<'a> {
    pub(super) first: ElementId,
    pub(super) text: &'a str,
    pub(super) len: usize,
    pub(super) children: Vec<ElementId>,
    pub(super) rest: &'a str,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires base.character == 0, 0 < text@.len(),
        start + text@.len() <= usize::MAX, start + text@.len() <= u32::MAX as int + 1,
    ensures r.first.insertion == base.insertion, r.first.character == start,
        0 < r.len <= 1024, r.len <= text@.len(),
        r.text@ == text@.take(r.len as int), r.rest@ == text@.skip(r.len as int),
        r.text@.len() == r.len, r.text@ + r.rest@ == text@,
        r.rest@.len() == 0 ==> r.children@.len() == 0,
        r.rest@.len() > 0 ==> r.len == 1024 && r.children@.len() == 1
            && r.children@[0].insertion == base.insertion && r.children@[0].character == start + r.len,
))]
pub(super) fn chunk(text: &str, base: ElementId, start: usize) -> Chunk<'_> {
    let (len, byte) = scan(text, 1024);
    let (prefix, rest) = slices(text, len, byte);
    let children = if rest.is_empty() { Vec::new() } else { vec![at(base, start + len)] };
    #[cfg(verus_keep_ghost)]
    proof! { assert(prefix@ + rest@ =~= text@); }
    Chunk { first: at(base, start), text: prefix, len, children, rest }
}

// Split a bounded run at an interior scalar ID. Scan only the prefix.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires first.insertion == cut.insertion, first.character < cut.character,
        cut.character < first.character + len, old(text)@.len() == len,
    ensures r.0 == cut.character - first.character, 0 < r.0 < len,
        final(text)@ == old(text)@.take(r.0 as int),
        r.1@ == old(text)@.skip(r.0 as int), r.2 == len - r.0,
        final(text)@.len() == r.0, r.1@.len() == r.2,
))]
pub(super) fn split_text(
    text: &mut String, len: usize, first: ElementId, cut: ElementId,
) -> (usize, String, usize) {
    let offset = (cut.character - first.character) as usize;
    if len - offset == 1 {
        let mut right = String::new();
        right.push(text.pop().unwrap());
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(text@ =~= old(text)@.take(offset as int));
            assert(right@ =~= old(text)@.skip(offset as int));
        }
        return (offset, right, 1);
    }
    let byte;
    if text.as_str().as_bytes().len() == len {
        // All scalars occupy one byte.
        byte = offset;
        #[cfg(verus_keep_ghost)]
        proof! {
            let a = text@.take(offset as int);
            let b = text@.skip(offset as int);
            assert(a + b =~= text@);
            encode_utf8_concat(a, b);
            crate::typing::scalar_bound(a);
            crate::typing::scalar_bound(b);
        }
    } else {
        byte = scan(text, offset).1;
    }
    let (prefix, suffix) = slices(text, offset, byte);
    let mut left = String::new();
    left.push_str(prefix);
    let mut right = String::new();
    right.push_str(suffix);
    *text = left;
    (offset, right, len - offset)
}

// Only the new right run follows the left half. The old last scalar
// still owns all its children in their original sibling order.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures final(children)@ == seq![right], r@ == old(children)@,
))]
pub(super) fn split_children(children: &mut Vec<ElementId>, right: ElementId) -> Vec<ElementId> {
    let mut inherited = vec![right];
    std::mem::swap(children, &mut inherited);
    inherited
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(pending)@ == old(pending)@ + children@,
))]
pub(super) fn schedule(pending: &mut Vec<ElementId>, children: &[ElementId]) {
    pending.extend_from_slice(children);
}

/// Inclusive scalar interval in one insertion. Concurrent inserts inside
/// this interval keep their own identity and are not part of a deletion.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ElementSpan {
    pub first: ElementId,
    pub last: u32,
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn ids(span: ElementSpan) -> Seq<ElementId> {
    Seq::new((span.last - span.first.character + 1) as nat, |i: int| ElementId {
        insertion: span.first.insertion, character: (span.first.character + i) as u32,
    })
}

pub(super) open spec fn expand(spans: Seq<ElementSpan>) -> Seq<ElementId>
    decreases spans.len(),
{
    if spans.len() == 0 { seq![] } else { expand(spans.drop_last()) + ids(spans.last()) }
}

pub(super) open spec fn valid(spans: Seq<ElementSpan>) -> bool {
    forall|i: int| 0 <= i < spans.len() ==> (#[trigger] spans[i]).first.character <= spans[i].last
}

proof fn join(left: ElementSpan, right: ElementSpan)
    requires left.first.character <= left.last, right.first.character <= right.last,
        left.first.insertion == right.first.insertion, left.last + 1 == right.first.character,
    ensures ids(ElementSpan { first: left.first, last: right.last }) == ids(left) + ids(right),
{
    assert(ids(ElementSpan { first: left.first, last: right.last }) =~= ids(left) + ids(right));
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() == (id.character < u32::MAX),
        r.is_some() ==> r.unwrap().insertion == id.insertion
            && r.unwrap().character == id.character + 1,
))]
pub(super) fn successor(id: ElementId) -> Option<ElementId> {
    let character = id.character.checked_add(1)?;
    Some(ElementId { character, ..id })
}

// The traversal tail includes hidden runs. A visible end offset alone
// cannot establish that the new insertion follows the entire tree.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires tail.is_some() ==> 0 < tail.unwrap().1
        && tail.unwrap().0.character + tail.unwrap().1 <= u32::MAX as int + 1,
    ensures r == (deletes.len() == 0 && match (tail, after) {
        (None, None) => true,
        (Some((first, len)), Some(id)) => first.insertion == id.insertion
            && first.character + len == id.character + 1,
        _ => false,
    }),
))]
pub(super) fn extends_tail(
    tail: Option<(ElementId, usize)>, after: Option<ElementId>, deletes: &[ElementSpan],
) -> bool {
    if !deletes.is_empty() {
        return false;
    }
    match (tail, after) {
        (None, None) => true,
        (Some((first, len)), Some(id)) => {
            let last = at(first, len - 1);
            last.insertion == id.insertion && last.character == id.character
        }
        _ => false,
    }
}

impl ElementSpan {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.insertion == self.first.insertion, r.character == self.last,
    ))]
    pub(super) fn last_id(&self) -> ElementId {
        ElementId { character: self.last, ..self.first }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires valid(old(spans)@), first.character <= last,
        ensures valid(final(spans)@),
            expand(final(spans)@) == expand(old(spans)@) + ids(ElementSpan { first, last }),
    ))]
    pub(super) fn push(spans: &mut Vec<Self>, first: ElementId, last: u32) {
        if let Some(prev) = spans.last_mut() {
            if prev.first.insertion == first.insertion && prev.last.checked_add(1) == Some(first.character) {
                #[cfg(verus_keep_ghost)]
                proof! { join(*prev, Self { first, last }); }
                prev.last = last;
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(spans@.drop_last() =~= old(spans)@.drop_last());
                    assert(expand(spans@) =~= expand(old(spans)@) + ids(Self { first, last }));
                }
                return;
            }
        }
        spans.push(Self { first, last });
        #[cfg(verus_keep_ghost)]
        proof! { assert(spans@.drop_last() =~= old(spans)@); }
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TextEdit {
    /// Deletes the observed elements and inserts text at the original anchor.
    Replace {
        /// The preceding element, or `None` at the start of the text.
        insert_after: Option<ElementId>,
        deletes: Vec<ElementSpan>,
        text: String,
    },
    /// One revision changes the visibility of every edit in a local undo group.
    SetUndone {
        targets: Vec<OperationId>,
        undone: bool,
    },
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TextOperation {
    pub id: OperationId,
    pub timestamp: u64,
    pub edit: TextEdit,
}

#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::PartialEqSpec;

#[cfg(verus_keep_ghost)]
verus! {
impl vstd::std_specs::cmp::PartialEqSpecImpl for OperationId {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool {
        PartialEqSpec::eq_spec(&self.writer, &other.writer) && self.sequence == other.sequence
            && self.operation == other.operation
    }
}

impl vstd::std_specs::cmp::PartialEqSpecImpl for ElementId {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool {
        self.insertion == other.insertion && self.character == other.character
    }
}

impl vstd::std_specs::cmp::PartialEqSpecImpl for ElementSpan {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool {
        PartialEqSpec::eq_spec(&self.first, &other.first) && self.last == other.last
    }
}

impl vstd::std_specs::cmp::PartialEqSpecImpl for TextEdit {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool {
        match (self, other) {
            (TextEdit::Replace { insert_after: a, deletes: d, text: t },
             TextEdit::Replace { insert_after: b, deletes: e, text: u }) =>
                PartialEqSpec::eq_spec(a, b) && PartialEqSpec::eq_spec(d, e) && t@ == u@,
            (TextEdit::SetUndone { targets: a, undone: x },
             TextEdit::SetUndone { targets: b, undone: y }) => PartialEqSpec::eq_spec(a, b) && x == y,
            _ => false,
        }
    }
}

impl vstd::std_specs::cmp::PartialEqSpecImpl for TextOperation {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool {
        self.id == other.id && self.timestamp == other.timestamp && PartialEqSpec::eq_spec(&self.edit, &other.edit)
    }
}
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn operation_order_matches_field_order_at_every_writer_byte() {
        let mut ids = Vec::new();
        for i in 0..16 {
            for value in [0, 1, 127, 128, 255] {
                let mut writer = [0; 16];
                writer[i] = value;
                for (sequence, operation) in [(0, 0), (0, u32::MAX), (u64::MAX, 0)] {
                    ids.push(OperationId { writer, sequence, operation });
                }
            }
        }
        let fields = |id: &OperationId| (id.writer, id.sequence, id.operation);
        for a in &ids {
            for b in &ids {
                let expected = fields(a).cmp(&fields(b));
                assert_eq!(a.cmp(b), expected);
                assert_eq!(a.partial_cmp(b), Some(expected));
                assert_eq!(a == b, expected.is_eq());
            }
        }
    }

    #[test]
    fn split_matches_utf8_boundaries_at_every_interior_id() {
        let first = ElementId {
            insertion: OperationId { writer: [2; 16], sequence: 4, operation: 1 },
            character: u32::MAX - 1023,
        };
        for original in ["a文🌱́".repeat(256), "abcd".repeat(256)] {
            for (offset, (byte, _)) in original.char_indices().enumerate().skip(1) {
                let mut left = original.clone();
                let (n, right, m) = split_text(&mut left, 1024, first, at(first, offset));
                assert_eq!((n, m), (offset, 1024 - offset));
                assert_eq!((left.as_str(), right.as_str()), original.split_at(byte));
            }
        }
    }

    #[test]
    fn last_scalar_index_can_reach_the_limit() {
        assert!(fits(0));
        assert!(fits(u32::MAX as usize));
        if let Some(len) = (u32::MAX as usize).checked_add(1) {
            assert!(fits(len));
            assert!(!fits(len + 1));
        }
        let first = ElementId {
            insertion: OperationId { writer: [1; 16], sequence: 2, operation: 3 },
            character: u32::MAX - 1023,
        };
        assert_eq!(at(first, 1023), ElementId { character: u32::MAX, ..first });
        assert_eq!(at(at(first, 512), 511), at(first, 1023));
    }
}
