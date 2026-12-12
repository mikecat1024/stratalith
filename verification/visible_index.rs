// The input is the sequence visited by UnionString::index, with the
// visibility decision for each run. Its order is independent of lookup.
use crate::visible::{append, length, locate, sorted};
use vstd::prelude::*;

verus! {
pub(super) type Runs<K> = Seq<(K, usize, bool)>;

pub(super) open spec fn count<K>(runs: Runs<K>, n: int) -> nat
    decreases n,
{
    if n <= 0 { 0 } else {
        let (_, len, shown) = runs[n-1];
        count(runs, n-1) + if shown { len as nat } else { 0nat }
    }
}

proof fn monotone<K>(runs: Runs<K>, i: int, n: int)
    requires 0 <= i <= n <= runs.len(),
    ensures count(runs, i) <= count(runs, n),
    decreases n - i,
{
    if i < n { monotone(runs, i, n-1); }
}

fn build<K: Copy>(runs: &[(K, usize, bool)]) -> (order: Vec<(K, usize)>)
    requires count(runs@, runs.len() as int) <= usize::MAX,
    ensures sorted(order@), order.len() == runs.len(),
        length(order@) == count(runs@, runs.len() as int),
        forall|j: int| 0 <= j < runs.len() ==> (#[trigger] order@[j]).0 == runs@[j].0
            && order@[j].1 == count(runs@, j+1),
{
    let mut order = Vec::new();
    let mut i = 0;
    while i < runs.len()
        invariant
            count(runs@, runs.len() as int) <= usize::MAX,
            order.len() == i <= runs.len(), sorted(order@),
            length(order@) == count(runs@, i as int),
            forall|j: int| 0 <= j < i ==> (#[trigger] order@[j]).0 == runs@[j].0
                && order@[j].1 == count(runs@, j+1),
        decreases runs.len() - i,
    {
        let (key, len, shown) = runs[i];
        proof { monotone(runs@, i+1, runs.len() as int); }
        append(&mut order, key, len, shown);
        i += 1;
    }
    order
}

fn lookup<K: Copy>(runs: &[(K, usize, bool)], offset: usize) -> (r: Option<(usize, usize)>)
    requires count(runs@, runs.len() as int) <= usize::MAX,
    ensures r.is_some() == (offset < count(runs@, runs.len() as int)),
        r.is_some() ==> ({
            let (i, local) = r.unwrap();
            &&& i < runs.len() && runs@[i as int].2
            &&& local < runs@[i as int].1
            &&& count(runs@, i as int) + local == offset
        }),
{
    let order = build(runs);
    let (i, start) = locate(&order, offset)?;
    proof {
        assert(order@[i as int].1 == count(runs@, i+1));
        assert(start == count(runs@, i as int));
    }
    Some((i, offset - start))
}
}

use crate::element::{self, ElementId, OperationId};

verus! {
pub(super) open spec fn bounded(first: ElementId, len: usize) -> bool {
    first.character + len <= u32::MAX as int + 1
}

// The exclusive end can be one beyond the largest ID. It becomes an
// element only when there is a following chunk.
fn chunk(insertion: OperationId, total: usize, start: usize, end: usize)
    -> (r: Option<(ElementId, Option<ElementId>)>)
    requires start < end <= total,
    ensures r.is_some() == (total as int <= u32::MAX as int + 1),
        r.is_some() ==> ({
            let (first, next) = r.unwrap();
            &&& first.insertion == insertion && first.character == start
            &&& bounded(first, (end - start) as usize)
            &&& next.is_some() == (end < total)
            &&& next.is_some() ==> next.unwrap().insertion == insertion && next.unwrap().character == end
        }),
{
    if !element::fits(total) { return None; }
    let base = ElementId { insertion, character: 0 };
    let next = if end < total { Some(element::at(base, end)) } else { None };
    Some((element::at(base, start), next))
}

fn split_identity(first: ElementId, text: &mut String, len: usize, cut: usize, offset: usize)
    requires bounded(first, len), 0 < cut < len, offset < len, old(text)@.len() == len,
    ensures final(text)@ == old(text)@.take(cut as int),
{
    let right = element::at(first, cut);
    let (left_len, tail, right_len) = element::split_text(text, len, first, right);
    proof {
        assert(bounded(first, left_len));
        assert(bounded(right, right_len));
        assert(separated(first, left_len, right));
        assert(separated(right, right_len, right));
        assert(text@ + tail@ =~= old(text)@);
    }
    let original = element::at(first, offset);
    let split = if offset < left_len {
        proof { assert(text@[offset as int] == old(text)@[offset as int]); }
        element::at(first, offset)
    } else {
        proof { assert(tail@[offset - left_len] == old(text)@[offset as int]); }
        element::at(right, offset - left_len)
    };
    proof { assert(split == original); }
}

fn resolve(runs: &[(ElementId, usize, bool)], offset: usize) -> (r: Option<ElementId>)
    requires count(runs@, runs.len() as int) <= usize::MAX,
        forall|j: int| 0 <= j < runs.len() ==> bounded((#[trigger] runs@[j]).0, runs@[j].1),
    ensures r.is_some() == (offset < count(runs@, runs.len() as int)),
        r.is_some() ==> exists|i: int| 0 <= i < runs.len() && (#[trigger] runs@[i]).2
            && count(runs@, i) <= offset < count(runs@, i+1)
            && r.unwrap().insertion == runs@[i].0.insertion
            && r.unwrap().character == runs@[i].0.character + (offset - count(runs@, i)),
{
    let (i, local) = lookup(runs, offset)?;
    let id = element::at(runs[i].0, local);
    proof { assert(offset < count(runs@, i+1)); }
    Some(id)
}
}

verus! {
fn build_index(runs: &[(ElementId, usize, bool)]) -> (order: Vec<(ElementId, usize)>)
    requires count(runs@, runs.len() as int) <= usize::MAX,
        forall|j: int| 0 <= j < runs.len() ==> bounded((#[trigger] runs@[j]).0, runs@[j].1),
    ensures crate::visible::indexed(order@), order.len() == runs.len(),
        length(order@) == count(runs@, runs.len() as int),
        forall|j: int| 0 <= j < runs.len() ==> (#[trigger] order@[j]).0 == runs@[j].0
            && order@[j].1 == count(runs@, j+1),
{
    let order = build(runs);
    proof {
        assert forall|i: int| 0 <= i < order.len() implies
            (#[trigger] order@[i]).0.character + (order@[i].1 - crate::visible::begin(order@, i))
                <= u32::MAX as int + 1 by {
            assert(crate::visible::begin(order@, i) == count(runs@, i));
            assert(bounded(runs@[i].0, runs@[i].1));
        }
    }
    order
}

// Compare the anchor and any deleted scalar with independent point lookup.
#[verifier::rlimit(30)]
fn deletion(
    runs: &[(ElementId, usize, bool)], range: std::ops::Range<usize>, offset: usize, text: String,
) -> (out: Option<Vec<element::ElementSpan>>)
    requires count(runs@, runs.len() as int) <= usize::MAX,
        forall|j: int| 0 <= j < runs.len() ==> bounded((#[trigger] runs@[j]).0, runs@[j].1),
    ensures out.is_some() == (range.start <= range.end <= count(runs@, runs.len() as int)),
        out.is_some() ==> element::expand(out.unwrap()@).len() == range.end - range.start,
{
    let order = build_index(runs);
    let edit = crate::visible::head_replace(&order, range.start..range.end, text)?;
    let (anchor, spans) = match edit {
        element::TextEdit::Replace { insert_after, deletes, text: inserted } => {
            proof { assert(inserted == text); }
            (insert_after, deletes)
        },
        _ => { proof { assert(false); } return None; },
    };
    if offset < range.end && (range.start <= offset || (range.start > 0 && range.start - 1 == offset)) {
        let point = resolve(runs, offset).unwrap();
        proof {
            let ids = element::expand(spans@);
            let id = if offset < range.start { anchor.unwrap() } else { ids[offset - range.start] };
            assert(crate::visible::represents(order@, offset as int, id));
            let i = choose|i: int| 0 <= i < runs.len() && (#[trigger] runs@[i]).2
                && count(runs@, i) <= offset < count(runs@, i+1)
                && point.insertion == runs@[i].0.insertion
                && point.character == runs@[i].0.character + (offset - count(runs@, i));
            let j = choose|j: int| 0 <= j < order.len()
                && crate::visible::begin(order@, j) <= offset < (#[trigger] order@[j]).1
                && id.insertion == order@[j].0.insertion
                && id.character == order@[j].0.character + (offset - crate::visible::begin(order@, j));
            assert(crate::visible::begin(order@, j) == count(runs@, j));
            if i < j { monotone(runs@, i+1, j); }
            if j < i { monotone(runs@, j+1, i); }
            assert(i == j);
            assert(point == id);
        }
    }
    Some(spans)
}
}

verus! {
pub(super) open spec fn aligned<K>(runs: Runs<K>, parts: Seq<(bool, &str)>) -> bool {
    runs.len() == parts.len() && forall|i: int| 0 <= i < runs.len() ==>
        (#[trigger] parts[i]).0 == runs[i].2 && parts[i].1@.len() == runs[i].1
}

proof fn rendered_count<K>(runs: Runs<K>, parts: Seq<(bool, &str)>, n: int)
    requires aligned(runs, parts), 0 <= n <= runs.len(),
    ensures crate::visible::rendered(parts, n).len() == count(runs, n),
    decreases n,
{
    if n > 0 {
        rendered_count(runs, parts, n-1);
        assert(parts[n-1].0 == runs[n-1].2);
    }
}

proof fn rendered_scalar<K>(runs: Runs<K>, parts: Seq<(bool, &str)>, i: int, local: int, n: int)
    requires aligned(runs, parts), 0 <= i < n <= runs.len(),
        runs[i].2, 0 <= local < runs[i].1,
    ensures crate::visible::rendered(parts, n)[count(runs, i) + local] == parts[i].1@[local],
    decreases n,
{
    rendered_count(runs, parts, n-1);
    assert(parts[i].0);
    if i < n-1 {
        monotone(runs, i+1, n-1);
        assert(count(runs, i+1) == count(runs, i) + runs[i].1);
        rendered_scalar(runs, parts, i, local, n-1);
    }
}

pub(super) fn materialize(runs: &[(ElementId, usize, bool)], parts: Vec<(bool, &str)>)
    -> (out: (Vec<(ElementId, usize)>, String))
    requires aligned(runs@, parts@),
        forall|j: int| 0 <= j < runs.len() ==> bounded((#[trigger] runs@[j]).0, runs@[j].1),
    ensures length(out.0@) == out.1@.len() <= usize::MAX, crate::visible::indexed(out.0@),
        out.0.len() == runs.len(),
        forall|j: int| 0 <= j < runs.len() ==> (#[trigger] out.0@[j]).0 == runs@[j].0
            && out.0@[j].1 == count(runs@, j+1),
        out.1@ == crate::visible::rendered(parts@, parts.len() as int),
        forall|i: int, local: int| 0 <= i < runs.len() && runs@[i].2 && 0 <= local < runs@[i].1
            ==> out.1@[count(runs@, i) + local] == (#[trigger] parts@[i].1@[local]),
{
    let n = parts.len();
    let text = crate::visible::render(parts.into_iter(), n);
    let bytes = text.as_str().as_bytes().len();
    proof {
        crate::typing::scalar_bound(text@);
        assert(text@.len() <= bytes);
        rendered_count(runs@, parts@, n as int);
        assert forall|i: int, local: int| 0 <= i < runs.len() && runs@[i].2 && 0 <= local < runs@[i].1
            implies text@[count(runs@, i) + local] == (#[trigger] parts@[i].1@[local]) by {
            rendered_scalar(runs@, parts@, i, local, n as int);
        }
    }
    let order = build_index(runs);
    (order, text)
}
}

verus! {
// Once a split has completed, no run straddles the split point.
spec fn separated(key: ElementId, len: usize, cut: ElementId) -> bool {
    key.insertion != cut.insertion || cut.character <= key.character
        || key.character + len <= cut.character
}

// Membership of a run key in the inclusive interval used by UnionString::delete.
// Both endpoints belong to one insertion, so other insertions cannot be selected.
spec fn selected(key: ElementId, first: ElementId, last: ElementId) -> bool {
    key.insertion == first.insertion && first.character <= key.character <= last.character
}

fn deletion_cuts(span: &element::ElementSpan, key: ElementId, len: usize, local: usize)
    -> (out: (ElementId, Option<ElementId>))
    requires span.first.character <= span.last, bounded(key, len), local < len,
    ensures out.0.insertion == span.first.insertion, out.0.character == span.last,
        out.1.is_none() == (span.last == u32::MAX),
        out.1.is_some() ==> out.1.unwrap().insertion == span.first.insertion
            && out.1.unwrap().character == span.last + 1,
        separated(key, len, span.first) && (out.1.is_some() ==> separated(key, len, out.1.unwrap()))
            ==> (selected(key, span.first, out.0) == element::ids(*span).contains(ElementId {
                insertion: key.insertion, character: (key.character + local) as u32,
            })),
{
    let last = span.last_id();
    let next = element::successor(last);
    let id = element::at(key, local);
    proof {
        let ids = element::ids(*span);
        if separated(key, len, span.first) && (next.is_some() ==> separated(key, len, next.unwrap())) {
            if selected(key, span.first, last) {
                let i = id.character - span.first.character;
                assert(0 <= i < ids.len());
                assert(ids[i] == id);
                assert(ids.contains(id));
            } else if ids.contains(id) {
                let i = choose|i: int| 0 <= i < ids.len() && ids[i] == id;
                assert(span.first.character <= id.character <= span.last);
                assert(false);
            }
        }
    }
    (last, next)
}
}

verus! {
// Compare the traversal stack after one original visit with the stack
// after visiting both halves. Pending siblings can be arbitrary.
fn split_traversal(
    pending: &mut Vec<ElementId>, children: &mut Vec<ElementId>, first: ElementId,
    text: &mut String, len: usize, cut: usize, shown: bool, order: &mut Vec<(ElementId, usize)>,
)
    requires bounded(first, len), 0 < cut < len, old(text)@.len() == len,
        sorted(old(order)@), length(old(order)@) + (if shown { len as nat } else { 0nat }) <= usize::MAX,
    ensures final(pending)@ == old(pending)@ + old(children)@,
        final(text)@ == old(text)@.take(cut as int),
        sorted(final(order)@),
        length(final(order)@) == length(old(order)@) + (if shown { len as nat } else { 0nat }),
        final(order)@ == old(order)@.push((first,
            (length(old(order)@) + if shown { cut as int } else { 0int }) as usize))
            .push((final(children)@[0], length(final(order)@) as usize)),
        final(children)@.len() == 1,
        final(children)@[0].insertion == first.insertion,
        final(children)@[0].character == first.character + cut,
{
    let right = element::at(first, cut);
    let (left_len, suffix, right_len) = element::split_text(text, len, first, right);
    let inherited = element::split_children(children, right);
    append(order, first, left_len, shown);
    element::schedule(pending, children);
    let next = pending.pop().unwrap();
    proof {
        assert(next == right);
        assert(pending@ =~= old(pending)@);
        assert(text@ + suffix@ =~= old(text)@);
    }
    append(order, next, right_len, shown);
    element::schedule(pending, &inherited);
}
}

verus! {
// A tail insertion leaves the traversal prefix intact. Compare resuming
// there with a full rebuild when the remaining runs agree in both walks.
fn tail_update<K: Copy>(runs: &[(K, usize, bool)], mut order: Vec<(K, usize)>)
    -> (out: Vec<(K, usize)>)
    requires count(runs@, runs.len() as int) <= usize::MAX,
        order.len() <= runs.len(),
        forall|j: int| 0 <= j < order.len() ==> (#[trigger] order@[j]).0 == runs@[j].0
            && order@[j].1 == count(runs@, j+1),
    ensures sorted(out@), out@.take(order.len() as int) == order@,
        out.len() == runs.len(), length(out@) == count(runs@, runs.len() as int),
        forall|j: int| 0 <= j < runs.len() ==> (#[trigger] out@[j]).0 == runs@[j].0
            && out@[j].1 == count(runs@, j+1),
{
    let rebuilt = build(runs);
    let mut i = order.len();
    proof {
        assert(order@ =~= rebuilt@.take(i as int));
        assert(sorted(order@));
        if i > 0 { assert(order@[i-1].1 == count(runs@, i as int)); }
    }
    while i < runs.len()
        invariant
            count(runs@, runs.len() as int) <= usize::MAX,
            rebuilt.len() == runs.len(), sorted(order@), i == order.len() <= runs.len(),
            order@ == rebuilt@.take(i as int), length(order@) == count(runs@, i as int),
            forall|j: int| 0 <= j < runs.len() ==> (#[trigger] rebuilt@[j]).0 == runs@[j].0
                && rebuilt@[j].1 == count(runs@, j+1),
        decreases runs.len() - i,
    {
        let (key, len, shown) = runs[i];
        proof { monotone(runs@, i+1, runs.len() as int); }
        append(&mut order, key, len, shown);
        proof {
            assert(rebuilt@[i as int].1 == count(runs@, i+1));
            assert(order@ =~= rebuilt@.take(i+1));
        }
        i += 1;
    }
    proof { assert(order@ =~= rebuilt@); }
    order
}
}

verus! {
spec fn unique_tail(runs: Runs<ElementId>) -> bool {
    let (key, len, _) = runs.last();
    forall|i: int| 0 <= i < runs.len() - 1 && (#[trigger] runs[i]).0.insertion == key.insertion ==>
        runs[i].0.character + runs[i].1 <= key.character + len - 1
        || key.character + len <= runs[i].0.character
}

proof fn empty_spans(spans: Seq<element::ElementSpan>)
    requires element::valid(spans), element::expand(spans).len() == 0,
    ensures spans.len() == 0,
{
    if spans.len() > 0 {
        assert(spans[spans.len()-1].first.character <= spans.last().last);
        assert(element::ids(spans.last()).len() > 0);
    }
}

fn head_tail_guard(runs: &[(ElementId, usize, bool)], start: usize, end: usize, text: String)
    -> (fast: bool)
    requires start <= end <= count(runs@, runs.len() as int) <= usize::MAX,
        runs.len() > 0 ==> unique_tail(runs@),
        forall|j: int| 0 <= j < runs.len() ==> 0 < (#[trigger] runs@[j]).1
            && bounded(runs@[j].0, runs@[j].1),
    ensures fast == (start == end && end == count(runs@, runs.len() as int)
        && (runs.len() == 0 || runs@.last().2)),
{
    let order = build_index(runs);
    let edit = crate::visible::head_replace(&order, start..end, text).unwrap();
    let element::TextEdit::Replace { insert_after, deletes, .. } = edit else {
        proof { assert(false); }
        return false;
    };
    proof {
        if start == end { empty_spans(deletes@); }
        assert((deletes.len() == 0) == (start == end));
    }
    let Some(&(key, len, shown)) = runs.last() else {
        return element::extends_tail(None, insert_after, &deletes);
    };
    let fast = element::extends_tail(Some((key, len)), insert_after, &deletes);
    proof {
        let n = runs.len() as int;
        assert(runs@[n-1] == (key, len, shown));
        assert(count(runs@, n) == count(runs@, n-1) + if shown { len as int } else { 0int });
        if start > 0 {
            let id = insert_after.unwrap();
            let j = choose|j: int| 0 <= j < order.len()
                && crate::visible::begin(order@, j) <= start-1 < (#[trigger] order@[j]).1
                && id.insertion == order@[j].0.insertion
                && id.character == order@[j].0.character + (start-1 - crate::visible::begin(order@, j));
            assert(crate::visible::begin(order@, j) == count(runs@, j));
            assert(order@[j].1 == count(runs@, j+1));
            if j < n-1 {
                monotone(runs@, j+1, n-1);
                assert(id.character < runs@[j].0.character + runs@[j].1);
                assert(!fast);
            }
        }
    }
    fast
}
}

verus! {
spec fn disjoint_runs(runs: Runs<ElementId>) -> bool {
    forall|i: int, j: int| 0 <= i < j < runs.len()
        && (#[trigger] runs[i]).0.insertion == (#[trigger] runs[j]).0.insertion ==>
        runs[i].0.character + runs[i].1 <= runs[j].0.character
        || runs[j].0.character + runs[j].1 <= runs[i].0.character
}

spec fn before_start(runs: Runs<ElementId>, insertion: OperationId, start: int) -> bool {
    forall|i: int| 0 <= i < runs.len() && (#[trigger] runs[i]).0.insertion == insertion ==>
        runs[i].0.character + runs[i].1 <= start
}

proof fn extend_disjoint(runs: Runs<ElementId>, first: ElementId, len: usize, shown: bool)
    requires disjoint_runs(runs), before_start(runs, first.insertion, first.character as int),
    ensures disjoint_runs(runs.push((first, len, shown))),
        before_start(runs.push((first, len, shown)), first.insertion, first.character + len),
{
    let next = runs.push((first, len, shown));
    assert forall|i: int, j: int| 0 <= i < j < next.len()
        && (#[trigger] next[i]).0.insertion == (#[trigger] next[j]).0.insertion implies
        next[i].0.character + next[i].1 <= next[j].0.character
        || next[j].0.character + next[j].1 <= next[i].0.character by {
        assert(next[i] == runs[i]);
        if j < runs.len() { assert(next[j] == runs[j]); }
    }
    assert forall|i: int| 0 <= i < next.len() && (#[trigger] next[i]).0.insertion == first.insertion
        implies next[i].0.character + next[i].1 <= first.character + len by {
        if i < runs.len() { assert(next[i] == runs[i]); }
    }
}

proof fn tail_from_disjoint(runs: Runs<ElementId>)
    requires disjoint_runs(runs), runs.len() > 0, runs.last().1 > 0,
    ensures unique_tail(runs),
{
    let n = runs.len() - 1;
    let (key, len, _) = runs[n];
    assert forall|i: int| 0 <= i < n && (#[trigger] runs[i]).0.insertion == key.insertion implies
        runs[i].0.character + runs[i].1 <= key.character + len - 1
        || key.character + len <= runs[i].0.character by {
        assert(runs[i].0.insertion == runs[n].0.insertion);
    }
}

// Follow the insertion loop and compare each scalar with the original
// text and its absolute ID before handing the chunk to the run map.
fn insertion_chunks(insertion: OperationId, text: &str, shown: bool,
    runs: &mut Vec<(ElementId, usize, bool)>, prior: Ghost<Set<OperationId>>,
) -> (result: Option<String>)
    requires disjoint_runs(old(runs)@), !prior@.contains(insertion),
        forall|i: int| 0 <= i < old(runs)@.len() ==> prior@.contains((#[trigger] old(runs)@[i]).0.insertion),
    ensures result.is_some() == (text@.len() <= u32::MAX as int + 1),
        result.is_some() ==> result.unwrap()@ == text@,
        result.is_none() ==> final(runs)@ == old(runs)@,
        final(runs)@.take(old(runs)@.len() as int) == old(runs)@,
        disjoint_runs(final(runs)@),
        result.is_some() && text@.len() > 0 ==> unique_tail(final(runs)@),
        forall|i: int| 0 <= i < final(runs)@.len() ==>
            prior@.insert(insertion).contains((#[trigger] final(runs)@[i]).0.insertion),
{
    let total = text.chars().count();
    if !element::fits(total) { return None; }
    let base = ElementId { insertion, character: 0 };
    let mut rest = text;
    let mut start = 0;
    let mut joined = String::new();
    let ghost mut expected = base;
    proof {
        assert(before_start(runs@, insertion, 0));
        assert(runs@.take(old(runs)@.len() as int) =~= old(runs)@);
    }
    while !rest.is_empty()
        invariant
            disjoint_runs(runs@), before_start(runs@, insertion, start as int),
            old(runs)@.len() <= runs@.len(), runs@.take(old(runs)@.len() as int) == old(runs)@,
            start > 0 ==> runs@.len() > 0 && runs@.last().1 > 0,
            forall|i: int| 0 <= i < runs@.len() ==>
                prior@.insert(insertion).contains((#[trigger] runs@[i]).0.insertion),
            total == text@.len() <= u32::MAX as int + 1, start <= total,
            base.insertion == insertion, base.character == 0,
            rest@ == text@.skip(start as int), joined@ == text@.take(start as int),
            start < total ==> expected.insertion == insertion && expected.character == start,
        decreases total - start,
    {
        let part = element::chunk(rest, base, start);
        proof {
            assert(part.first == expected);
            extend_disjoint(runs@, part.first, part.len, shown);
            assert(bounded(part.first, part.len));
            assert forall|i: int| 0 <= i < part.len implies
                (#[trigger] part.text@[i]) == text@[start+i]
                && part.first.character + i == start+i by {};
            if part.rest@.len() > 0 { expected = part.children@[0]; }
            assert(part.rest@ =~= text@.skip(start + part.len));
        }
        runs.push((part.first, part.len, shown));
        proof { assert(runs@.take(old(runs)@.len() as int) =~= old(runs)@); }
        joined.push_str(part.text);
        proof { assert(joined@ =~= text@.take(start + part.len)); }
        start += part.len;
        rest = part.rest;
    }
    proof {
        assert(joined@ =~= text@);
        if start > 0 { tail_from_disjoint(runs@); }
    }
    Some(joined)
}
}

verus! {
// Replay any finite sequence of fresh insertion IDs, including hidden
// insertions. The log supplies the freshness premise at each step.
spec fn recorded(ops: Seq<(OperationId, &str, bool)>, id: OperationId) -> bool {
    exists|i: int| 0 <= i < ops.len() && (#[trigger] ops[i]).0 == id
}

fn chunk_sequence(ops: &[(OperationId, &str, bool)]) -> (runs: Vec<(ElementId, usize, bool)>)
    requires
        forall|i: int| 0 <= i < ops.len() ==> (#[trigger] ops@[i]).1@.len() <= u32::MAX as int + 1,
        forall|i: int, j: int| 0 <= i < j < ops.len() ==>
            (#[trigger] ops@[i]).0 != (#[trigger] ops@[j]).0,
    ensures disjoint_runs(runs@),
        forall|k: int| 0 <= k < runs.len() ==> recorded(ops@, (#[trigger] runs@[k]).0.insertion),
{
    let mut runs = Vec::<(ElementId, usize, bool)>::new();
    let mut i = 0;
    let ghost mut prior = Set::<OperationId>::empty();
    while i < ops.len()
        invariant
            i <= ops.len(), disjoint_runs(runs@),
            forall|i: int| 0 <= i < ops.len() ==> (#[trigger] ops@[i]).1@.len() <= u32::MAX as int + 1,
            forall|i: int, j: int| 0 <= i < j < ops.len() ==>
                (#[trigger] ops@[i]).0 != (#[trigger] ops@[j]).0,
            forall|k: int| 0 <= k < runs.len() ==> prior.contains((#[trigger] runs@[k]).0.insertion),
            forall|id: OperationId| prior.contains(id) ==> exists|j: int| 0 <= j < i
                && (#[trigger] ops@[j]).0 == id,
        decreases ops.len() - i,
    {
        let (id, text, shown) = ops[i];
        proof {
            if prior.contains(id) {
                let j = choose|j: int| 0 <= j < i && (#[trigger] ops@[j]).0 == id;
                assert(ops@[j].0 != ops@[i as int].0);
            }
        }
        let _joined = insertion_chunks(id, text, shown, &mut runs, Ghost(prior)).unwrap();
        proof {
            assert forall|x: OperationId| prior.insert(id).contains(x) implies
                exists|j: int| 0 <= j < i+1 && (#[trigger] ops@[j]).0 == x by {
                if x == id { assert(ops@[i as int].0 == x); }
                else {
                    let j = choose|j: int| 0 <= j < i && (#[trigger] ops@[j]).0 == x;
                    assert(j < i+1);
                }
            }
            prior = prior.insert(id);
        }
        i += 1;
    }
    runs
}
}

use crate::record_index;
use std::collections::BTreeMap;
use vstd::laws_cmp::{obeys_cmp, obeys_cmp_concrete_eq};

verus! {
// Each boolean is the callback outcome for a previously unseen ID.
// A failed attempt leaves the ID available to a later retry.
fn accepted_insertions<'a>(attempts: &[(OperationId, &'a str, bool, bool)])
    -> (accepted: Vec<(OperationId, &'a str, bool)>)
    requires obeys_cmp::<OperationId>(), obeys_cmp_concrete_eq::<OperationId>(),
    ensures
        forall|i: int| 0 <= i < accepted.len() ==> (#[trigger] accepted@[i]).1@.len() <= u32::MAX as int + 1,
        forall|i: int, j: int| 0 <= i < j < accepted.len() ==>
            (#[trigger] accepted@[i]).0 != (#[trigger] accepted@[j]).0,
{
    let mut index = BTreeMap::<OperationId, usize>::new();
    let mut records = Vec::<(OperationId, &str, bool)>::new();
    let mut i = 0;
    while i < attempts.len()
        invariant
            i <= attempts.len(), record_index::valid(&index, records.len() as int),
            forall|j: int| 0 <= j < records.len() ==> {
                let id = (#[trigger] records@[j]).0;
                &&& index@.contains_key(id) && index@[id] == j
                &&& records@[j].1@.len() <= u32::MAX as int + 1
            },
        decreases attempts.len() - i,
    {
        let (id, text, shown, success) = attempts[i];
        let existing = record_index::lookup(&index, &records, &id);
        let record = (id, text, shown);
        let decision = record_index::apply_new(existing, &record, || -> (r: Result<(), ()>)
            ensures r.is_ok() == (success && text@.len() <= u32::MAX as int + 1),
        {
            if success && element::fits(text.chars().count()) { Ok(()) } else { Err(()) }
        });
        if let record_index::Admission::Attempted(Ok(())) = decision {
            let ghost previous = records@;
            record_index::commit(&mut index, &mut records, id, record);
            proof {
                assert forall|j: int| 0 <= j < records.len() implies {
                    let key = (#[trigger] records@[j]).0;
                    &&& index@.contains_key(key) && index@[key] == j
                    &&& records@[j].1@.len() <= u32::MAX as int + 1
                } by {
                    if j < previous.len() {
                        assert(previous[j].0 != id);
                    }
                }
            }
        }
        i += 1;
    }
    records
}

fn replay_insertions(attempts: &[(OperationId, &str, bool, bool)])
    -> (runs: Vec<(ElementId, usize, bool)>)
    requires obeys_cmp::<OperationId>(), obeys_cmp_concrete_eq::<OperationId>(),
    ensures disjoint_runs(runs@),
{
    let accepted = accepted_insertions(attempts);
    chunk_sequence(&accepted)
}
}

use crate::element::{TextEdit, TextOperation};
use vstd::std_specs::cmp::PartialEqSpec;

verus! {
spec fn same_record(a: TextOperation, b: TextOperation) -> bool {
    a.id == b.id && a.timestamp == b.timestamp && match (a.edit, b.edit) {
        (TextEdit::Replace { insert_after: x, deletes: d, text: s },
         TextEdit::Replace { insert_after: y, deletes: e, text: t }) =>
            x == y && d@ == e@ && s@ == t@,
        (TextEdit::SetUndone { targets: x, undone: u },
         TextEdit::SetUndone { targets: y, undone: v }) => x@ == y@ && u == v,
        _ => false,
    }
}

proof fn record_equality(a: TextOperation, b: TextOperation)
    ensures a.eq_spec(&b) == same_record(a, b),
{
    match (a.edit, b.edit) {
        (TextEdit::Replace { insert_after: x, deletes: d, .. },
         TextEdit::Replace { insert_after: y, deletes: e, .. }) => {
            assert(x.eq_spec(&y) == (x == y));
            if d.eq_spec(&e) { assert(d@ =~= e@); }
            if d@ == e@ { assert(d.eq_spec(&e)); }
        },
        (TextEdit::SetUndone { targets: x, .. },
         TextEdit::SetUndone { targets: y, .. }) => {
            if x.eq_spec(&y) {
                assert forall|i: int| 0 <= i < x.len() implies x@[i] == y@[i] by {
                    assert(x@[i].eq_spec(&y@[i]));
                    assert(x@[i].writer@ =~= y@[i].writer@);
                    assert(x@[i].writer =~= y@[i].writer);
                }
                assert(x@ =~= y@);
            }
            if x@ == y@ { assert(x.eq_spec(&y)); }
        },
        _ => {},
    }
}

fn duplicate(prior: &TextOperation, incoming: &TextOperation) -> (same: bool)
    ensures same == same_record(*prior, *incoming),
{
    proof { record_equality(*prior, *incoming); }
    let decision = record_index::apply_new(Some(prior), incoming, || -> Result<(), ()>
        requires false,
    { Ok(()) });
    match decision {
        record_index::Admission::Duplicate => true,
        record_index::Admission::Conflict => false,
        record_index::Admission::Attempted(_) => { proof { assert(false); } false },
    }
}
}
