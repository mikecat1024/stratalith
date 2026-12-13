// Replay the committed insertions with their actual anchors. The record
// index is fixed, while each prefix covers only its earlier records.
use crate::attach;
use crate::attachment::{candidate, forest};
use crate::attachment_rank::{all_reachable, reachable};
use crate::attachment_values::{preserves, retained};
use crate::element::{ElementId, OperationId, TextEdit, TextOperation};
use crate::first_success::{anchor, anchored, inserted, selected};
use crate::registration::{complete, covered, fresh};
use crate::registration_history::{self, Log, causal};
use crate::run::Run;
use crate::run_map::{Runs, layout, owner, unique_owner};
use std::collections::BTreeMap;
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

verus! {
type Index = Map<OperationId, usize>;
type Tree = BTreeMap<ElementId, Run>;
type Entry = Option<(ElementId, usize)>;

spec fn agrees(m: Runs, log: Log, index: Index, n: int) -> bool {
    &&& forall|id: ElementId| #[trigger] covered(m, id) == (index.contains_key(id.insertion)
        && index[id.insertion] < n && id.character < inserted(log[id.insertion]).len())
    &&& forall|k: ElementId, id: ElementId| #[trigger] owner(m, k, id) ==> {
        let op = log[id.insertion];
        &&& log.contains_key(id.insertion)
        &&& m[k].timestamp == op.timestamp
        &&& m[k].deletions@.is_empty()
        &&& 0 <= id.character - k.character < m[k].text@.len()
        &&& id.character < inserted(op).len()
        &&& m[k].text@[id.character - k.character] == inserted(op)[id.character as int]
    }
}

proof fn extend(
    a: Runs, b: Runs, records: Seq<&TextOperation>, index: Index, log: Log, i: int,
)
    requires causal(records, index, log), 0 <= i < records.len(), agrees(a, log, index, i),
        layout(b),
        ({
            let op = *records[i];
            if inserted(op).len() == 0 { a == b } else {
                &&& preserves(a, b)
                &&& complete(b, op.id, inserted(op))
                &&& forall|k: ElementId| #[trigger] b.contains_key(k) && k.insertion == op.id
                    ==> b[k].timestamp == op.timestamp && b[k].deletions@.is_empty()
                &&& forall|id: ElementId| #[trigger] covered(b, id) == (covered(a, id)
                    || (id.insertion == op.id && id.character < inserted(op).len()))
            }
        }),
    ensures agrees(b, log, index, i+1),
{
    let op = *records[i];
    assert(index[op.id] == i);
    assert(op == log[op.id]);
    assert forall|id: ElementId| #[trigger] covered(b, id) == (index.contains_key(id.insertion)
        && index[id.insertion] < i+1 && id.character < inserted(log[id.insertion]).len()) by {
        if index.contains_key(id.insertion) && index[id.insertion] == i {
            assert(records[index[id.insertion] as int].id == id.insertion);
            assert(id.insertion == op.id);
        }
        if id.insertion != op.id { assert(covered(b, id) == covered(a, id)); }
    }
    assert forall|k: ElementId, id: ElementId| #[trigger] owner(b, k, id) implies {
        let record = log[id.insertion];
        &&& log.contains_key(id.insertion)
        &&& b[k].timestamp == record.timestamp
        &&& b[k].deletions@.is_empty()
        &&& 0 <= id.character - k.character < b[k].text@.len()
        &&& id.character < inserted(record).len()
        &&& b[k].text@[id.character - k.character] == inserted(record)[id.character as int]
    } by {
        assert(covered(b, id));
        if id.insertion != op.id && a != b {
            assert(covered(a, id));
            let p = choose|p: ElementId| #[trigger] owner(a, p, id);
            let q = choose|q: ElementId| #[trigger] retained(a, p, b, q, id);
            unique_owner(b, k, id);
            assert(k == q);
        }
    }
}

#[verifier::prophetic]
spec fn lookup<F: Fn(&Tree, ElementId) -> Entry>(read: F) -> bool {
    forall|m: &Tree, id: ElementId| btree_map_wf(m) && layout(m@) && covered(m@, id) ==> {
        &&& #[trigger] read.requires((m, id))
        &&& forall|entry: Entry| #[trigger] read.ensures((m, id), entry) ==> candidate(m@, id, entry)
    }
}
}

verus! {
fn replay<F: Fn(&Tree, ElementId) -> Entry>(attempts: &[(&TextOperation, bool)], read: F)
    -> (out: (Tree, Vec<ElementId>, Ghost<Log>))
    requires anchored(attempts@), lookup(read),
    ensures btree_map_wf(&out.0), forest(out.0@, out.1@), selected(attempts@, attempts.len() as int, out.2@),
        forall|k: ElementId| #[trigger] out.0@.contains_key(k) ==> reachable(out.0@, out.1@, k),
        forall|id: ElementId| #[trigger] covered(out.0@, id) == (out.2@.contains_key(id.insertion)
            && id.character < inserted(out.2@[id.insertion]).len()),
        forall|k: ElementId, id: ElementId| #[trigger] owner(out.0@, k, id) ==> {
            let op = out.2@[id.insertion];
            &&& out.2@.contains_key(id.insertion)
            &&& out.0@[k].timestamp == op.timestamp
            &&& out.0@[k].deletions@.is_empty()
            &&& out.0@[k].text@[id.character - k.character] == inserted(op)[id.character as int]
        },
{
    let (_, Ghost(log), records, index) = registration_history::replay(attempts);
    let mut runs = Tree::new();
    let mut roots = Vec::<ElementId>::new();
    proof { crate::attachment_rank::empty(); }
    let mut i = 0;
    while i < records.len()
        invariant i <= records.len(), lookup(read), causal(records@, index@, log),
            btree_map_wf(&runs), forest(runs@, roots@), agrees(runs@, log, index@, i as int),
        decreases records.len() - i,
    {
        let ghost before = runs@;
        let op = records[i];
        if let TextEdit::Replace { insert_after, text, .. } = &op.edit {
            if !text.is_empty() {
                proof {
                    assert(inserted(*op) == text@);
                    assert(anchor(*op) == *insert_after);
                    assert(index@[op.id] == i);
                    assert forall|k: ElementId| #[trigger] runs@.contains_key(k)
                        implies k.insertion != op.id by {
                        assert(crate::run::valid(k, runs@[k]));
                        assert(owner(runs@, k, k));
                        assert(covered(runs@, k));
                    }
                    assert(fresh(runs@, op.id));
                }
                let entry = match *insert_after {
                    Some(id) => {
                        proof { assert(covered(runs@, id)); }
                        let found = read(&runs, id);
                        proof {
                            assert(read.requires((&runs, id)));
                            assert(read.ensures((&runs, id), found));
                            assert(candidate(runs@, id, found));
                        }
                        found
                    }
                    None => None,
                };
                let first = ElementId { insertion: op.id, character: 0 };
                attach::insert(&mut runs, &mut roots, *insert_after, entry, first, op.timestamp, text.as_str());
            }
        }
        proof { extend(before, runs@, records@, index@, log, i as int); }
        i += 1;
    }
    proof {
        all_reachable(runs@, roots@);
        assert forall|id: ElementId| #[trigger] covered(runs@, id) == (log.contains_key(id.insertion)
            && id.character < inserted(log[id.insertion]).len()) by {
            if log.contains_key(id.insertion) { assert(index@.contains_key(id.insertion)); }
        }
    }
    (runs, roots, Ghost(log))
}
}

use crate::reindex::current;
use crate::replica_capacity;
use crate::replica_lookup::at;
use crate::replica_walk::keys;
use crate::undo::UndoneGroups;
use std::ops::Range;

verus! {
type Groups = UndoneGroups<OperationId, (u64, OperationId)>;

spec fn confirmed(log: Log, groups: &Groups, id: ElementId) -> bool {
    log.contains_key(id.insertion) && id.character < inserted(log[id.insertion]).len()
        && !groups.inactive(id.insertion)
}

proof fn origin(m: Runs, roots: Seq<ElementId>, log: Log, groups: &Groups, pos: int, id: ElementId)
    requires layout(m), at(m, keys(m, roots), current(m, groups), pos, id),
        covered(m, id) ==> log.contains_key(id.insertion)
            && id.character < inserted(log[id.insertion]).len(),
    ensures confirmed(log, groups, id),
{
    let all = keys(m, roots);
    let show = current(m, groups);
    let i = choose|i: int| 0 <= i < all.len() && show(all[i]) && #[trigger] owner(m, all[i], id)
        && pos == crate::replica_offsets::count(m, all, show, i) + id.character - all[i].character;
    assert(covered(m, id));
    assert(crate::run::valid(all[i], m[all[i]]));
}

// The supplied undo state controls visibility. The replay here, as above,
// applies only the insertion part of each accepted record.
fn prepare_after_replay<F: Fn(&Tree, ElementId) -> Entry>(
    attempts: &[(&TextOperation, bool)], read: F, groups: &Groups,
    offset: usize, range: Range<usize>, text: String,
) -> (out: (Option<ElementId>, Option<TextEdit>, Ghost<Log>))
    requires anchored(attempts@), lookup(read), groups.well_formed(),
        replica_capacity::total(attempts@, attempts.len() as int) <= usize::MAX,
    ensures
        selected(attempts@, attempts.len() as int, out.2@),
        out.0.is_some() ==> confirmed(out.2@, groups, out.0.unwrap()),
        out.1.is_some() ==> match out.1.unwrap() {
            TextEdit::Replace { insert_after, deletes, text: inserted_text } => {
                let ids = crate::element::expand(deletes@);
                &&& inserted_text == text
                &&& insert_after.is_some() == (range.start > 0)
                &&& insert_after.is_some() ==> confirmed(out.2@, groups, insert_after.unwrap())
                    && !ids.contains(insert_after.unwrap())
                &&& ids.len() == range.end - range.start && ids.no_duplicates()
                &&& forall|i: int| 0 <= i < ids.len() ==> confirmed(out.2@, groups, #[trigger] ids[i])
            },
            _ => false,
        },
{
    let (runs, roots, Ghost(log)) = replay(attempts, read);
    proof {
        replica_capacity::from_attempts(runs@, attempts@, log);
        replica_capacity::representable(runs@, roots@, groups);
    }
    let (point, edit) = crate::replica_queries::query(&runs, &roots, groups, offset, range.start..range.end, text);
    proof {
        if let Some(id) = point {
            origin(runs@, roots@, log, groups, offset as int, id);
        }
        if let Some(TextEdit::Replace { insert_after, deletes, .. }) = &edit {
            if let Some(id) = *insert_after {
                origin(runs@, roots@, log, groups, range.start - 1, id);
            }
            let ids = crate::element::expand(deletes@);
            assert forall|i: int| 0 <= i < ids.len() implies confirmed(log, groups, #[trigger] ids[i]) by {
                origin(runs@, roots@, log, groups, range.start + i, ids[i]);
            }
        }
    }
    (point, edit, Ghost(log))
}
}
