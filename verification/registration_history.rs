// Relate the actual BTreeMap registration loop to the history helpers.
// This harness isolates ID allocation from attachment and deletion.
use crate::element::{self, ElementId, OperationId, TextEdit, TextOperation};
use crate::first_success::{advance, eligible, empty, inserted, selected};
use crate::record_index::{self, Admission};
use crate::registration::{complete, covered, finish, fresh, piece, prefix};
use crate::run::{self, Run};
use crate::run_map::{Runs, layout, owner};
use std::collections::BTreeMap;
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

verus! {
type Log = Map<OperationId, TextOperation>;

spec fn registered(m: Runs, log: Log) -> bool {
    &&& layout(m)
    &&& forall|k: ElementId| #[trigger] m.contains_key(k) ==> {
        let op = log[k.insertion];
        &&& log.contains_key(k.insertion)
        &&& piece(k, m[k], inserted(op), op.timestamp)
    }
    &&& forall|id: ElementId| log.contains_key(id.insertion)
        && id.character < inserted(log[id.insertion]).len() ==> #[trigger] covered(m, id)
}

proof fn extend_log(before: Runs, after: Runs, log: Log, op: TextOperation)
    requires registered(before, log), !log.contains_key(op.id),
        prefix(before, after, op.id, inserted(op), op.timestamp, inserted(op).len() as int),
    ensures registered(after, log.insert(op.id, op)),
{
    let next = log.insert(op.id, op);
    assert forall|k: ElementId| #[trigger] after.contains_key(k) implies {
        let record = next[k.insertion];
        &&& next.contains_key(k.insertion)
        &&& piece(k, after[k], inserted(record), record.timestamp)
    } by {
        if k.insertion != op.id { assert(before.contains_key(k)); }
    }
    assert forall|id: ElementId| next.contains_key(id.insertion)
        && id.character < inserted(next[id.insertion]).len() implies #[trigger] covered(after, id) by {
        if id.insertion != op.id {
            assert(covered(before, id));
            let k = choose|k: ElementId| #[trigger] owner(before, k, id);
            assert(owner(after, k, id));
        }
    }
}

// Recover a registration postcondition even after later insertions.
// Its old entries are precisely the keys belonging to other operations.
proof fn recover(m: Runs, log: Log, id: OperationId)
    requires registered(m, log), log.contains_key(id),
    ensures complete(m, id, inserted(log[id])),
{
    let old = Map::new(m.dom().filter(|k: ElementId| k.insertion != id), |k| m[k]);
    let text = inserted(log[id]);
    assert(prefix(old, m, id, text, log[id].timestamp, text.len() as int));
    finish(old, m, id, text, log[id].timestamp);
}

fn replay<'a>(attempts: &[(&'a TextOperation, bool)])
    -> (out: (BTreeMap<ElementId, Run>, Ghost<Log>))
    ensures selected(attempts@, attempts.len() as int, out.1@), registered(out.0@, out.1@),
        forall|id: OperationId| #[trigger] out.1@.contains_key(id)
            ==> complete(out.0@, id, inserted(out.1@[id])),
{
    proof {
        crate::operation_order::order_laws();
        empty(attempts@);
    }
    let mut index = BTreeMap::<OperationId, usize>::new();
    let mut records = Vec::<&TextOperation>::new();
    let mut runs = BTreeMap::<ElementId, Run>::new();
    let ghost mut log = Log::empty();
    let mut i = 0;
    while i < attempts.len()
        invariant
            i <= attempts.len(), selected(attempts@, i as int, log),
            record_index::valid(&index, records.len() as int),
            index@.dom() == log.dom(), btree_map_wf(&runs), registered(runs@, log),
            forall|id: OperationId| #[trigger] index@.contains_key(id)
                ==> *records@[index@[id] as int] == log[id],
        decreases attempts.len() - i,
    {
        let (op, valid) = attempts[i];
        let text = match &op.edit {
            TextEdit::Replace { text, .. } => text.as_str(),
            TextEdit::SetUndone { .. } => "",
        };
        proof {
            reveal_strlit("");
            assert(text@ =~= inserted(*op));
            advance(attempts@, i as int, log);
        }
        let existing = record_index::lookup(&index, &records, &op.id);
        let decision = record_index::apply_new(existing, &op, || -> (r: Result<(), ()>)
            ensures r.is_ok() == (valid && text@.len() <= u32::MAX as int + 1),
        {
            if valid && element::fits(text.chars().count()) { Ok(()) } else { Err(()) }
        });
        if let Admission::Attempted(Ok(())) = decision {
            let ghost before = runs@;
            proof {
                assert(eligible(attempts@[i as int]));
                assert(!log.contains_key(op.id));
                assert(fresh(before, op.id));
            }
            let base = ElementId { insertion: op.id, character: 0 };
            run::register(&mut runs, base, op.timestamp, text);
            record_index::commit(&mut index, &mut records, op.id, op);
            proof {
                extend_log(before, runs@, log, *op);
                log = log.insert(op.id, *op);
                assert(index@.dom() =~= log.dom());
            }
        } else {
            proof { assert(log.contains_key(op.id) || !eligible(attempts@[i as int])); }
        }
        i += 1;
    }
    proof {
        assert forall|id: OperationId| #[trigger] log.contains_key(id)
            implies complete(runs@, id, inserted(log[id])) by {
            recover(runs@, log, id);
        }
    }
    (runs, Ghost(log))
}
}
