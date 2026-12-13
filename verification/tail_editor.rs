use super::*;

verus! {
// An end insertion uses the same request for staging and replica mutation.
fn direct_append<H: EditHandler>(
    doc: &Document, start: TextBlockPosition, input: String,
    runs: &mut std::collections::BTreeMap<ElementId, crate::run::Run>, roots: &mut Vec<ElementId>,
    groups: &crate::undo::UndoneGroups<OperationId, (u64, OperationId)>, id: OperationId, timestamp: u64,
) -> (out: (State, String))
    requires sound(*doc), code_node(*doc, start.block),
        start.offset == plain::content(*doc, start.block).len(),
        0 < input@.len() <= u32::MAX as int + 1,
        btree_map_wf(old(runs)), crate::attachment::forest(old(runs)@, old(roots)@), groups.well_formed(),
        crate::registration::fresh(old(runs)@, id),
        crate::tail_request::visible_last(old(runs)@, old(roots)@, groups),
        crate::scalar_text::text(old(runs)@, old(roots)@, groups) == plain::content(*doc, start.block),
    ensures ready(out.0), splice_result(*doc, start, input, out.0),
        plain::content(out.0.0, start.block) == plain::content(*doc, start.block) + input@,
        btree_map_wf(final(runs)), crate::attachment::forest(final(runs)@, final(roots)@),
        crate::reindex::representable(final(runs)@, final(roots)@, groups),
        out.1@ == crate::scalar_text::text(final(runs)@, final(roots)@, groups),
        out.1@ == if groups.inactive(id) { plain::content(*doc, start.block) }
            else { plain::content(out.0.0, start.block) },
{
    proof {
        crate::scalar_index::exact(runs@, roots@, groups);
        assert(crate::replica_population::length(runs@, roots@, groups) == start.offset);
    }
    let (body, order) = crate::tail_query::read(runs, roots, groups);
    proof {
        let m = doc.arena.nodes@;
        let node = start.block;
        let d = choose|d: Map<u64, nat>| #[trigger] crate::forest::forest(m, d);
        assert(m.dom().len() > 0);
        assert(crate::traversal::advance(m, seq![node], false) =~= Seq::<NodeId>::empty());
        reveal_with_fuel(crate::cursor::pending_width, 2);
        assert(crate::cursor::subtree_width(m, node) == body@.len());
        assert(in_bounds(*doc, start));
    }
    let (preview, edit) = splice_request::<H>(doc, start, start, body.as_str(), input, &order);
    proof {
        reveal(splice_result);
        assert(preview.1.focus.offset == start.offset + input@.len());
        assert(body@.take(start.offset as int) =~= body@);
        assert(body@.skip(start.offset as int) =~= seq![]);
        assert(body@ + input@ + seq![] =~= body@ + input@);
        assert(body@ + seq![] =~= body@);
    }
    let op = crate::element::TextOperation { id, timestamp, edit };
    let result = crate::tail_query::apply(runs, roots, groups, order, &op);
    (preview, result)
}
}
