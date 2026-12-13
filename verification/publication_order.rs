use crate::{
    Selection,
    edit_group::{owned_history, recorded_owned},
    endpoint::SessionId,
    history_ids::{advance, ordered},
    publication::{Record, State, edge, trace},
    replay::issued,
    session_selection::owned,
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn valid(s: State, session: SessionId) -> bool {
    owned_history(s.0, session) && owned(s.1, session) && ordered(s.0, s.2.time())
}

proof fn prefix(
    a: State, dispatch: Selection, xs: Seq<Record>, rs: Seq<State>,
    session: SessionId, writer: [u8; 16], i: int,
)
    requires
        trace(a, dispatch, xs, rs), valid(a, session), owned(dispatch, session),
        forall|j: int| 0 <= j < xs.len() ==> owned((#[trigger] xs[j]).1, session)
            && xs[j].0 == issued(writer, a.2.time() + 1 + j)
            && a.2.time() + 1 + j <= u64::MAX,
        0 <= i < rs.len(),
    ensures valid(rs[i], session), rs[i].2.time() == a.2.time() + i,
    decreases i,
{
    if i > 0 {
        let j = i - 1;
        prefix(a, dispatch, xs, rs, session, writer, j);
        assert(edge(rs, dispatch, xs, j));
        let (id, after, at) = xs[j];
        let before = if j == 0 { dispatch } else { xs[j - 1].1 };
        assert(id.sequence == a.2.time() + i);
        assert(rs[i].2.time() == id.sequence);
        recorded_owned(rs[j].0, rs[i].0, id, before, after, at, session);
        advance(rs[j].0, rs[i].0, rs[j].2.time(), id, before, after, at);
    }
}

pub(crate) proof fn ordered_prefixes(
    a: State, dispatch: Selection, xs: Seq<Record>, rs: Seq<State>,
    session: SessionId, writer: [u8; 16],
)
    requires
        trace(a, dispatch, xs, rs), valid(a, session), owned(dispatch, session),
        forall|i: int| 0 <= i < xs.len() ==> owned((#[trigger] xs[i]).1, session)
            && xs[i].0 == issued(writer, a.2.time() + 1 + i)
            && a.2.time() + 1 + i <= u64::MAX,
    ensures forall|i: int| 0 <= i < rs.len() ==> valid(#[trigger] rs[i], session)
        && rs[i].2.time() == a.2.time() + i,
{
    assert forall|i: int| 0 <= i < rs.len() implies valid(#[trigger] rs[i], session)
        && rs[i].2.time() == a.2.time() + i by {
        prefix(a, dispatch, xs, rs, session, writer, i);
    }
}
}
