use super::{NodeKind, OperationId, TextEdit};
use crate::collaboration::ElementSpan;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocumentOperation {
    pub(crate) id: OperationId,
    /// The most recent observed update from each writer at the origin.
    pub(crate) dependencies: Vec<OperationId>,
    pub(crate) edit: DocumentEdit,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum DocumentEdit {
    Patch(Vec<NodeEdit>),
    SetUndone {
        targets: Vec<OperationId>,
        undone: bool,
    },
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Clone, Debug, Eq)]
pub(crate) enum NodeEdit {
    Kind {
        node: OperationId,
        kind: NodeKind,
    },
    Place {
        node: OperationId,
        parent: Option<OperationId>,
        after: Option<OperationId>,
    },
    Remove(OperationId),
    /// The source scalars were copied into this patch’s insertion at `offset` in `to`.
    Relocate {
        from: OperationId,
        to: OperationId,
        source: ElementSpan,
        offset: u32,
    },
    Text {
        node: OperationId,
        edit: TextEdit,
    },
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl PartialEq for NodeEdit {
    fn eq(&self, other: &Self) -> bool {
        let result = match (self, other) {
            (Self::Kind { node: a, kind: x }, Self::Kind { node: b, kind: y }) =>
                a == b && x == y,
            (Self::Place { node: a, parent: p, after: s },
             Self::Place { node: b, parent: q, after: t }) =>
                a == b && p == q && s == t,
            (Self::Remove(a), Self::Remove(b)) => a == b,
            (Self::Relocate { from: a, to: b, source: x, offset: i },
             Self::Relocate { from: c, to: d, source: y, offset: j }) =>
                a == c && b == d && x == y && i == j,
            (Self::Text { node: a, edit: x }, Self::Text { node: b, edit: y }) =>
                a == b && x == y,
            (Self::Kind { .. } | Self::Place { .. } | Self::Remove(_)
                | Self::Relocate { .. } | Self::Text { .. }, _) => false,
        };
        #[cfg(verus_keep_ghost)]
        proof! { assert(result == self.eq_spec(other)); }
        result
    }
}

#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::PartialEqSpec;

#[cfg(verus_keep_ghost)]
verus! {
impl vstd::std_specs::cmp::PartialEqSpecImpl for DocumentOperation {
    open spec fn obeys_eq_spec() -> bool { true }
    closed spec fn eq_spec(&self, other: &Self) -> bool {
        self.id == other.id && PartialEqSpec::eq_spec(&self.dependencies, &other.dependencies)
            && PartialEqSpec::eq_spec(&self.edit, &other.edit)
    }
}

impl vstd::std_specs::cmp::PartialEqSpecImpl for DocumentEdit {
    open spec fn obeys_eq_spec() -> bool { true }
    closed spec fn eq_spec(&self, other: &Self) -> bool {
        match (self, other) {
            (DocumentEdit::Patch(x), DocumentEdit::Patch(y)) => PartialEqSpec::eq_spec(x, y),
            (DocumentEdit::SetUndone { targets: x, undone: u },
             DocumentEdit::SetUndone { targets: y, undone: v }) => PartialEqSpec::eq_spec(x, y) && u == v,
            _ => false,
        }
    }
}

impl vstd::std_specs::cmp::PartialEqSpecImpl for NodeEdit {
    open spec fn obeys_eq_spec() -> bool { true }
    closed spec fn eq_spec(&self, other: &Self) -> bool {
        match (self, other) {
            (NodeEdit::Kind { node: a, kind: x }, NodeEdit::Kind { node: b, kind: y }) =>
                a == b && PartialEqSpec::eq_spec(x, y),
            (NodeEdit::Place { node: a, parent: p, after: s },
             NodeEdit::Place { node: b, parent: q, after: t }) =>
                a == b && *p == *q && *s == *t,
            (NodeEdit::Remove(a), NodeEdit::Remove(b)) => a == b,
            (NodeEdit::Relocate { from: a, to: b, source: x, offset: i },
             NodeEdit::Relocate { from: c, to: d, source: y, offset: j }) =>
                a == c && b == d && PartialEqSpec::eq_spec(x, y) && i == j,
            (NodeEdit::Text { node: a, edit: x }, NodeEdit::Text { node: b, edit: y }) =>
                a == b && PartialEqSpec::eq_spec(x, y),
            _ => false,
        }
    }
}

pub(crate) proof fn undo_fields(a: DocumentOperation, b: DocumentOperation)
    requires b.edit is SetUndone,
    ensures a.eq_spec(&b) == (a.id == b.id && a.dependencies.eq_spec(&b.dependencies)
        && match (a.edit, b.edit) {
            (DocumentEdit::SetUndone { targets: x, undone: u },
             DocumentEdit::SetUndone { targets: y, undone: v }) => x.eq_spec(&y) && u == v,
            _ => false,
        }),
{}
}
