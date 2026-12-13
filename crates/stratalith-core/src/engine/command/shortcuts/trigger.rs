#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn is_marker(c: char) -> bool {
    c == ' ' || c == '-' || c == '*' || c == '_' || c == '`'
}

pub(crate) open spec fn triggers(text: Seq<char>) -> bool {
    exists|i: int| 0 <= i < text.len() && is_marker(#[trigger] text[i])
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == is_marker(c)))]
fn marker(c: char) -> bool {
    matches!(c, ' ' | '-' | '*' | '_' | '`')
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == triggers(text@)))]
pub(crate) fn may_trigger(text: &str) -> bool {
    text.chars().any(marker)
}
