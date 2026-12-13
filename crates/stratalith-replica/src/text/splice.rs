use std::ops::Range;

/// One replacement in the base revision's Unicode scalar coordinates.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TextSplice {
    pub range: Range<usize>,
    pub insert: String,
}
