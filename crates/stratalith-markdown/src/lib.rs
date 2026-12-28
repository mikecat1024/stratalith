//! Configure Markdown syntax for parsing, editing and serialization.
//!
//! The default `commonmark` feature provides [CommonMark](https://commonmark.org/)
//! rules and convenience functions. The default `gfm` feature also exposes
//! `plugins::Gfm`, which registers CommonMark and GitHub extensions together.
//! Disable default features to use only your
//! own rules. In either configuration, [Markdown::from_rules] uses exactly the
//! rules supplied by the caller.
#![cfg_attr(
    feature = "commonmark",
    doc = r##"
```
use stratalith_markdown::{Markdown, plugins::CommonMark};
let md = Markdown::builder().plugin(CommonMark).build()?;
let source = "# Editor\n\n- **Hello *world***";

let doc = md.parse(source)?;
let output = md.serialize(&doc)?;

assert_eq!(output, format!("{source}\n"));
# Ok::<(), stratalith_markdown::MarkdownError>(())
```
"##
)]

pub use stratalith_markdown_core::*;

#[cfg(feature = "commonmark")]
pub mod plugins {
    pub use stratalith_commonmark::CommonMark;
    #[cfg(feature = "gfm")]
    pub use stratalith_gfm::Gfm;
}

#[cfg(feature = "commonmark")]
mod defaults;
#[cfg(feature = "commonmark")]
pub use defaults::{parse, paste_command, serialize, serialize_fragment, serialize_selection};
#[cfg(feature = "commonmark")]
pub use stratalith_commonmark::{self as commonmark, COMMONMARK_BLOCKS, COMMONMARK_INLINES};

#[cfg(all(test, feature = "commonmark"))]
mod spec;
