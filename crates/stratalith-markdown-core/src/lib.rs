//! Markdown parsing, editing and serialization with caller-selected rules.
//! Use [Markdown::from_rules] to define a dialect. The stratalith-markdown
//! crate combines this engine with optional syntax plugins.

mod builder;
mod editing;
mod error;
mod extensions;
mod markdown;
mod parser;
mod punctuation;
mod serialize;

pub use builder::{MarkdownBuilder, MarkdownPlugin};
pub use error::MarkdownError;
pub use extensions::{
    BlockAction, BlockExtension, BlockRule, BlockWriter, ExtensionBlock, ExtensionChild,
    ExtensionStart, InlineExtension, InlineMatch, InlineRule, InlineValue, OpenExtension,
};
pub use markdown::Markdown;
pub use parser::{
    Block, BlockContext, BlockParser, BlockState, Delimiter, Inline, InlineInput, InlineSequence,
    Line, LinkTarget, ParsedAtom, References, ResolvedSpan, Span, Step,
};
pub use punctuation::is_punctuation;
