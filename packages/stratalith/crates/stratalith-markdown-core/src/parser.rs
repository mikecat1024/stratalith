mod blocks;
mod inlines;
mod syntax;

pub use blocks::{BlockParser, BlockState, Context as BlockContext, Line, Step};
pub use inlines::{Delimiter, InlineInput, ResolvedSpan, Span};
pub use syntax::{Block, Inline, InlineSequence, LinkTarget, References};

use crate::{Markdown, MarkdownError};
use stratalith_document::Document;

pub(crate) fn parse_with(
    markdown: &str,
    options: &Markdown<'_>,
) -> Result<Document, MarkdownError> {
    let source = normalize_line_endings_and_nul(markdown);
    blocks::parse(&source, &options.blocks)?.into_document(&options.inlines)
}

pub struct ParsedAtom {
    pub value: stratalith_document::kind::ExtensionInline,
    pub start: usize,
}

pub(crate) fn parse_inline_shortcut(
    source: &str,
    rules: &[crate::builder::RegisteredInline<'_>],
) -> Result<Option<ParsedAtom>, MarkdownError> {
    Ok(
        match inlines::parse_with(source, &References::default(), 0, false, rules)?.pop() {
            Some(syntax::Inline::Extension(value)) => Some(value),
            _ => None,
        },
    )
}

fn normalize_line_endings_and_nul(source: &str) -> std::borrow::Cow<'_, str> {
    if source.contains(['\r', '\0']) {
        source
            .replace("\r\n", "\n")
            .replace('\r', "\n")
            .replace('\0', "�")
            .into()
    } else {
        source.into()
    }
}
