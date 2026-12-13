//! CommonMark syntax rules for the Stratalith Markdown engine.
mod commonmark;
mod escape;
mod heading;

pub use commonmark::*;
use stratalith_markdown_core::{BlockRule, InlineRule, MarkdownBuilder, MarkdownPlugin};

/// CommonMark 0.31.2 block and inline rules, including raw HTML.
pub struct CommonMark;

impl<'a> MarkdownPlugin<'a> for CommonMark {
    fn register(self, builder: MarkdownBuilder<'a>) -> MarkdownBuilder<'a> {
        builder.rules(COMMONMARK_BLOCKS, COMMONMARK_INLINES)
    }
}

pub const COMMONMARK_BLOCKS: &[BlockRule<'static>] = &[
    &IndentedCode,
    &SetextHeading,
    &AtxHeading,
    &FencedCode,
    &ThematicBreak,
    &BlockQuote,
    &List,
    &HtmlBlock,
    &LinkDefinition,
    &Paragraph,
];
pub const COMMONMARK_INLINES: &[InlineRule<'static>] = &[
    &Entity,
    &Autolink,
    &InlineHtml,
    &Escape,
    &CodeSpan,
    &Image,
    &Link,
    &Emphasis,
    &LineBreak,
];
