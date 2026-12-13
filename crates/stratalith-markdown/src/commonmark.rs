//! CommonMark rules, individually selectable in Markdown::from_rules.
mod blocks;
mod html;
mod inlines;
mod links;
use crate::{
    BlockExtension, ExtensionStart, InlineExtension, InlineMatch, InlineValue, heading::LEVELS,
};
pub use blocks::*;
pub use inlines::*;

use stratalith_document::HeadingLevel;

pub struct AtxHeading;
pub struct ThematicBreak;
pub struct Entity;
pub struct InlineHtml;

fn heading(line: &str) -> Option<(HeadingLevel, &str)> {
    let body = line.trim_start_matches('#');
    let level = *LEVELS.get((line.len() - body.len()).checked_sub(1)?)?;
    if !body.is_empty() && !body.starts_with([' ', '\t']) {
        return None;
    }
    let content = body.trim_end_matches([' ', '\t']);
    let no_hashes = content.trim_end_matches('#');
    let content = if no_hashes.ends_with([' ', '\t']) {
        no_hashes
    } else {
        content
    };
    Some((level, content.trim_matches([' ', '\t'])))
}

fn rule(line: &str) -> bool {
    let Some(marker @ ('-' | '*' | '_')) = line.chars().next() else {
        return false;
    };
    line.chars().all(|c| c == marker || matches!(c, ' ' | '\t'))
        && line.matches(marker).count() >= 3
}

impl BlockExtension for AtxHeading {
    fn id(&self) -> &'static str {
        "commonmark.atx-heading"
    }
    fn heading_marker(&self, level: HeadingLevel) -> Option<String> {
        Some("#".repeat(1 + LEVELS.iter().position(|v| *v == level)?))
    }
    fn start(&self, _previous: Option<&str>, line: &str) -> Option<ExtensionStart> {
        let (level, text) = heading(line)?;
        Some(ExtensionStart::Emit(crate::Block::Heading(
            level,
            text.into(),
        )))
    }
}
impl BlockExtension for ThematicBreak {
    fn id(&self) -> &'static str {
        "commonmark.thematic-break"
    }
    fn thematic_break(&self) -> Option<&'static str> {
        Some("***")
    }
    fn start(&self, _previous: Option<&str>, line: &str) -> Option<ExtensionStart> {
        rule(line).then_some(ExtensionStart::Emit(crate::Block::Rule))
    }
}
impl InlineExtension for Entity {
    fn id(&self) -> &'static str {
        "commonmark.entity"
    }
    fn marker(&self) -> char {
        '&'
    }
    fn parse(&self, source: &str) -> Option<InlineMatch> {
        let (text, bytes) = crate::escape::entity(source)?;
        Some(InlineMatch {
            bytes,
            value: InlineValue::Node(crate::Inline::Text(text)),
        })
    }
}
impl InlineExtension for InlineHtml {
    fn id(&self) -> &'static str {
        "commonmark.inline-html"
    }
    fn marker(&self) -> char {
        '<'
    }
    fn parse(&self, source: &str) -> Option<InlineMatch> {
        let bytes = html::inline(source)?;
        Some(InlineMatch {
            bytes,
            value: InlineValue::Node(crate::Inline::Html(source[..bytes].into())),
        })
    }
}
