mod list;
use super::html;
use crate::escape;
pub use list::List;
use stratalith_document::{HeadingLevel, NodeKind};
use stratalith_markdown_core::{
    Block, BlockContext, BlockExtension, BlockParser, BlockState, ExtensionStart, Line,
    MarkdownError, References, Step,
};

struct Fence {
    marker: char,
    width: usize,
}

impl Fence {
    fn opening(line: &str) -> Option<(Self, &str)> {
        let marker = line.chars().next()?;
        if !matches!(marker, '`' | '~') {
            return None;
        }
        let info = line.trim_start_matches(marker);
        let width = line.len() - info.len();
        if width < 3 || (marker == '`' && info.contains('`')) {
            return None;
        }
        Some((Self { marker, width }, info.trim_matches([' ', '\t'])))
    }

    fn closes(&self, line: Line<'_>) -> bool {
        let markers = line.content().trim_end_matches([' ', '\t']);
        line.indent() <= 3
            && markers.len() >= self.width
            && markers.chars().all(|c| c == self.marker)
    }
}

fn setext_level(line: Line<'_>) -> Option<HeadingLevel> {
    if line.indent() > 3 {
        return None;
    }
    let s = line.content().trim_end_matches([' ', '\t']);
    match s.as_bytes().first()? {
        b'=' if s.bytes().all(|c| c == b'=') => Some(HeadingLevel::H1),
        b'-' if s.bytes().all(|c| c == b'-') => Some(HeadingLevel::H2),
        _ => None,
    }
}

pub struct IndentedCode;
pub struct FencedCode;
pub struct SetextHeading;
pub struct BlockQuote;
pub struct HtmlBlock;
pub struct LinkDefinition;
pub struct Paragraph;

impl BlockExtension for Paragraph {
    fn id(&self) -> &'static str {
        "commonmark.paragraph"
    }
    fn paragraph(&self, text: &str) -> Option<Block> {
        Some(Block::Paragraph(text.trim_end_matches([' ', '\t']).into()))
    }
}

impl BlockExtension for LinkDefinition {
    fn id(&self) -> &'static str {
        "commonmark.link-definition"
    }
    fn collect<'s>(&self, source: &'s str, refs: &mut References) -> &'s str {
        super::links::collect_prefix(refs, source)
    }
}
impl BlockExtension for SetextHeading {
    fn id(&self) -> &'static str {
        "commonmark.setext-heading"
    }
    fn heading_underline(&self, level: HeadingLevel) -> Option<&'static str> {
        match level {
            HeadingLevel::H1 => Some("==="),
            HeadingLevel::H2 => Some("---"),
            _ => None,
        }
    }
    fn recognize(&self, previous: Option<&str>, line: Line<'_>) -> Option<ExtensionStart> {
        previous?;
        Some(ExtensionStart::Paragraph(match setext_level(line)? {
            HeadingLevel::H1 => |text| Block::Heading(HeadingLevel::H1, text),
            HeadingLevel::H2 => |text| Block::Heading(HeadingLevel::H2, text),
            _ => return None,
        }))
    }
}
impl BlockExtension for BlockQuote {
    fn id(&self) -> &'static str {
        "commonmark.block-quote"
    }
    fn supports(&self, kind: &NodeKind) -> bool {
        matches!(kind, NodeKind::BlockQuote(_))
    }
    fn start(&self, _: Option<&str>, line: &str) -> Option<ExtensionStart> {
        line.starts_with('>')
            .then(|| ExtensionStart::Stream(Box::new(Quote(BlockParser::default()))))
    }
}
struct Quote(BlockParser);
impl BlockState for Quote {
    fn paragraph(&mut self) -> Option<&mut String> {
        self.0.open_paragraph()
    }
    fn push(
        &mut self,
        line: Line<'_>,
        context: &mut BlockContext<'_>,
        depth: usize,
    ) -> Result<Step, MarkdownError> {
        if context.opener(line) != Some(BlockQuote.id()) {
            return Ok(self.0.lazy_continuation(line, context));
        }
        let body = line.skip(line.indent() + 1);
        self.0.push_line(
            body.skip(usize::from(body.indent() > 0)),
            context,
            depth + 1,
        )?;
        Ok(Step::Continue)
    }
    fn finish(self: Box<Self>, context: &mut BlockContext<'_>) -> Result<Block, MarkdownError> {
        Ok(Block::Quote(self.0.finish(context)?))
    }
}
impl BlockExtension for IndentedCode {
    fn id(&self) -> &'static str {
        "commonmark.indented-code"
    }
    fn recognize(&self, _: Option<&str>, line: Line<'_>) -> Option<ExtensionStart> {
        (line.indent() >= 4).then(|| ExtensionStart::Stream(Box::new(Indented(String::new()))))
    }
}
struct Indented(String);
impl BlockState for Indented {
    fn interrupts(&self) -> bool {
        false
    }
    fn push(
        &mut self,
        line: Line<'_>,
        _: &mut BlockContext<'_>,
        _: usize,
    ) -> Result<Step, MarkdownError> {
        if !line.blank() && line.indent() < 4 {
            return Ok(Step::Reject);
        }
        line.skip(line.indent().min(4)).write(&mut self.0);
        Ok(Step::Continue)
    }
    fn finish(self: Box<Self>, _: &mut BlockContext<'_>) -> Result<Block, MarkdownError> {
        let mut body = self.0;
        // Keep the trailing spaces on the last content line and its newline.
        let last_content = body.trim_end_matches([' ', '\t', '\n']).len();
        if last_content == 0 {
            body.clear()
        } else if let Some(newline) = body[last_content..].find('\n') {
            body.truncate(last_content + newline + 1);
        }

        Ok(Block::Code { info: None, body })
    }
}
impl BlockExtension for FencedCode {
    fn id(&self) -> &'static str {
        "commonmark.fenced-code"
    }
    fn recognize(&self, _: Option<&str>, line: Line<'_>) -> Option<ExtensionStart> {
        if line.indent() > 3 {
            return None;
        }
        let (fence, info) = Fence::opening(line.content())?;
        Some(ExtensionStart::Stream(Box::new(Fenced {
            fence,
            indent: line.indent(),
            info: (!info.is_empty()).then(|| escape::decode(info)),
            body: String::new(),
            opening: true,
        })))
    }
}
struct Fenced {
    fence: Fence,
    indent: usize,
    info: Option<String>,
    body: String,
    opening: bool,
}
impl BlockState for Fenced {
    fn push(
        &mut self,
        line: Line<'_>,
        _: &mut BlockContext<'_>,
        _: usize,
    ) -> Result<Step, MarkdownError> {
        if self.opening {
            self.opening = false;
        } else if self.fence.closes(line) {
            return Ok(Step::Close);
        } else {
            line.skip(line.indent().min(self.indent))
                .write(&mut self.body)
        }
        Ok(Step::Continue)
    }
    fn finish(self: Box<Self>, _: &mut BlockContext<'_>) -> Result<Block, MarkdownError> {
        Ok(Block::Code {
            info: self.info,
            body: self.body,
        })
    }
}
impl BlockExtension for HtmlBlock {
    fn id(&self) -> &'static str {
        "commonmark.html-block"
    }
    fn start(&self, _: Option<&str>, line: &str) -> Option<ExtensionStart> {
        let (end, interrupt) = html::block(line)?;
        Some(ExtensionStart::Stream(Box::new(Html {
            end,
            interrupt,
            body: String::new(),
        })))
    }
}
struct Html {
    end: html::End,
    interrupt: bool,
    body: String,
}
impl BlockState for Html {
    fn interrupts(&self) -> bool {
        self.interrupt
    }
    fn push(
        &mut self,
        line: Line<'_>,
        _: &mut BlockContext<'_>,
        _: usize,
    ) -> Result<Step, MarkdownError> {
        if line.blank() && matches!(self.end, html::End::Blank) {
            return Ok(Step::Reject);
        }
        line.write(&mut self.body);
        Ok(if self.end.closes(line.content()) {
            Step::Close
        } else {
            Step::Continue
        })
    }
    fn finish(self: Box<Self>, _: &mut BlockContext<'_>) -> Result<Block, MarkdownError> {
        Ok(Block::Html(self.body))
    }
}

pub struct AtxHeading;
pub struct ThematicBreak;

const ATX_LEVELS: [HeadingLevel; 6] = [
    HeadingLevel::H1,
    HeadingLevel::H2,
    HeadingLevel::H3,
    HeadingLevel::H4,
    HeadingLevel::H5,
    HeadingLevel::H6,
];

fn atx_heading(line: &str) -> Option<(HeadingLevel, &str)> {
    let body = line.trim_start_matches('#');
    let level = *ATX_LEVELS.get((line.len() - body.len()).checked_sub(1)?)?;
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

fn is_thematic_break(line: &str) -> bool {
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
        Some("#".repeat(1 + ATX_LEVELS.iter().position(|v| *v == level)?))
    }
    fn start(&self, _previous: Option<&str>, line: &str) -> Option<ExtensionStart> {
        let (level, text) = atx_heading(line)?;
        Some(ExtensionStart::Emit(Block::Heading(level, text.into())))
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
        is_thematic_break(line).then_some(ExtensionStart::Emit(Block::Rule))
    }
}
