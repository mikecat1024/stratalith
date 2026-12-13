mod list;
use super::html;
use crate::escape;
use stratalith_document::{HeadingLevel, ListKind, NodeKind};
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

struct ListMarker<'a> {
    kind: ListKind,
    symbol: u8,
    indent: usize,
    body: Line<'a>,
}

fn marker(line: Line<'_>) -> Option<ListMarker<'_>> {
    let s = line.content();
    let digits = s.bytes().take_while(u8::is_ascii_digit).count();
    let symbol = *s.as_bytes().get(digits)?;
    let kind = match (digits, symbol) {
        (0, b'+' | b'-' | b'*') => ListKind::Bullet,
        (1..=9, b'.' | b')') => ListKind::Ordered {
            start: s[..digits].parse().ok()?,
        },
        _ => return None,
    };
    let prefix = line.indent() + digits + 1;
    let after = line.skip(prefix);
    let spaces = after.indent();
    if spaces == 0 && !after.blank() {
        return None;
    }
    let padding = if !after.blank() && (1..=4).contains(&spaces) {
        spaces
    } else {
        1
    };
    Some(ListMarker {
        kind,
        symbol,
        indent: prefix + padding,
        body: after.skip(padding.min(spaces)),
    })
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
pub struct List;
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
impl BlockExtension for List {
    fn id(&self) -> &'static str {
        "commonmark.list"
    }
    fn supports(&self, kind: &NodeKind) -> bool {
        matches!(kind, NodeKind::List(_))
    }
    fn recognize(&self, _: Option<&str>, line: Line<'_>) -> Option<ExtensionStart> {
        if line.indent() > 3 {
            return None;
        }
        Some(ExtensionStart::Stream(Box::new(list::OpenList::new(
            marker(line)?,
        ))))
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
