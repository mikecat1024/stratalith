use super::{
    BlockParser, Context, OpenList,
    line::Line,
    start::{BlockStart, Fence},
};
use crate::{
    MarkdownError, OpenExtension,
    parser::{html, syntax::Block},
};
use stratalith_document::HeadingLevel;

// A closing fence belongs to the current block. A sibling's first line must be
// interpreted again at the enclosing level, using its already recognized start.
pub(super) enum LineAction<'a> {
    Continue,
    Close,
    SetextHeading(HeadingLevel, String),
    Extension(Extension),
    StartSibling(BlockStart<'a>),
}

pub(super) struct Extension {
    pub(super) id: &'static str,
    pub(super) block: Box<dyn OpenExtension>,
    pub(super) consume_previous: bool,
    pub(super) depth: usize,
}

pub(super) enum OpenBlock {
    Paragraph(String),
    Extension(Extension),
    Indented(String),
    Fenced {
        fence: Fence,
        indent: usize,
        info: Option<String>,
        body: String,
    },
    Html {
        end: html::End,
        body: String,
    },
    Quote(Box<BlockParser>),
    List(Box<OpenList>),
}

impl OpenBlock {
    pub(super) fn read_line<'a>(
        &mut self,
        line: Line<'a>,
        context: &mut Context<'_>,
        depth: usize,
    ) -> Result<LineAction<'a>, MarkdownError> {
        match self {
            Self::Paragraph(source) => {
                let last_line = source.rfind('\n').map_or(0, |offset| offset + 1);
                let mut start =
                    BlockStart::read(line, context.rules, Some(&source[last_line..]), depth);
                if let BlockStart::Setext(level) = start {
                    let text = context.definitions(source).trim_matches([' ', '\t', '\n']);
                    if !text.is_empty() {
                        return Ok(LineAction::SetextHeading(level, text.to_owned()));
                    }
                    source.clear();
                    start = BlockStart::read(line, context.rules, None, depth);
                }
                if let BlockStart::Extension(extension) = start {
                    if extension.consume_previous {
                        source.truncate(last_line.saturating_sub(1));
                    }
                    return Ok(LineAction::Extension(extension));
                }
                if start.interrupts_paragraph() || source.is_empty() {
                    return Ok(LineAction::StartSibling(start));
                }
                source.push('\n');
                source.push_str(line.content());
            }
            Self::Extension(extension) => {
                let start = BlockStart::read(line, context.rules, None, depth);
                let accepted = if extension.block.accepts_block_starts() {
                    let mut raw = String::new();
                    line.write(&mut raw);
                    raw.pop();
                    extension.block.push(&raw)
                } else {
                    matches!(start, BlockStart::Plain) && extension.block.push(line.content())
                };
                if !accepted {
                    return Ok(LineAction::StartSibling(start));
                }
            }
            Self::Indented(body) if line.blank() || line.indent() >= 4 => {
                line.skip(line.indent().min(4)).write(body)
            }
            Self::Fenced {
                fence,
                indent,
                body,
                ..
            } => {
                if fence.closes(line) {
                    return Ok(LineAction::Close);
                }
                line.skip(line.indent().min(*indent)).write(body);
            }
            Self::Html { end, body } if !line.blank() || !matches!(end, html::End::Blank) => {
                line.write(body);
                if end.closes(line.content()) {
                    return Ok(LineAction::Close);
                }
            }
            Self::Quote(inner) => {
                let start = BlockStart::read(line, context.rules, None, depth);
                if let BlockStart::Quote(body) = start {
                    inner.push_line(body, context, depth + 1)?;
                } else {
                    return Ok(inner.lazy_continuation(line, start));
                }
            }
            Self::List(list) => return list.read_line(line, context, depth + 1),
            Self::Html { .. } | Self::Indented(_) => {
                return Ok(LineAction::StartSibling(BlockStart::read(
                    line,
                    context.rules,
                    None,
                    depth,
                )));
            }
        }
        Ok(LineAction::Continue)
    }

    pub(super) fn finish(self, context: &mut Context<'_>) -> Result<Option<Block>, MarkdownError> {
        Ok(Some(match self {
            Self::Paragraph(mut text) => {
                let remaining = context.definitions(&text);
                let consumed = text.len() - remaining.len();
                let content_len = remaining.trim_end_matches([' ', '\t']).len();
                if content_len == 0 {
                    return Ok(None);
                }
                text.truncate(consumed + content_len);
                text.drain(..consumed);
                Block::Paragraph(text)
            }
            Self::Extension(extension) => {
                context.extension_block(extension.id, extension.block.finish()?, extension.depth)?
            }
            Self::Indented(mut body) => {
                // Keep the trailing spaces on the last content line and its newline.
                let last_content = body.trim_end_matches([' ', '\t', '\n']).len();
                if last_content == 0 {
                    body.clear()
                } else if let Some(newline) = body[last_content..].find('\n') {
                    body.truncate(last_content + newline + 1);
                }
                Block::Code { info: None, body }
            }
            Self::Fenced { info, body, .. } => Block::Code { info, body },
            Self::Html { body, .. } => Block::Html(body),
            Self::Quote(mut inner) => {
                inner.finish_open(context)?;
                Block::Quote(inner.blocks)
            }
            Self::List(list) => list.finish(context)?,
        }))
    }
}
