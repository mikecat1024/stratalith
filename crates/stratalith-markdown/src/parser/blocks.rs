mod line;
use super::syntax::{Block, ParsedBlocks};
use crate::{
    BlockRule, ExtensionBlock, ExtensionChild, ExtensionStart, MarkdownError, OpenExtension,
    References, error::check_depth,
};
pub use line::Line;

/// A streaming rule can consume the next line, close after it, or leave it for a sibling.
pub enum Step {
    Continue,
    Close,
    Reject,
}

pub trait BlockState {
    fn interrupts(&self) -> bool {
        true
    }
    fn paragraph(&mut self) -> Option<&mut String> {
        None
    }
    fn ends_blank(&self) -> bool {
        false
    }
    fn push(
        &mut self,
        line: Line<'_>,
        context: &mut Context<'_>,
        depth: usize,
    ) -> Result<Step, MarkdownError>;
    fn finish(self: Box<Self>, context: &mut Context<'_>) -> Result<Block, MarkdownError>;
}

enum OpenBlock {
    Paragraph(String),
    Stream(Box<dyn BlockState>),
    Extension {
        id: &'static str,
        block: Box<dyn OpenExtension>,
        depth: usize,
    },
}

/// A nested block sequence uses its parent’s rules and reference table.
/// Push children at the parent depth plus one. Finish the sequence before
/// returning its children to the parent.
///
/// ```
/// use stratalith_markdown::{Block, BlockContext, BlockParser, Line, MarkdownError, Step};
/// fn nested(line: Line<'_>, context: &mut BlockContext<'_>, depth: usize)
///     -> Result<Vec<Block>, MarkdownError>
/// {
///     let mut children = BlockParser::default();
///     children.push_line(line, context, depth + 1)?;
///     if context.opener(line).is_none() && !line.blank() {
///         assert!(children.open_paragraph().is_some());
///         assert!(!children.ends_blank() && !children.after_blank_line());
///         assert!(!children.has_blank_between_blocks());
///         assert!(matches!(children.lazy_continuation(line, context), Step::Continue));
///     }
///     children.finish(context)
/// }
/// ```
#[derive(Default)]
pub struct BlockParser {
    blocks: Vec<Block>,
    open: Option<OpenBlock>,
    after_blank_line: bool,
    has_blank_between_blocks: bool,
}

pub struct Context<'a> {
    references: References,
    rules: &'a [BlockRule<'a>],
}

impl Context<'_> {
    fn extension_block(
        &mut self,
        id: &'static str,
        block: ExtensionBlock,
        depth: usize,
    ) -> Result<Block, MarkdownError> {
        check_depth(depth)?;
        let mut children = Vec::new();
        for child in block.children {
            match child {
                ExtensionChild::Block(child) => {
                    children.push(self.extension_block(id, child, depth + 1)?)
                }
                ExtensionChild::Source(body) => children.push(Block::Code { info: None, body }),
                ExtensionChild::Inlines(text) => children.push(Block::Paragraph(text)),
                ExtensionChild::Markdown(source) => {
                    let mut parser = BlockParser::default();
                    for line in source.lines() {
                        parser.push_line(Line::new(line), self, depth + 1)?;
                    }
                    parser.finish_open(self)?;
                    children.extend(parser.blocks);
                }
            }
        }
        Ok(Block::Extension(id, block.data, children))
    }

    fn definitions<'s>(&mut self, source: &'s str) -> &'s str {
        self.rules.iter().fold(source, |text, rule| {
            rule.collect(text, &mut self.references)
        })
    }

    fn recognize(
        &self,
        line: Line<'_>,
        previous: Option<&str>,
    ) -> Option<(&'static str, ExtensionStart)> {
        if line.blank() {
            return None;
        }
        self.rules.iter().find_map(|rule| {
            let start = rule.recognize(previous, line)?;
            if previous.is_none()
                && matches!(
                    start,
                    ExtensionStart::WithPreviousLine(_) | ExtensionStart::Paragraph(_)
                )
            {
                return None;
            }
            Some((rule.id(), start))
        })
    }

    /// Probe the winning rule before extending a container.
    pub fn opener(&self, line: Line<'_>) -> Option<&'static str> {
        self.recognize(line, None).map(|(id, _)| id)
    }
}

impl ExtensionStart {
    pub(crate) fn interrupts(&self) -> bool {
        match self {
            ExtensionStart::Stream(state) => state.interrupts(),
            _ => true,
        }
    }
}

pub(super) fn parse(input: &str, rules: &[BlockRule<'_>]) -> Result<ParsedBlocks, MarkdownError> {
    let mut root = BlockParser::default();
    let mut context = Context {
        references: References::default(),
        rules,
    };
    for line in input.lines() {
        root.push_line(Line::new(line), &mut context, 0)?;
    }
    root.finish_open(&mut context)?;
    Ok(ParsedBlocks {
        roots: root.blocks,
        references: context.references,
    })
}

impl BlockParser {
    pub fn ends_blank(&self) -> bool {
        self.after_blank_line
            || matches!(&self.open, Some(OpenBlock::Stream(state)) if state.ends_blank())
    }
    pub fn after_blank_line(&self) -> bool {
        self.after_blank_line
    }
    pub fn has_blank_between_blocks(&self) -> bool {
        self.has_blank_between_blocks
    }

    pub fn open_paragraph(&mut self) -> Option<&mut String> {
        match &mut self.open {
            Some(OpenBlock::Paragraph(source)) => Some(source),
            Some(OpenBlock::Stream(state)) => state.paragraph(),
            _ => None,
        }
    }

    /// A missing container prefix may continue an open paragraph.
    pub fn lazy_continuation(&mut self, line: Line<'_>, context: &Context<'_>) -> Step {
        if !line.blank()
            && !context
                .recognize(line, None)
                .is_some_and(|(_, start)| start.interrupts())
            && let Some(source) = self.open_paragraph()
        {
            source.push('\n');
            source.push_str(line.content());
            Step::Continue
        } else {
            Step::Reject
        }
    }

    pub fn finish(mut self, context: &mut Context<'_>) -> Result<Vec<Block>, MarkdownError> {
        self.finish_open(context)?;
        Ok(self.blocks)
    }

    fn finish_open(&mut self, context: &mut Context<'_>) -> Result<(), MarkdownError> {
        let Some(open) = self.open.take() else {
            return Ok(());
        };
        let block = match open {
            OpenBlock::Paragraph(text) => {
                let content = context.definitions(&text);
                if content.is_empty() {
                    return Ok(());
                }
                context
                    .rules
                    .iter()
                    .find_map(|rule| rule.paragraph(content))
                    .unwrap_or_else(|| Block::Paragraph(content.into()))
            }
            OpenBlock::Stream(state) => state.finish(context)?,
            OpenBlock::Extension { id, block, depth } => {
                context.extension_block(id, block.finish()?, depth)?
            }
        };
        self.blocks.push(block);
        Ok(())
    }

    pub fn push_line(
        &mut self,
        line: Line<'_>,
        context: &mut Context<'_>,
        depth: usize,
    ) -> Result<(), MarkdownError> {
        check_depth(depth)?;
        match &mut self.open {
            Some(OpenBlock::Stream(state)) => match state.push(line, context, depth)? {
                Step::Continue => return Ok(()),
                Step::Close => return self.finish_open(context),
                Step::Reject => {}
            },
            Some(OpenBlock::Extension { block, .. }) => {
                let accepted = if block.accepts_block_starts() {
                    let mut raw = String::new();
                    line.write(&mut raw);
                    raw.pop();
                    block.push(&raw)
                } else {
                    !line.blank() && context.opener(line).is_none() && block.push(line.content())
                };
                if accepted {
                    return Ok(());
                }
            }
            _ => {}
        }
        let mut start = if let Some(OpenBlock::Paragraph(text)) = &self.open {
            context.recognize(line, text.rsplit('\n').next())
        } else {
            context.recognize(line, None)
        };
        if let Some(OpenBlock::Paragraph(text)) = &mut self.open {
            if let Some((_, ExtensionStart::Paragraph(convert))) = start {
                let remaining = context.definitions(text).trim_matches([' ', '\t', '\n']);
                if !remaining.is_empty() {
                    self.blocks.push(convert(remaining.to_owned()));
                    self.open = None;
                    return Ok(());
                }
                text.clear();
                start = context.recognize(line, None);
            }
            if matches!(start, Some((_, ExtensionStart::WithPreviousLine(_)))) {
                text.truncate(text.rfind('\n').unwrap_or(0));
            } else if !text.is_empty()
                && !line.blank()
                && !start.as_ref().is_some_and(|(_, s)| s.interrupts())
            {
                text.push('\n');
                text.push_str(line.content());
                return Ok(());
            }
        }
        let after_blank_line = self.ends_blank();
        self.finish_open(context)?;
        self.after_blank_line = line.blank();
        if self.after_blank_line {
            return Ok(());
        }
        self.has_blank_between_blocks |= after_blank_line && !self.blocks.is_empty();
        let Some((id, start)) = start else {
            self.open = Some(OpenBlock::Paragraph(line.content().into()));
            return Ok(());
        };
        match start {
            ExtensionStart::Emit(block) => self.blocks.push(block),

            ExtensionStart::CurrentLine(block) | ExtensionStart::WithPreviousLine(block) => {
                self.open = Some(OpenBlock::Extension { id, block, depth });
            }
            ExtensionStart::Stream(mut state) => match state.push(line, context, depth)? {
                Step::Continue => self.open = Some(OpenBlock::Stream(state)),
                Step::Close => self.blocks.push(state.finish(context)?),
                Step::Reject => {
                    return Err(MarkdownError::Unrepresentable(
                        "Rule rejected its own opening line",
                    ));
                }
            },
            ExtensionStart::Paragraph(_) => unreachable!("paragraph conversion handled above"),
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use stratalith_document::ListKind;

    #[test]
    fn collects_inline_source_only_in_text_blocks() {
        let source = ["> - **label**", ">   ~~~md", ">   **literal**", ">   ~~~"].join("\n");
        let expected = [Block::Quote(vec![Block::List {
            kind: ListKind::Bullet,
            tight: true,
            items: vec![vec![
                Block::Paragraph("**label**".to_owned()),
                Block::Code {
                    info: Some("md".to_owned()),
                    body: "**literal**\n".to_owned(),
                },
            ]],
        }])];

        let blocks = parse(&source, crate::COMMONMARK_BLOCKS).unwrap().roots;

        assert_eq!(blocks, expected);
    }
}
