use stratalith_core::Command;
use stratalith_document::{BlockSpan, Document, Node, NodeKind};
use stratalith_markdown::{
    BlockAction, BlockExtension, BlockWriter, ExtensionBlock, ExtensionChild, ExtensionStart,
    InlineExtension, InlineMatch, MarkdownError, OpenExtension,
};
use stratalith_view::{
    BlockPresentation, BlockStyle, InlinePresentation, InlineStyle, Rule, Theme, Typography,
};

pub(super) struct Delimited {
    id: &'static str,
    open: &'static str,
    close: &'static str,
}
pub(super) const WIKI: Delimited = Delimited {
    id: "example.wiki",
    open: "[[",
    close: "]]",
};
pub(super) const MATH: Delimited = Delimited {
    id: "example.math",
    open: "$",
    close: "$",
};

impl InlineExtension for Delimited {
    fn id(&self) -> &'static str {
        self.id
    }
    fn marker(&self) -> char {
        self.open.as_bytes()[0] as char
    }
    fn finishes_input(&self, text: &str) -> bool {
        text.ends_with(self.close.chars().last().unwrap())
    }
    fn parse(&self, source: &str) -> Option<InlineMatch> {
        let rest = source.strip_prefix(self.open)?;
        let end = rest.find(self.close)?;
        let data = &rest[..end];
        if data.trim().is_empty() || data.contains('\n') || data.contains(self.open) {
            return None;
        }
        Some(InlineMatch {
            bytes: self.open.len() + end + self.close.len(),
            value: stratalith_markdown::InlineValue::Atom(data.into()),
        })
    }
    fn write(&self, data: &str) -> Result<String, MarkdownError> {
        Ok(format!("{}{data}{}", self.open, self.close))
    }
}

pub(super) struct SourceBlock {
    id: &'static str,
    open: &'static str,
    close: &'static str,
}
pub(super) const DISPLAY: SourceBlock = SourceBlock {
    id: "example.display",
    open: "$$",
    close: "$$",
};
pub(super) const MERMAID: SourceBlock = SourceBlock {
    id: "example.mermaid",
    open: "```mermaid",
    close: "```",
};

impl BlockExtension for SourceBlock {
    fn id(&self) -> &'static str {
        self.id
    }
    fn start(&self, _previous: Option<&str>, line: &str) -> Option<ExtensionStart> {
        (line.trim_end() == self.open).then(|| {
            ExtensionStart::CurrentLine(Box::new(Body {
                close: self.close,
                lines: Vec::new(),
                closed: false,
            }))
        })
    }
    fn valid(&self, doc: &Document, node: &Node) -> bool {
        matches!(node.children(),[child] if matches!(doc.node(*child).map(Node::kind),Some(NodeKind::CodeBlock(_))))
    }
    fn command(&self, doc: &Document, span: BlockSpan, action: BlockAction) -> Option<Command> {
        let source = doc.node(span.focus().block)?;
        let root = doc.node(source.parent()?)?;
        if !matches!(root.kind(),NodeKind::ExtensionBlock(block) if block.id==self.id)
            || span.anchor().block != source.id()
        {
            return None;
        }
        let NodeKind::CodeBlock(code) = source.kind() else {
            return None;
        };
        if matches!(action, BlockAction::Backspace | BlockAction::Delete) && code.code.is_empty() {
            return super::exit_block(doc, root, Some(root.id()));
        }
        None
    }
    fn write(
        &self,
        doc: &Document,
        root: &Node,
        _writer: &BlockWriter<'_>,
    ) -> Result<String, MarkdownError> {
        if let [id] = root.children()
            && let Some(NodeKind::CodeBlock(code)) = doc.node(*id).map(Node::kind)
        {
            return Ok(format!("{}\n{}\n{}", self.open, code.code, self.close));
        }
        Err(MarkdownError::Unrepresentable("Expected one source block"))
    }
}

struct Body {
    close: &'static str,
    lines: Vec<String>,
    closed: bool,
}
impl OpenExtension for Body {
    fn accepts_block_starts(&self) -> bool {
        true
    }
    fn push(&mut self, line: &str) -> bool {
        if self.closed {
            return false;
        }
        if line.trim_end() == self.close {
            self.closed = true
        } else {
            self.lines.push(line.into())
        }
        true
    }
    fn finish(self: Box<Self>) -> Result<ExtensionBlock, MarkdownError> {
        Ok(ExtensionBlock {
            data: String::new(),
            children: vec![ExtensionChild::Source(self.lines.join("\n"))],
        })
    }
}

pub(super) struct PageBreak;
impl BlockExtension for PageBreak {
    fn id(&self) -> &'static str {
        "example.page-break"
    }
    fn start(&self, _previous: Option<&str>, line: &str) -> Option<ExtensionStart> {
        (line == ":::pagebreak").then(|| ExtensionStart::CurrentLine(Box::new(PageBreak)))
    }
    fn valid(&self, _: &Document, node: &Node) -> bool {
        node.children().is_empty()
    }
    fn write(&self, _: &Document, _: &Node, _: &BlockWriter<'_>) -> Result<String, MarkdownError> {
        Ok(":::pagebreak".into())
    }
}
impl OpenExtension for PageBreak {
    fn push(&mut self, _line: &str) -> bool {
        false
    }
    fn finish(self: Box<Self>) -> Result<ExtensionBlock, MarkdownError> {
        Ok(ExtensionBlock {
            data: String::new(),
            children: vec![],
        })
    }
}

impl InlinePresentation for Delimited {
    fn inline_styles(&self, theme: &Theme, rules: &mut Vec<Rule<InlineStyle>>) {
        rules.push(Rule {
            id: self.id(),
            data: None,
            part: None,
            style: InlineStyle {
                background: Some((theme.link_color & 0xffffff00) | 0x18),
                color: (self.id == WIKI.id).then_some(theme.link_color),
                italic: self.id == MATH.id,
                ..InlineStyle::default()
            },
        });
    }
}

impl BlockPresentation for SourceBlock {
    fn block_styles(&self, theme: &Theme, rules: &mut Vec<Rule<BlockStyle>>) {
        let size = theme.body_size * 1.15;
        rules.push(Rule {
            id: self.id(),
            data: None,
            part: Some("caption"),
            style: BlockStyle {
                centered: true,
                typography: Some(Typography {
                    size,
                    line_height: size * theme.line_height,
                }),
                ..BlockStyle::default()
            },
        });
    }
}
