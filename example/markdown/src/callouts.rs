use stratalith_core::Command;
use stratalith_document::{BlockSpan, Document, Node, NodeKind};
use stratalith_markdown::{
    BlockAction, BlockExtension, BlockWriter, ExtensionBlock, ExtensionChild, ExtensionStart,
    MarkdownError, OpenExtension,
};
use stratalith_view::{BlockPresentation, BlockStyle, InlineStyle, Padding, Rule, Stroke, Theme};

pub(super) struct Callouts;

struct Callout {
    label: String,
    body: String,
    closed: bool,
    nested: usize,
    fence: Option<(char, usize)>,
}

impl BlockExtension for Callouts {
    fn id(&self) -> &'static str {
        "example.callout"
    }

    fn start(&self, _previous: Option<&str>, line: &str) -> Option<ExtensionStart> {
        let label = line.trim_end().strip_prefix(":::")?;
        if !matches!(label, "note" | "warning") {
            return None;
        }
        Some(ExtensionStart::CurrentLine(Box::new(Callout {
            label: label.into(),
            body: String::new(),
            closed: false,
            nested: 0,
            fence: None,
        })))
    }

    fn command(
        &self,
        doc: &Document,
        selection: BlockSpan,
        action: BlockAction,
    ) -> Option<Command> {
        let paragraph = doc.node(selection.focus().block)?;
        let root = doc.node(paragraph.parent()?)?;
        if selection.anchor().block != paragraph.id()
            || !matches!(root.kind(), NodeKind::ExtensionBlock(block) if block.id == self.id())
            || !matches!(paragraph.kind(), NodeKind::Paragraph(_))
            || !paragraph.children().is_empty()
        {
            return None;
        }
        match action {
            BlockAction::Backspace | BlockAction::Delete | BlockAction::Enter
                if root.children() == [paragraph.id()] =>
            {
                super::exit_block(doc, root, Some(root.id()))
            }
            BlockAction::Enter if root.children().last() == Some(&paragraph.id()) => {
                super::exit_block(doc, root, Some(paragraph.id()))
            }
            _ => None,
        }
    }

    fn write(
        &self,
        _doc: &Document,
        root: &Node,
        writer: &BlockWriter<'_>,
    ) -> Result<String, MarkdownError> {
        let NodeKind::ExtensionBlock(block) = root.kind() else {
            unreachable!()
        };
        let body = (writer.blocks)(root.children())?;
        Ok(format!(":::{}\n{body}\n:::", block.data))
    }
}

impl OpenExtension for Callout {
    fn accepts_block_starts(&self) -> bool {
        true
    }

    fn push(&mut self, line: &str) -> bool {
        if self.closed {
            return false;
        }
        let marker = line.trim_end();
        if let Some((ch, width)) = self.fence {
            if marker.len() >= width && marker.chars().all(|c| c == ch) {
                self.fence = None
            }
        } else if marker.starts_with("```") || marker.starts_with("~~~") {
            let ch = marker.chars().next().unwrap();
            self.fence = Some((ch, marker.len() - marker.trim_start_matches(ch).len()));
        } else if matches!(marker, ":::note" | ":::warning") {
            self.nested += 1;
        } else if marker == ":::" {
            if self.nested == 0 {
                self.closed = true;
                return true;
            }
            self.nested -= 1;
        }
        self.body.push_str(line);
        self.body.push('\n');
        true
    }

    fn finish(self: Box<Self>) -> Result<ExtensionBlock, MarkdownError> {
        // An opener typed on its own creates an editable empty paragraph.
        let child = if self.body.trim().is_empty() {
            ExtensionChild::Inlines(String::new())
        } else {
            ExtensionChild::Markdown(self.body)
        };
        Ok(ExtensionBlock {
            data: self.label,
            children: vec![child],
        })
    }
}

impl BlockPresentation for Callouts {
    fn block_styles(&self, theme: &Theme, rules: &mut Vec<Rule<BlockStyle>>) {
        for (label, color) in [("note", 0x4183cdff), ("warning", 0xcb8613ff)] {
            rules.push(Rule {
                id: self.id(),
                data: Some(label),
                part: None,
                style: BlockStyle {
                    leading_rule: Some(Stroke {
                        width: theme.quote_border,
                        color,
                    }),
                    text: InlineStyle {
                        background: Some((color & 0xffffff00) | 0x18),
                        ..InlineStyle::default()
                    },
                    padding: Padding {
                        top: 10.,
                        bottom: 10.,
                        start: theme.quote_indent,
                        end: theme.quote_indent,
                    },
                    ..BlockStyle::default()
                },
            });
        }
        rules.push(Rule {
            id: self.id(),
            data: None,
            part: Some("title"),
            style: BlockStyle {
                text: InlineStyle {
                    bold: true,
                    ..InlineStyle::default()
                },
                ..BlockStyle::default()
            },
        });
    }
}
