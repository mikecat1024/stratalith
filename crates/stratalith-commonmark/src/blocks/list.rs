use stratalith_document::{ListKind, NodeKind};
use stratalith_markdown_core::{
    Block, BlockContext as Context, BlockExtension, BlockParser, BlockState, ExtensionStart, Line,
    MarkdownError, Step,
};

pub struct List;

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
        Some(ExtensionStart::Stream(Box::new(OpenList::new(marker(
            line,
        )?))))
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

struct OpenList {
    kind: ListKind,
    symbol: u8,
    completed: CompletedItems,
    current: OpenItem,
    first: bool,
}

// A blank after the last item only makes the list loose if another item follows.
struct CompletedItems {
    blocks: Vec<Vec<Block>>,
    tight: bool,
    blank_after_last: bool,
}

impl CompletedItems {
    fn new() -> Self {
        Self {
            blocks: Vec::new(),
            tight: true,
            blank_after_last: false,
        }
    }

    fn append(
        &mut self,
        item: BlockParser,
        context: &mut Context<'_>,
    ) -> Result<(), MarkdownError> {
        let blank_after_item = item.ends_blank();

        if self.blank_after_last || item.has_blank_between_blocks() {
            self.tight = false;
        }
        self.blocks.push(item.finish(context)?);
        self.blank_after_last = blank_after_item;
        Ok(())
    }
}

struct OpenItem {
    blocks: BlockParser,
    content_indent: usize,
    waiting_for_content: bool,
}

impl OpenItem {
    fn start(
        marker: ListMarker<'_>,
        context: &mut Context<'_>,
        depth: usize,
    ) -> Result<Self, MarkdownError> {
        let mut blocks = BlockParser::default();
        let waiting_for_content = marker.body.blank();
        if !waiting_for_content {
            blocks.push_line(marker.body, context, depth)?;
        }
        Ok(Self {
            blocks,
            content_indent: marker.indent,
            waiting_for_content,
        })
    }
}

impl OpenList {
    fn new(first: ListMarker<'_>) -> Self {
        Self {
            kind: first.kind,
            symbol: first.symbol,
            completed: CompletedItems::new(),
            current: OpenItem {
                blocks: BlockParser::default(),
                content_indent: first.indent,
                waiting_for_content: first.body.blank(),
            },
            first: true,
        }
    }
}

impl BlockState for OpenList {
    fn interrupts(&self) -> bool {
        !self.current.waiting_for_content
            && matches!(self.kind, ListKind::Bullet | ListKind::Ordered { start: 1 })
    }
    fn paragraph(&mut self) -> Option<&mut String> {
        self.current.blocks.open_paragraph()
    }

    fn ends_blank(&self) -> bool {
        !self.current.waiting_for_content && self.current.blocks.ends_blank()
    }

    fn finish(mut self: Box<Self>, context: &mut Context<'_>) -> Result<Block, MarkdownError> {
        self.completed.append(self.current.blocks, context)?;
        Ok(Block::List {
            kind: self.kind,
            tight: self.completed.tight,
            items: self.completed.blocks,
        })
    }

    fn push(
        &mut self,
        line: Line<'_>,
        context: &mut Context<'_>,
        depth: usize,
    ) -> Result<Step, MarkdownError> {
        let depth = depth + 1;
        if self.first {
            self.first = false;
            self.current = OpenItem::start(marker(line).unwrap(), context, depth)?;
            return Ok(Step::Continue);
        }
        let item = &mut self.current;
        let indent = item.content_indent;
        if line.blank() {
            item.blocks
                .push_line(line.skip(line.indent().min(indent)), context, depth)?;
        } else if line.indent() >= indent {
            if item.waiting_for_content && item.blocks.after_blank_line() {
                return Ok(Step::Reject);
            }
            item.waiting_for_content = false;
            item.blocks.push_line(line.skip(indent), context, depth)?;
        } else if context.opener(line) == Some(List.id()) {
            let next = marker(line).unwrap();
            if next.symbol != self.symbol {
                return Ok(Step::Reject);
            }
            self.completed
                .append(std::mem::take(&mut item.blocks), context)?;
            self.current = OpenItem::start(next, context, depth)?;
        } else {
            return Ok(item.blocks.lazy_continuation(line, context));
        }
        Ok(Step::Continue)
    }
}
