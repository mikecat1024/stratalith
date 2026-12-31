use super::blocks::{parent_list_item, siblings_and_index};
use crate::{Affinity, Document, HeadingLevel, ListKind, NodeId, NodeKind, TextBlockPosition};
use stratalith_document::{BlockSpan, Edit, InlineFormat, ListTarget, TextBlock, Transaction};
use stratalith_document::{CursorKind, kind};

pub(super) fn may_trigger(text: &str) -> bool {
    text.contains([' ', '-', '*', '_', '`'])
}

pub(super) fn stage(
    doc: &Document,
    start: usize,
    at: TextBlockPosition,
) -> Option<(Document, TextBlockPosition)> {
    let text_block = TextBlock::new(doc, at.block).ok()?;
    let block = text_block.node();
    if !matches!(block.kind(), NodeKind::Paragraph(_) | NodeKind::Heading(_)) {
        return None;
    }
    if block.is_kind(kind::Paragraph)
        && let Some(&first) = block.children().first()
        && let NodeKind::Text(kind::Text(text)) = doc.node(first)?.kind()
        && at.offset <= text.chars().count()
    {
        let prefix = &text[..text
            .char_indices()
            .nth(at.offset)
            .map_or(text.len(), |(i, _)| i)];
        // An IME can commit the marker and the quoted text together. Only
        // trigger when this insertion completed the marker, including its space.
        if let Some(body) = prefix.trim_start_matches(' ').strip_prefix("> ") {
            let width = prefix.len() - body.len();
            if start < width {
                return convert_marker(doc, Marker::Quote, at, width);
            }
        }
        if let Some(marker) = Marker::parse(prefix) {
            return convert_marker(doc, marker, at, at.offset);
        }
    }
    let mut chars = shortcut_chars(&text_block);
    if at.offset > chars.len() {
        return None;
    }
    let mut span = next_span(&chars, start, at.offset)?;
    let mut edits = Vec::new();
    let mut end = at.offset;
    loop {
        let resume = span.close - span.width;
        end -= 2 * span.width;
        let Span {
            open,
            close,
            width,
            delimiter,
        } = span;
        let style = match (delimiter, width) {
            ('`', _) => InlineFormat::Code,
            (_, 2) => InlineFormat::Strong,
            _ => InlineFormat::Emphasis,
        };
        edits.extend([
            delete_range(at.block, close, close + width),
            delete_range(at.block, open, open + width),
            Edit::Format {
                block: at.block,
                range: open..close - width,
                style,
            },
        ]);
        chars.drain(close..close + width);
        chars.drain(open..open + width);
        if delimiter == '`' {
            chars[open..close - width].fill(None);
        }
        let Some(next) = next_span(&chars, resume, end) else {
            break;
        };
        span = next;
    }
    let affinity = if end == span.close - span.width {
        Affinity::Downstream
    } else {
        Affinity::Upstream
    };
    Some((
        Transaction::new(edits).stage(doc).ok()?.0,
        TextBlockPosition {
            offset: end,
            affinity,
            ..at
        },
    ))
}

fn convert_marker(
    doc: &Document,
    marker: Marker,
    at: TextBlockPosition,
    width: usize,
) -> Option<(Document, TextBlockPosition)> {
    let block = at.block;
    let mut edits = vec![delete_range(block, 0, width)];
    let convert = match marker {
        Marker::Heading(level) => Edit::SetHeading { block, level },
        Marker::Quote => Edit::WrapInQuote(block),
        Marker::List(kind) => Edit::WrapInList {
            block,
            list: list_for_marker(doc, block, kind)?,
        },
        Marker::Divider => Edit::InsertThematicBreakBefore(block),
        Marker::Fence => {
            if let Some(item) = parent_list_item(doc, block) {
                edits.push(Edit::UnwrapListItem(item));
            }
            Edit::ConvertToCodeBlock(block)
        }
    };
    edits.push(convert);
    let (doc, _) = Transaction::new(edits).stage(doc).ok()?;
    Some((
        doc,
        TextBlockPosition {
            offset: at.offset - width,
            affinity: if at.offset == width {
                Affinity::Downstream
            } else {
                at.affinity
            },
            ..at
        },
    ))
}

fn list_for_marker(doc: &Document, block: NodeId, kind: ListKind) -> Option<ListTarget> {
    let (siblings, index) = siblings_and_index(doc, block);
    if let Some(&previous) = siblings[..index].last()
        && let NodeKind::List(kind::List {
            kind: preceding, ..
        }) = *doc.node(previous)?.kind()
    {
        match (preceding, kind) {
            (ListKind::Bullet, ListKind::Bullet) => return Some(ListTarget::Existing(previous)),
            (ListKind::Ordered { start }, ListKind::Ordered { start: next }) => {
                let count = u32::try_from(doc.node(previous)?.children().len()).ok()?;
                return (start.checked_add(count) == Some(next))
                    .then_some(ListTarget::Existing(previous));
            }
            _ => {}
        }
    }
    Some(ListTarget::New(kind))
}

fn shortcut_chars(block: &TextBlock<'_>) -> Vec<Option<char>> {
    let mut chars = Vec::new();
    for node in block.cursor_walk() {
        match node.kind() {
            CursorKind::Text(kind::Text(s)) => chars.extend(s.chars().map(Some)),
            CursorKind::SoftBreak(_) | CursorKind::HardBreak(_) => chars.push(Some('\n')),
            _ => chars.extend(std::iter::repeat_n(None, usize::from(node.cursor_len()))),
        }
    }
    chars
}

fn delete_range(block: NodeId, start: usize, end: usize) -> Edit {
    let at = |offset| TextBlockPosition {
        block,
        offset,
        affinity: Affinity::Downstream,
    };
    Edit::Delete(BlockSpan::new(at(start), at(end)))
}

enum Marker {
    Heading(HeadingLevel),
    Quote,
    List(ListKind),
    Fence,
    Divider,
}

impl Marker {
    fn parse(prefix: &str) -> Option<Self> {
        Some(match prefix {
            "```" => Self::Fence,
            "---" | "—-" => Self::Divider,
            _ => match prefix.strip_suffix(' ')?.trim_start_matches(' ') {
                "#" => Self::Heading(HeadingLevel::H1),
                "##" => Self::Heading(HeadingLevel::H2),
                "###" => Self::Heading(HeadingLevel::H3),
                "####" => Self::Heading(HeadingLevel::H4),
                "\"" | "“" => Self::Quote,
                "-" | "+" | "*" => Self::List(ListKind::Bullet),
                marker => {
                    let digits = marker.strip_suffix(['.', ')'])?;
                    if digits.len() > 9 || !digits.bytes().all(|b| b.is_ascii_digit()) {
                        return None;
                    }
                    Self::List(ListKind::Ordered {
                        start: digits.parse().ok()?,
                    })
                }
            },
        })
    }
}

struct Span {
    open: usize,
    close: usize,
    width: usize,
    delimiter: char,
}

// Scan only closing runs completed by this insertion. Previous text can
// supply the opening delimiter, and content beyond the caret stays intact.
fn next_span(chars: &[Option<char>], start: usize, end: usize) -> Option<Span> {
    let mut i = 0;
    let mut opener = None;
    while i < end {
        let Some(delimiter) = chars[i] else {
            i += 1;
            continue;
        };
        if !matches!(delimiter, '*' | '_' | '`') {
            i += 1;
            continue;
        }
        let first = i;
        while i < end && chars[i] == Some(delimiter) {
            i += 1;
        }
        let run = i - first;
        if let Some((open, width, mark)) = opener
            && mark == delimiter
            && run >= width
            && first > open + width
            && !chars[first - 1].is_some_and(char::is_whitespace)
        {
            if first + width <= start
                || (delimiter == '`' && (run != 1 || chars[open + width..first].contains(&None)))
            {
                opener = None;
                continue;
            }
            return Some(Span {
                open,
                close: first,
                width,
                delimiter,
            });
        }
        let boundary = first == 0
            || !(chars[first - 1].is_some_and(char::is_alphanumeric)
                || chars[first - 1] == Some('\\'));
        if boundary
            && i < end
            && !chars[i].is_some_and(char::is_whitespace)
            && (delimiter != '`' && run <= 3 || delimiter == '`' && run == 1)
        {
            opener = Some((first, run.min(2), delimiter));
        }
    }
    None
}
