use super::line::Line;
use crate::parser::html;
use stratalith_document::{HeadingLevel, ListKind};

pub(super) struct Fence {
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

    pub(super) fn closes(&self, line: Line<'_>) -> bool {
        let markers = line.content().trim_end_matches([' ', '\t']);
        line.indent() <= 3
            && markers.len() >= self.width
            && markers.chars().all(|c| c == self.marker)
    }
}

pub(super) struct ListMarker<'a> {
    pub(super) kind: ListKind,
    pub(super) symbol: u8,
    pub(super) indent: usize,
    pub(super) body: Line<'a>,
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

pub(super) enum BlockStart<'a> {
    Extension(super::Extension),
    Setext(HeadingLevel),
    Blank,
    Indented,
    Plain,
    Heading(HeadingLevel, String),
    FencedCode { fence: Fence, info: &'a str },
    Rule,
    Quote(Line<'a>),
    Item(ListMarker<'a>),
    Html(html::End, bool),
}

impl<'a> BlockStart<'a> {
    pub(super) fn read(
        line: Line<'a>,
        rules: &[crate::BlockRule<'_>],
        previous: Option<&str>,
        depth: usize,
    ) -> Self {
        use crate::{BlockRule as R, ExtensionStart};
        let s = line.content();
        if s.is_empty() {
            return Self::Blank;
        }
        let indent = line.indent();
        for rule_kind in rules {
            let result = match rule_kind {
                R::IndentedCode if indent >= 4 => Self::Indented,
                _ if indent >= 4 => continue,
                R::SetextHeading
                    if previous.is_some()
                        && let Some(level) = setext_level(line) =>
                {
                    Self::Setext(level)
                }
                R::FencedCode if let Some((fence, info)) = Fence::opening(s) => {
                    Self::FencedCode { fence, info }
                }

                R::BlockQuote if s.starts_with('>') => {
                    let body = line.skip(indent + 1);
                    Self::Quote(body.skip(usize::from(body.indent() > 0)))
                }
                R::List if let Some(item) = marker(line) => Self::Item(item),
                R::Html if let Some((end, interrupt)) = html::block(s) => {
                    Self::Html(end, interrupt)
                }
                R::Extension(codec) if let Some(start) = codec.start(previous, s) => {
                    let (block, consume_previous) = match start {
                        ExtensionStart::Heading(level, text) => return Self::Heading(level, text),
                        ExtensionStart::ThematicBreak => return Self::Rule,
                        ExtensionStart::CurrentLine(block) => (block, false),
                        ExtensionStart::WithPreviousLine(block) if previous.is_some() => {
                            (block, true)
                        }
                        _ => continue,
                    };
                    Self::Extension(super::Extension {
                        id: codec.id(),
                        block,
                        consume_previous,
                        depth,
                    })
                }
                _ => continue,
            };
            return result;
        }
        Self::Plain
    }

    pub(super) fn interrupts_paragraph(&self) -> bool {
        match self {
            Self::Plain | Self::Indented => false,
            Self::Html(_, interrupt) => *interrupt,
            Self::Item(item) => {
                !item.body.blank()
                    && matches!(item.kind, ListKind::Bullet | ListKind::Ordered { start: 1 })
            }
            _ => true,
        }
    }
}

pub(super) fn setext_level(line: Line<'_>) -> Option<HeadingLevel> {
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
