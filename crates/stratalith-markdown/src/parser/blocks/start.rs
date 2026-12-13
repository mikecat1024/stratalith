use super::{line::Line, markers};
use crate::{heading::LEVELS, parser::html};
use stratalith_document::{HeadingLevel, ListKind};

fn heading(line: &str) -> Option<(HeadingLevel, &str)> {
    let width = markers::atx(line.as_bytes())?;
    let level = LEVELS[width - 1];
    let body = &line[width..];
    let content = body.trim_end_matches([' ', '\t']);
    let no_hashes = content.trim_end_matches('#');
    let content = if no_hashes.ends_with([' ', '\t']) {
        no_hashes
    } else {
        content
    };
    Some((level, content.trim_matches([' ', '\t'])))
}

pub(super) struct Fence {
    marker: u8,
    width: usize,
}

impl Fence {
    fn opening(line: &str) -> Option<(Self, &str)> {
        let marker = *line.as_bytes().first()?;
        if !matches!(marker, b'`' | b'~') {
            return None;
        }
        let width = markers::run(line.as_bytes(), marker);
        let info = &line[width..];
        if !markers::opens(marker, width, info.as_bytes()) {
            return None;
        }
        Some((Self { marker, width }, info.trim_matches([' ', '\t'])))
    }

    pub(super) fn closes(&self, line: Line<'_>) -> bool {
        let markers = line.content().trim_end_matches([' ', '\t']);
        markers::closes(markers.as_bytes(), line.indent(), self.marker, self.width)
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
    let (digits, start) = markers::list(s.as_bytes())?;
    let symbol = s.as_bytes()[digits];
    let kind = if digits == 0 {
        ListKind::Bullet
    } else {
        ListKind::Ordered { start }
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
    Blank,
    Indented,
    Plain,
    Heading(HeadingLevel, &'a str),
    FencedCode { fence: Fence, info: &'a str },
    Rule,
    Quote(Line<'a>),
    Item(ListMarker<'a>),
    Html(html::End, bool),
}

impl<'a> BlockStart<'a> {
    pub(super) fn read(line: Line<'a>) -> Self {
        let s = line.content();
        if s.is_empty() {
            Self::Blank
        } else if line.indent() >= 4 {
            Self::Indented
        } else if let Some((level, text)) = heading(s) {
            Self::Heading(level, text)
        } else if let Some((fence, info)) = Fence::opening(s) {
            Self::FencedCode { fence, info }
        } else if markers::rule(s.as_bytes()) {
            Self::Rule
        } else if s.starts_with('>') {
            let body = line.skip(line.indent() + 1);
            Self::Quote(body.skip(usize::from(body.indent() > 0)))
        } else if let Some(item) = marker(line) {
            Self::Item(item)
        } else if let Some((end, interrupt)) = html::block(s) {
            Self::Html(end, interrupt)
        } else {
            Self::Plain
        }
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
        b'=' if markers::run(s.as_bytes(), b'=') == s.len() => Some(HeadingLevel::H1),
        b'-' if markers::run(s.as_bytes(), b'-') == s.len() => Some(HeadingLevel::H2),
        _ => None,
    }
}
