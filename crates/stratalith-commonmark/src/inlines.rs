use super::{html, links};
use stratalith_document::NodeKind;
use stratalith_markdown_core::{
    Delimiter, Inline, InlineExtension, InlineInput, InlineMatch, InlineSequence, InlineValue,
    LinkTarget, References, ResolvedSpan, Span, is_punctuation,
};

use std::collections::HashMap;

// Successful searches consume their entire span. After the first unsuccessful
// search, the last occurrence of each remaining width is known.
#[derive(Default)]
struct Backticks {
    last: HashMap<usize, usize>,
    saw_end: bool,
}

impl Backticks {
    fn closing(&mut self, source: &str, start: usize, width: usize) -> Option<usize> {
        if self.saw_end && self.last.get(&width).is_none_or(|&last| last <= start) {
            return None;
        }
        let mut offset = start + width;
        while let Some(skip) = source[offset..].find('`') {
            let next = offset + skip;
            let length = source.as_bytes()[next..]
                .iter()
                .take_while(|&&b| b == b'`')
                .count();
            if length == width {
                return Some(next);
            }
            if !self.saw_end {
                self.last.insert(length, next);
            }
            offset = next + length;
        }
        self.saw_end = true;
        None
    }
}

fn run(source: &str, start: usize, mark: char) -> Delimiter {
    let rest = &source[start..];
    let width = rest.len() - rest.trim_start_matches(mark).len();
    let before = source[..start].chars().next_back();
    let after = rest[width..].chars().next();
    let left = flanking(after, before);
    let right = flanking(before, after);

    Delimiter {
        compatible: |open, close| {
            !(open.closes || close.opens)
                || !(open.width + close.width).is_multiple_of(3)
                || open.width.is_multiple_of(3)
        },
        wrap: |n, children| {
            if n == 2 {
                Inline::Strong(children)
            } else {
                Inline::Emphasis(children)
            }
        },
        max_width: std::num::NonZeroUsize::new(2).unwrap(),
        mark,
        width,
        opens: left && (mark == '*' || !right || before.is_some_and(is_punctuation)),
        closes: right && (mark == '*' || !left || after.is_some_and(is_punctuation)),
    }
}

// The right-flanking rule is the left-flanking rule read in reverse.
fn flanking(inner: Option<char>, outer: Option<char>) -> bool {
    inner.is_some_and(|c| {
        !c.is_whitespace()
            && (!is_punctuation(c) || outer.is_none_or(|o| o.is_whitespace() || is_punctuation(o)))
    })
}

pub struct Autolink;
pub struct Escape;
pub struct CodeSpan;
pub struct LineBreak;
pub struct Image;
pub struct Link;
pub struct Emphasis;

impl InlineExtension for Autolink {
    fn id(&self) -> &'static str {
        "commonmark.autolink"
    }
    fn marker(&self) -> char {
        '<'
    }
    fn parse(&self, source: &str) -> Option<InlineMatch> {
        let (label, url, bytes) = html::autolink(source)?;
        Some(InlineMatch {
            bytes,
            value: InlineValue::Exclusive(Inline::Link(
                LinkTarget { url, title: None },
                InlineSequence::from_iter([Inline::Text(label.into())]),
            )),
        })
    }
}
impl InlineExtension for Escape {
    fn id(&self) -> &'static str {
        "commonmark.escape"
    }
    fn marker(&self) -> char {
        '\\'
    }
    fn escapes_punctuation(&self) -> bool {
        true
    }
    fn parse(&self, source: &str) -> Option<InlineMatch> {
        let escaped = source.strip_prefix('\\')?.chars().next()?;
        let value = match escaped {
            '\n' => InlineValue::Node(Inline::HardBreak),
            c if c.is_ascii_punctuation() => InlineValue::Node(Inline::Text(c.into())),
            _ => return None,
        };
        Some(InlineMatch { bytes: 2, value })
    }
}
impl InlineExtension for LineBreak {
    fn id(&self) -> &'static str {
        "commonmark.line-break"
    }
    fn marker(&self) -> char {
        '\n'
    }
    fn matches_marker(&self, c: char) -> bool {
        matches!(c, '\n' | ' ')
    }
    fn scan(&self, input: &mut InlineInput<'_>) -> Option<InlineMatch> {
        let source = &input.source[input.offset..];
        let tail = source.trim_start_matches(' ');
        let spaces = source.len() - tail.len();
        if !tail.starts_with('\n') {
            return Some(InlineMatch {
                bytes: spaces,
                value: InlineValue::Node(Inline::Text(source[..spaces].into())),
            });
        }
        Some(InlineMatch {
            bytes: spaces + 1,
            value: InlineValue::Node(if spaces >= 2 {
                Inline::HardBreak
            } else {
                Inline::SoftBreak
            }),
        })
    }
}
impl InlineExtension for CodeSpan {
    fn id(&self) -> &'static str {
        "commonmark.code-span"
    }
    fn marker(&self) -> char {
        '`'
    }
    fn supports(&self, kind: &NodeKind) -> bool {
        matches!(kind, NodeKind::Code(_))
    }
    fn scan(&self, input: &mut InlineInput<'_>) -> Option<InlineMatch> {
        let source = input.source;
        let start = input.offset;
        let rest = &source[start..];
        let width = rest.len() - rest.trim_start_matches('`').len();
        let Some(end) = input.cache::<Backticks>().closing(source, start, width) else {
            return Some(InlineMatch {
                bytes: width,
                value: InlineValue::Node(Inline::Text(rest[..width].into())),
            });
        };
        let literal = source[start + width..end].replace('\n', " ");
        let padded =
            literal.starts_with(' ') && literal.ends_with(' ') && literal.contains(|c| c != ' ');
        let code = if padded {
            literal[1..literal.len() - 1].to_owned()
        } else {
            literal
        };
        Some(InlineMatch {
            bytes: end - start + width,
            value: InlineValue::Node(Inline::Code(code)),
        })
    }
}

fn label(source: &str, marker: &str, span: Span) -> Option<InlineMatch> {
    if source.starts_with(']') {
        return Some(InlineMatch {
            bytes: 1,
            value: InlineValue::Close("]"),
        });
    }
    source.starts_with(marker).then_some(InlineMatch {
        bytes: marker.len(),
        value: InlineValue::Open(span),
    })
}
fn target(
    label: &str,
    suffix: &str,
    refs: &References,
    wrap: fn(LinkTarget, InlineSequence) -> Inline,
) -> Option<ResolvedSpan> {
    let (target, suffix_bytes) =
        links::inline(suffix).or_else(|| links::resolve(refs, label, suffix))?;
    Some(ResolvedSpan {
        suffix_bytes,
        wrap: Box::new(move |children| wrap(target, children)),
    })
}
impl InlineExtension for Image {
    fn id(&self) -> &'static str {
        "commonmark.image"
    }
    fn marker(&self) -> char {
        '!'
    }
    fn matches_marker(&self, c: char) -> bool {
        matches!(c, '!' | ']')
    }
    fn parse(&self, source: &str) -> Option<InlineMatch> {
        label(
            source,
            "![",
            Span {
                closing: "]",
                exclusive: false,
                resolve: |s, t, r| target(s, t, r, Inline::Image),
            },
        )
    }
}
impl InlineExtension for Link {
    fn id(&self) -> &'static str {
        "commonmark.link"
    }
    fn marker(&self) -> char {
        '['
    }
    fn matches_marker(&self, c: char) -> bool {
        matches!(c, '[' | ']')
    }
    fn parse(&self, source: &str) -> Option<InlineMatch> {
        label(
            source,
            "[",
            Span {
                closing: "]",
                exclusive: true,
                resolve: |s, t, r| target(s, t, r, Inline::Link),
            },
        )
    }
}
impl InlineExtension for Emphasis {
    fn id(&self) -> &'static str {
        "commonmark.emphasis"
    }
    fn marker(&self) -> char {
        '*'
    }
    fn matches_marker(&self, c: char) -> bool {
        matches!(c, '*' | '_')
    }
    fn supports(&self, kind: &NodeKind) -> bool {
        matches!(kind, NodeKind::Emphasis(_) | NodeKind::Strong(_))
    }
    fn scan(&self, input: &mut InlineInput<'_>) -> Option<InlineMatch> {
        let delimiter = run(
            input.source,
            input.offset,
            input.source[input.offset..].chars().next()?,
        );
        Some(InlineMatch {
            bytes: delimiter.width,
            value: InlineValue::Delimiter(delimiter),
        })
    }
}

pub struct Entity;
pub struct InlineHtml;

impl InlineExtension for Entity {
    fn id(&self) -> &'static str {
        "commonmark.entity"
    }
    fn marker(&self) -> char {
        '&'
    }
    fn parse(&self, source: &str) -> Option<InlineMatch> {
        let (text, bytes) = crate::escape::entity(source)?;
        Some(InlineMatch {
            bytes,
            value: InlineValue::Node(Inline::Text(text)),
        })
    }
}
impl InlineExtension for InlineHtml {
    fn id(&self) -> &'static str {
        "commonmark.inline-html"
    }
    fn marker(&self) -> char {
        '<'
    }
    fn parse(&self, source: &str) -> Option<InlineMatch> {
        let bytes = html::inline(source)?;
        Some(InlineMatch {
            bytes,
            value: InlineValue::Node(Inline::Html(source[..bytes].into())),
        })
    }
}
