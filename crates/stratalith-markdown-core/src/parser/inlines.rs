mod delimiters;
use crate::{
    Inline, InlineMatch, InlineSequence, InlineValue, MarkdownError, References, error::check_depth,
};
use delimiters::Piece;
use std::any::{Any, TypeId};
use std::collections::HashMap;

/// Byte offsets always point to the beginning of a character.
/// Caches are scoped to this source and discarded at the paragraph boundary.
pub struct InlineInput<'a> {
    pub source: &'a str,
    pub offset: usize,
    /// True only at the beginning of the first paragraph of a list item.
    pub list_item_start: bool,
    /// An exclusive span opener precedes the current position.
    pub inside_link: bool,
    cache: &'a mut HashMap<TypeId, Box<dyn Any>>,
    pub references: &'a References,
}
impl InlineInput<'_> {
    /// Use a rule-specific type as the key. Each paragraph starts with a fresh cache.
    ///
    /// ```
    /// use stratalith_markdown_core::{InlineExtension, InlineInput, InlineMatch, Markdown};
    /// struct Counter;
    /// impl InlineExtension for Counter {
    ///     fn id(&self) -> &'static str { "test.counter" }
    ///     fn marker(&self) -> char { '@' }
    ///     fn scan(&self, input: &mut InlineInput<'_>) -> Option<InlineMatch> {
    ///         let offset = input.offset;
    ///         let count = input.cache::<usize>();
    ///         assert_eq!(*count, offset);
    ///         *count += 1;
    ///         None
    ///     }
    /// }
    /// let md = Markdown::from_rules(&[], &[&Counter])?;
    ///
    /// let doc = md.parse("@@\n\n@")?;
    ///
    /// assert_eq!(doc.blocks().len(), 2);
    /// # Ok::<(), stratalith_markdown_core::MarkdownError>(())
    /// ```
    pub fn cache<T: Default + 'static>(&mut self) -> &mut T {
        self.cache
            .entry(TypeId::of::<T>())
            .or_insert_with(|| Box::<T>::default())
            .downcast_mut()
            .unwrap()
    }
}

/// Paired marker runs are resolved after higher priority spans.
pub struct Delimiter {
    pub mark: char,
    pub width: usize,
    pub opens: bool,
    pub closes: bool,
    pub max_width: std::num::NonZeroUsize,
    pub compatible: fn(&Delimiter, &Delimiter) -> bool,
    pub wrap: fn(usize, InlineSequence) -> Inline,
}

pub struct Span {
    /// Only a Close with the same key can consume this opener.
    pub closing: &'static str,
    /// An exclusive span cannot contain another exclusive span.
    pub exclusive: bool,
    pub resolve: fn(&str, &str, &References) -> Option<ResolvedSpan>,
}
pub struct ResolvedSpan {
    pub suffix_bytes: usize,
    pub wrap: Box<dyn FnOnce(InlineSequence) -> Inline>,
}

struct Pending {
    span: Span,
    start: usize,
    piece: usize,
    active: bool,
}

pub(super) fn parse_with(
    source: &str,
    refs: &References,
    depth: usize,
    list_item: bool,
    codecs: &[crate::builder::RegisteredInline<'_>],
) -> Result<Vec<Inline>, MarkdownError> {
    let mut pieces = Vec::new();
    let mut pending = Vec::<Pending>::new();
    let mut cache = HashMap::new();
    let mut offset = 0;
    let mut plain_start = 0;
    while offset < source.len() {
        let start = offset;
        let rest = &source[start..];
        let c = rest.chars().next().unwrap();
        let found = codecs.iter().find_map(|rule| {
            if !rule.matches_marker(c) {
                return None;
            }
            let found = rule.scan(&mut InlineInput {
                source,
                offset: start,
                list_item_start: list_item && start == 0,
                inside_link: pending
                    .last()
                    .is_some_and(|open| open.active && open.span.exclusive),
                cache: &mut cache,
                references: refs,
            })?;
            (found.bytes > 0 && rest.is_char_boundary(found.bytes)).then_some((rule.id(), found))
        });
        let Some((id, InlineMatch { bytes, value })) = found else {
            let n = rest
                .char_indices()
                .skip(1)
                .find(|(_, c)| codecs.iter().any(|r| r.matches_marker(*c)))
                .map_or(rest.len(), |(n, _)| n);
            offset = start + n;
            continue;
        };
        // A rule can probe every letter of a word. Allocate the literal run once.
        if plain_start < start {
            pieces.push(Piece::Node(Inline::Text(source[plain_start..start].into())));
        }
        offset = start + bytes;
        plain_start = offset;
        let literal = || Inline::Text(rest[..bytes].into());
        let node = match value {
            InlineValue::Node(node) => node,
            InlineValue::Atom(data) => Inline::Extension(crate::ParsedAtom {
                start,
                value: stratalith_document::kind::ExtensionInline {
                    id: id.into(),
                    data,
                },
            }),
            InlineValue::Delimiter(run) => {
                if run.width == 0 || run.width > bytes {
                    return Err(MarkdownError::Unrepresentable("Invalid delimiter width"));
                }
                pieces.push(Piece::Run(run));
                continue;
            }
            InlineValue::Open(span) => {
                check_depth(depth + pending.len() + 1)?;
                pending.push(Pending {
                    span,
                    start: offset,
                    piece: pieces.len(),
                    active: true,
                });
                literal()
            }
            InlineValue::Close(key) => {
                let suffix = &rest[bytes..];
                if pending.last().is_some_and(|open| open.span.closing == key)
                    && let Some(open) = pending.pop()
                    && open.active
                    && let Some(resolved) =
                        (open.span.resolve)(&source[open.start..start], suffix, refs)
                    && suffix.is_char_boundary(resolved.suffix_bytes)
                {
                    let children = delimiters::resolve(
                        pieces.drain(open.piece + 1..),
                        depth + pending.len() + 1,
                    )?;
                    pieces.pop();
                    offset += resolved.suffix_bytes;
                    plain_start = offset;
                    if open.span.exclusive {
                        invalidate(&mut pending)
                    }
                    (resolved.wrap)(children)
                } else {
                    literal()
                }
            }
            InlineValue::Exclusive(node) => {
                invalidate(&mut pending);
                node
            }
        };
        pieces.push(Piece::Node(node));
    }
    if plain_start < source.len() {
        pieces.push(Piece::Node(Inline::Text(source[plain_start..].into())));
    }
    Ok(delimiters::resolve(pieces, depth)?.into_nodes())
}

fn invalidate(pending: &mut [Pending]) {
    for outer in pending.iter_mut().rev() {
        if !outer.active || !outer.span.exclusive {
            break;
        }
        outer.active = false;
    }
}
