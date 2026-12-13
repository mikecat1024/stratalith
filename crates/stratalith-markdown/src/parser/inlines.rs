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
    cache: &'a mut HashMap<TypeId, Box<dyn Any>>,
    pub references: &'a References,
}
impl InlineInput<'_> {
    /// Use a rule-specific type as the key. Each paragraph starts with a fresh cache.
    ///
    /// ```
    /// use stratalith_markdown::{InlineExtension, InlineInput, InlineMatch, Markdown};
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
    /// # Ok::<(), stratalith_markdown::MarkdownError>(())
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

#[cfg(test)]
fn parse(source: &str, refs: &References, depth: usize) -> Result<Vec<Inline>, MarkdownError> {
    parse_with(source, refs, depth, crate::COMMONMARK_INLINES)
}

pub(super) fn parse_with(
    source: &str,
    refs: &References,
    depth: usize,
    codecs: &[crate::InlineRule<'_>],
) -> Result<Vec<Inline>, MarkdownError> {
    let mut pieces = Vec::new();
    let mut pending = Vec::<Pending>::new();
    let mut cache = HashMap::new();
    let mut offset = 0;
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
            pieces.push(Piece::Node(Inline::Text(rest[..n].into())));
            continue;
        };
        offset = start + bytes;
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::LinkTarget;

    #[test]
    fn unmatched_opener_leaves_later_matching_widths_available() {
        let refs = References::default();
        let source = "``` x `one` and ``two``";

        let nodes = parse(source, &refs, 0).unwrap();

        assert_eq!(
            nodes,
            [
                Inline::Text("``` x ".into()),
                Inline::Code("one".into()),
                Inline::Text(" and ".into()),
                Inline::Code("two".into())
            ]
        );
    }

    fn partly_closed_emphasis(width: usize) -> String {
        // Two of the three asterisks close around 'a'. One remains open.
        format!("***a** {}b", "_".repeat(width))
    }

    #[test]
    fn partly_closed_emphasis_allows_remaining_markers_at_the_nesting_limit() {
        let source = partly_closed_emphasis(127);
        let refs = References::default();

        let result = parse(&source, &refs, 0);

        assert!(result.is_ok());
    }

    #[test]
    fn partly_closed_emphasis_rejects_remaining_markers_over_the_nesting_limit() {
        let source = partly_closed_emphasis(128);
        let refs = References::default();

        let result = parse(&source, &refs, 0);

        assert!(matches!(result, Err(MarkdownError::NestingLimit)));
    }

    #[test]
    fn code_span_in_link_label_keeps_delimiters_literal() {
        let source = "[**a `]*`**](page)";
        let refs = References::default();
        let expected = [Inline::Link(
            LinkTarget {
                url: "page".into(),
                title: None,
            },
            InlineSequence::from_iter([Inline::Strong(InlineSequence::from_iter([
                Inline::Text("a ".into()),
                Inline::Code("]*".into()),
            ]))]),
        )];

        let nodes = parse(source, &refs, 0).unwrap();

        assert_eq!(nodes, expected);
    }

    #[test]
    fn inner_link_closes_before_outer_literal_brackets() {
        let source = "[outer [inner](b)](a)";
        let refs = References::default();
        let expected = [
            Inline::Text("[outer ".into()),
            Inline::Link(
                LinkTarget {
                    url: "b".into(),
                    title: None,
                },
                InlineSequence::from_iter([Inline::Text("inner".into())]),
            ),
            Inline::Text("](a)".into()),
        ];

        let nodes = parse(source, &refs, 0).unwrap();

        assert_eq!(nodes, expected);
    }
}
