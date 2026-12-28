use stratalith_markdown_core::{
    Inline, InlineExtension, InlineInput, InlineMatch, InlineSequence, InlineValue, LinkTarget,
};

pub(super) struct Autolink;

fn local(c: char) -> bool {
    c.is_ascii_alphanumeric() || ".-_+".contains(c)
}

fn domain(host: &str) -> bool {
    host.contains('.')
        && host.split('.').all(|label| {
            !label.is_empty()
                && !label.starts_with('-')
                && !label.ends_with('-')
                && label
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'-')
        })
}

fn email(source: &str) -> Option<&str> {
    let name = source.trim_start_matches(local);
    let rest = name.strip_prefix('@')?;
    let end = rest
        .find(|c: char| !c.is_ascii_alphanumeric() && !".-".contains(c))
        .unwrap_or(rest.len());
    let host = rest[..end].trim_end_matches('.');
    if name.len() == source.len() || !domain(host) || rest[end..].starts_with(['_', '@']) {
        return None;
    }
    Some(&source[..source.len() - rest.len() + host.len()])
}

fn url(source: &str) -> Option<&str> {
    let prefix = ["https://", "http://", "www."].into_iter().find(|prefix| {
        source
            .get(..prefix.len())
            .is_some_and(|s| s.eq_ignore_ascii_case(prefix))
    })?;
    let mut label = source
        .split(|c: char| c.is_whitespace() || c == '<')
        .next()?;
    let mut extra = label
        .matches(')')
        .count()
        .saturating_sub(label.matches('(').count());
    while let Some(c) = label.chars().next_back() {
        if c == ')' && extra > 0 {
            extra -= 1;
        } else if c == ';'
            && let Some((before, entity)) = label[..label.len() - 1].rsplit_once('&')
            && !entity.is_empty()
            && entity.bytes().all(|b| b.is_ascii_alphabetic())
        {
            label = before;
            continue;
        } else if !".,;:!?*_~".contains(c) {
            break;
        }
        label = &label[..label.len() - 1];
    }
    let host = label
        .strip_prefix(&source[..prefix.len()])?
        .split(['/', ':', '?', '#'])
        .next()?;
    domain(host).then_some(label)
}

impl InlineExtension for Autolink {
    fn id(&self) -> &'static str {
        "gfm.autolink"
    }
    fn marker(&self) -> char {
        '@'
    }
    fn matches_marker(&self, c: char) -> bool {
        local(c)
    }

    fn escape_literal(&self, text: &str, offset: usize) -> bool {
        let before = &text[..offset];
        let follows = |prefix: &str| {
            before
                .get(before.len().saturating_sub(prefix.len())..)
                .is_some_and(|s| s.eq_ignore_ascii_case(prefix))
        };
        match text.as_bytes()[offset] {
            b'@' => before.ends_with(local),
            b'.' => follows("www"),
            b':' => text[offset..].starts_with("://") && (follows("http") || follows("https")),
            _ => false,
        }
    }

    fn scan(&self, input: &mut InlineInput<'_>) -> Option<InlineMatch> {
        let previous = input.source[..input.offset].chars().next_back();
        if input.inside_link {
            return None;
        }
        let source = &input.source[input.offset..];
        let (label, url) = if previous.is_none_or(|c| c.is_whitespace() || "(*_~".contains(c))
            && let Some(label) = url(source)
        {
            let target = if label[..4].eq_ignore_ascii_case("www.") {
                format!("http://{label}")
            } else {
                label.into()
            };
            (label, target)
        } else {
            if previous.is_some_and(|c| local(c) || c == '@') {
                return None;
            }
            let label = email(source)?;
            (label, format!("mailto:{label}"))
        };
        Some(InlineMatch {
            bytes: label.len(),
            value: InlineValue::Exclusive(Inline::Link(
                LinkTarget { url, title: None },
                InlineSequence::from_iter([Inline::Text(label.into())]),
            )),
        })
    }
}
