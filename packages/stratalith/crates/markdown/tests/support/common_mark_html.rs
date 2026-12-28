use stratalith_document::kind;
use stratalith_document::{Document, HeadingLevel, ListKind, NodeId, NodeKind};

fn escape(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}

fn uri(s: &str) -> String {
    let mut out = String::new();
    for b in s.bytes() {
        if b.is_ascii_alphanumeric() || b"-._~:/?#@!$&'()*+,;=%".contains(&b) {
            out.push(b as char);
        } else {
            out.push_str(&format!("%{b:02X}"));
        }
    }
    escape(&out)
}

pub(super) fn render(doc: &Document, ids: &[NodeId], tight: bool, alt: bool) -> String {
    ids.iter()
        .map(|id| {
            let node = doc.node(*id).unwrap();
            let children = |tight, alt| render(doc, node.children(), tight, alt);
            let kind = node.kind();
            match kind {
                NodeKind::Paragraph(_) if tight => children(false, false),
                NodeKind::Paragraph(_) => format!("<p>{}</p>\n", children(false, false)),
                NodeKind::Heading(kind::Heading { level }) => {
                    let n = match level {
                        HeadingLevel::H1 => 1,
                        HeadingLevel::H2 => 2,
                        HeadingLevel::H3 => 3,
                        HeadingLevel::H4 => 4,
                        HeadingLevel::H5 => 5,
                        HeadingLevel::H6 => 6,
                    };
                    format!("<h{n}>{}</h{n}>\n", children(false, false))
                }
                NodeKind::BlockQuote(_) => {
                    format!("<blockquote>\n{}</blockquote>\n", children(false, false))
                }
                NodeKind::ThematicBreak(_) => "<hr />\n".into(),
                NodeKind::CodeBlock(kind::CodeBlock { language, code }) => {
                    let class = language
                        .as_deref()
                        .and_then(|s| s.split_whitespace().next())
                        .map(|s| format!(" class=\"language-{}\"", escape(s)))
                        .unwrap_or_default();
                    format!("<pre><code{class}>{}</code></pre>\n", escape(code))
                }
                NodeKind::BlockHtml(kind::BlockHtml(s)) => s.clone(),
                NodeKind::ExtensionInline(_) | NodeKind::ExtensionBlock(_) => {
                    unreachable!("CommonMark has no extension blocks")
                }
                NodeKind::List(kind::List { kind, tight }) => {
                    let (tag, attr) = match kind {
                        ListKind::Bullet => ("ul", String::new()),
                        ListKind::Ordered { start: 1 } => ("ol", String::new()),
                        ListKind::Ordered { start } => ("ol", format!(" start=\"{start}\"")),
                    };
                    format!("<{tag}{attr}>\n{}</{tag}>\n", children(*tight, false))
                }
                NodeKind::ListItem(_) => {
                    let mut value = String::from("<li>");
                    let mut prev_inline = false;
                    for &child in node.children() {
                        let inline = tight
                            && matches!(doc.node(child).unwrap().kind(), NodeKind::Paragraph(_));
                        if !inline && (prev_inline || value == "<li>") {
                            value.push('\n');
                        }
                        value.push_str(&render(doc, &[child], tight, false));
                        prev_inline = inline;
                    }
                    value.push_str("</li>\n");
                    value
                }
                NodeKind::Text(kind::Text(s)) => escape(s),
                NodeKind::SoftBreak(_) => "\n".into(),
                NodeKind::HardBreak(_) if alt => "\n".into(),
                NodeKind::HardBreak(_) => "<br />\n".into(),
                NodeKind::Code(kind::Code(s)) if alt => escape(s),
                NodeKind::Code(kind::Code(s)) => format!("<code>{}</code>", escape(s)),
                NodeKind::InlineHtml(kind::InlineHtml(s)) if alt => escape(s),
                NodeKind::InlineHtml(kind::InlineHtml(s)) => s.clone(),
                _ if alt => children(false, true),
                NodeKind::Strong(_) => format!("<strong>{}</strong>", children(false, false)),
                NodeKind::Emphasis(_) => format!("<em>{}</em>", children(false, false)),
                NodeKind::Link(kind::Link { url, title })
                | NodeKind::Image(kind::Image { url, title }) => {
                    let title = title
                        .as_ref()
                        .filter(|s| !s.is_empty())
                        .map(|s| format!(" title=\"{}\"", escape(s)))
                        .unwrap_or_default();
                    let url = uri(url);
                    if matches!(kind, NodeKind::Image(_)) {
                        format!(
                            "<img src=\"{url}\" alt=\"{}\"{title} />",
                            children(false, true)
                        )
                    } else {
                        format!("<a href=\"{url}\"{title}>{}</a>", children(false, false))
                    }
                }
            }
        })
        .collect()
}
