#![cfg(feature = "commonmark")]

//! Exercise the same public surface available to a downstream application.
use stratalith_document::NodeKind;
use stratalith_markdown::{
    Block, BlockContext, BlockExtension, BlockParser, BlockState, COMMONMARK_BLOCKS,
    COMMONMARK_INLINES, Delimiter, ExtensionStart, Inline, InlineExtension, InlineMatch,
    InlineValue, Line, Markdown, MarkdownError, Step, commonmark, plugins::CommonMark,
};

struct Aside;

impl BlockExtension for Aside {
    fn id(&self) -> &'static str {
        "test.aside"
    }

    fn start(&self, _: Option<&str>, line: &str) -> Option<ExtensionStart> {
        line.starts_with('|')
            .then(|| ExtensionStart::Stream(Box::new(Body::default())))
    }
}

#[derive(Default)]
struct Body(BlockParser);

impl BlockState for Body {
    fn push(
        &mut self,
        line: Line<'_>,
        context: &mut BlockContext<'_>,
        depth: usize,
    ) -> Result<Step, MarkdownError> {
        if !line.content().starts_with('|') {
            return Ok(Step::Reject);
        }
        self.0
            .push_line(line.skip(line.indent() + 1), context, depth + 1)?;
        Ok(Step::Continue)
    }

    fn finish(self: Box<Self>, context: &mut BlockContext<'_>) -> Result<Block, MarkdownError> {
        Ok(Block::Extension(
            Aside.id(),
            String::new(),
            self.0.finish(context)?,
        ))
    }
}

struct Highlight;
impl InlineExtension for Highlight {
    fn id(&self) -> &'static str {
        "test.highlight"
    }
    fn marker(&self) -> char {
        '~'
    }

    fn parse(&self, _: &str) -> Option<InlineMatch> {
        Some(InlineMatch {
            bytes: 1,
            value: InlineValue::Delimiter(Delimiter {
                mark: '~',
                width: 1,
                opens: true,
                closes: true,
                max_width: std::num::NonZeroUsize::MIN,
                compatible: |_, _| true,
                wrap: |_, children| Inline::Strong(children),
            }),
        })
    }
}

#[test]
fn custom_container_and_delimiters_share_forward_references_with_standard_rules() {
    let md = Markdown::from_rules(
        &[&Aside, &commonmark::List, &commonmark::LinkDefinition],
        &[&Highlight, &commonmark::Link],
    )
    .unwrap();
    let source = "| - [~猫~][ref]\n| - second\n\n[ref]: /cat";

    let doc = md.parse(source).unwrap();
    let kinds = doc.walk().map(|n| n.kind()).collect::<Vec<_>>();

    assert!(matches!(kinds.as_slice(), [
        NodeKind::ExtensionBlock(_), NodeKind::List(_), NodeKind::ListItem(_),
        NodeKind::Paragraph(_), NodeKind::Link(link), NodeKind::Strong(_), NodeKind::Text(_),
        NodeKind::ListItem(_),NodeKind::Paragraph(_), NodeKind::Text(_)
    ] if link.url=="/cat"));
}

#[test]
fn each_commonmark_rule_can_be_removed_independently() {
    let cases = [
        ("indented-code", "    code"),
        ("setext-heading", "heading\n==="),
        ("atx-heading", "# heading"),
        ("fenced-code", "~~~\ncode\n~~~"),
        ("thematic-break", "***"),
        ("block-quote", "> quote"),
        ("list", "- item"),
        ("html-block", "<div>"),
        ("link-definition", "[x]: /url\n\n[x]"),
        ("paragraph", "text  "),
        ("entity", "&amp;"),
        ("autolink", "<https://example.org>"),
        ("inline-html", "x <i>"),
        ("escape", "\\*"),
        ("code-span", "`code`"),
        ("image", "![alt](/image)"),
        ("link", "[label](/url)"),
        ("emphasis", "*x*"),
        ("line-break", "x  \ny"),
    ];
    assert_eq!(
        cases.len(),
        COMMONMARK_BLOCKS.len() + COMMONMARK_INLINES.len()
    );
    let standard_md = Markdown::builder().plugin(CommonMark).build().unwrap();
    for (name, source) in cases {
        let id = format!("commonmark.{name}");
        let blocks = COMMONMARK_BLOCKS
            .iter()
            .copied()
            .filter(|r| r.id() != id)
            .collect::<Vec<_>>();
        let inlines = COMMONMARK_INLINES
            .iter()
            .copied()
            .filter(|r| r.id() != id)
            .collect::<Vec<_>>();
        let md = Markdown::from_rules(&blocks, &inlines).unwrap();
        let standard = standard_md.parse(source).unwrap();

        let changed = md.parse(source).unwrap();

        assert!(
            standard
                .walk()
                .map(|n| n.kind())
                .ne(changed.walk().map(|n| n.kind())),
            "{id}"
        );
    }
}

#[test]
fn builder_rejects_duplicate_ids_across_a_plugin_and_an_individual_rule() {
    let builder = Markdown::builder()
        .plugin(CommonMark)
        .inline(commonmark::Emphasis);

    let result = builder.build();

    assert!(matches!(result, Err(MarkdownError::Unrepresentable(_))));
}
