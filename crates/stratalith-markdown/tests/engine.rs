use stratalith_markdown::{Markdown, MarkdownBuilder, MarkdownPlugin};

#[test]
fn empty_registry_leaves_all_markers_as_text() {
    let md = Markdown::from_rules(&[], &[]).unwrap();
    let source = "# *x* [a](b) &amp; <i> `c`\n> - y\n---";

    let doc = md.parse(source).unwrap();

    assert_eq!(doc.text_content(doc.blocks()[0]).as_deref(), Some(source));
    assert_eq!(doc.walk().count(), 2);
}

#[test]
fn custom_rule_works_without_standard_syntax() {
    use stratalith_markdown::{Inline, InlineExtension, InlineMatch, InlineValue};

    struct Arrow;
    impl InlineExtension for Arrow {
        fn id(&self) -> &'static str {
            "example.arrow"
        }
        fn marker(&self) -> char {
            '-'
        }
        fn parse(&self, source: &str) -> Option<InlineMatch> {
            source.starts_with("->").then(|| InlineMatch {
                bytes: 2,
                value: InlineValue::Node(Inline::Text("→".into())),
            })
        }
    }
    struct Typography;
    impl<'a> MarkdownPlugin<'a> for Typography {
        fn register(self, builder: MarkdownBuilder<'a>) -> MarkdownBuilder<'a> {
            builder.inline(Arrow)
        }
    }
    let md = Markdown::builder().plugin(Typography).build().unwrap();

    let doc = md.parse("# a -> **b**").unwrap();

    assert_eq!(
        doc.text_content(doc.blocks()[0]).as_deref(),
        Some("# a → **b**")
    );
}
