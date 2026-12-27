//! CommonMark syntax rules for the Stratalith Markdown engine.
mod blocks;
mod escape;
mod html;
mod inlines;
mod links;

pub use blocks::*;
pub use inlines::*;
use stratalith_markdown_core::{BlockRule, InlineRule, MarkdownBuilder, MarkdownPlugin};

/// CommonMark 0.31.2 block and inline rules, including raw HTML.
pub struct CommonMark;

impl<'a> MarkdownPlugin<'a> for CommonMark {
    fn register(self, builder: MarkdownBuilder<'a>) -> MarkdownBuilder<'a> {
        use stratalith_document::ListKind;
        use stratalith_markdown_core::{SlashAction, SlashCommand};
        builder
            .rules(COMMONMARK_BLOCKS, COMMONMARK_INLINES)
            .slash(SlashCommand {
                name: "h1",
                label: "見出し1",
                keywords: "heading 1 みだし",
                action: SlashAction::Paste("# "),
            })
            .slash(SlashCommand {
                name: "h2",
                label: "見出し2",
                keywords: "heading 2 みだし",
                action: SlashAction::Paste("## "),
            })
            .slash(SlashCommand {
                name: "h3",
                label: "見出し3",
                keywords: "heading 3 みだし",
                action: SlashAction::Paste("### "),
            })
            .slash(SlashCommand {
                name: "h4",
                label: "見出し4",
                keywords: "heading 4 みだし",
                action: SlashAction::Paste("#### "),
            })
            .slash(SlashCommand {
                name: "h5",
                label: "見出し5",
                keywords: "heading 5 みだし",
                action: SlashAction::Paste("##### "),
            })
            .slash(SlashCommand {
                name: "h6",
                label: "見出し6",
                keywords: "heading 6 みだし",
                action: SlashAction::Paste("###### "),
            })
            .slash(SlashCommand {
                name: "bullet",
                label: "箇条書き",
                keywords: "list リスト かじょうがき",
                action: SlashAction::List(ListKind::Bullet),
            })
            .slash(SlashCommand {
                name: "number",
                label: "番号付きリスト",
                keywords: "ordered list ばんごう",
                action: SlashAction::List(ListKind::Ordered { start: 1 }),
            })
            .slash(SlashCommand {
                name: "todo",
                label: "チェックリスト",
                keywords: "task タスク checkbox",
                action: SlashAction::Paste("- [ ] "),
            })
            .slash(SlashCommand {
                name: "quote",
                label: "引用",
                keywords: "blockquote いんよう",
                action: SlashAction::Quote,
            })
            .slash(SlashCommand {
                name: "code",
                label: "コードブロック",
                keywords: "fence こーど",
                action: SlashAction::Paste("```\n```"),
            })
            .slash(SlashCommand {
                name: "divider",
                label: "水平線",
                keywords: "rule 区切り線 すいへいせん",
                action: SlashAction::Paste("---"),
            })
    }
}

pub const COMMONMARK_BLOCKS: &[BlockRule<'static>] = &[
    &IndentedCode,
    &SetextHeading,
    &AtxHeading,
    &FencedCode,
    &ThematicBreak,
    &BlockQuote,
    &List,
    &HtmlBlock,
    &LinkDefinition,
    &Paragraph,
];
pub const COMMONMARK_INLINES: &[InlineRule<'static>] = &[
    &Entity,
    &Autolink,
    &InlineHtml,
    &Escape,
    &CodeSpan,
    &Image,
    &Link,
    &Emphasis,
    &LineBreak,
];
