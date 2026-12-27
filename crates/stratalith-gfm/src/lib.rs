//! GitHub Flavored Markdown for the Stratalith editor.
//!
//! ```
//! use stratalith_gfm::Gfm;
//! use stratalith_markdown_core::Markdown;
//! let source = "| Status |\n| --- |\n| ~~old~~ |\n";
//!
//! let md = Markdown::builder().plugin(Gfm).build()?;
//! let doc = md.parse(source)?;
//! let output = md.serialize(&doc)?;
//!
//! assert_eq!(output, source);
//! # Ok::<(), stratalith_markdown_core::MarkdownError>(())
//! ```

mod autolink;
mod inlines;
mod tables;
mod tasks;

use stratalith_commonmark::CommonMark;
use stratalith_markdown_core::{MarkdownBuilder, MarkdownPlugin, SlashAction, SlashCommand};
use stratalith_view::{BlockPresentation, BlockStyle, Rule, Theme};

/// Includes CommonMark, tables, task markers, strikethrough and extended autolinks.
/// Task markers and struck text are atomic inline objects. Inner Markdown in a
/// strike is preserved as source. Raw HTML is retained for Markdown export.
pub struct Gfm;

impl<'a> MarkdownPlugin<'a> for Gfm {
    fn register(self, builder: MarkdownBuilder<'a>) -> MarkdownBuilder<'a> {
        builder
            .inline(tasks::Task)
            .plugin(CommonMark)
            .block(tables::Tables)
            .inline(inlines::Strike)
            .inline(autolink::Autolink)
            .slash(SlashCommand {
                name: "todo",
                label: "チェックリスト",
                keywords: "task タスク checkbox",
                action: SlashAction::Paste("- [ ] "),
            })
            .slash(SlashCommand {
                name: "table",
                label: "表",
                keywords: "table テーブル ひょう",
                action: SlashAction::Paste("| | |\n| --- | --- |\n| | |"),
            })
    }
}

impl BlockPresentation for Gfm {
    fn block_styles(&self, theme: &Theme, rules: &mut Vec<Rule<BlockStyle>>) {
        tables::Tables.block_styles(theme, rules);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use stratalith_document::NodeKind;
    use stratalith_markdown_core::Markdown;

    #[test]
    fn task_inserted_by_slash_accepts_a_label_and_toggles_without_losing_it() {
        use stratalith_core::{Affinity, BlockSpan, Command, EditorEngine, TextBlockPosition};
        use stratalith_document::builder::{document, paragraph};
        let md = Markdown::builder().plugin(Gfm).build().unwrap();
        let doc = document([paragraph([])]).unwrap();
        let start = TextBlockPosition {
            block: doc.blocks()[0],
            offset: 0,
            affinity: Affinity::Downstream,
        };
        let mut editor = EditorEngine::new(doc, BlockSpan::caret(start)).unwrap();
        let insert = md
            .slash_command(&editor, editor.selection(), "todo")
            .unwrap()
            .unwrap();
        editor.execute(insert, editor.selection(), None).unwrap();
        editor
            .execute(Command::InsertText("確認".into()), editor.selection(), None)
            .unwrap();
        let at = TextBlockPosition {
            block: editor.view().selection_positions().focus().block,
            ..start
        };

        let toggle = md.activate_inline(editor.document(), at).unwrap();
        editor.execute(toggle, editor.selection(), None).unwrap();
        let output = md.serialize(editor.document()).unwrap();

        assert_eq!(output, "- [x] 確認\n");
    }

    #[test]
    fn task_markers_require_the_first_paragraph_of_an_item() {
        let md = Markdown::builder().plugin(Gfm).build().unwrap();
        let source = "[x] plain\n\n- [ ] parent\n  - [X] nested\n- [x]other\n- text\n\n  [ ] later\n- \\[x] literal";

        let doc = md.parse(source).unwrap();
        let markers = doc
            .walk()
            .filter_map(|node| match node.kind() {
                NodeKind::ExtensionInline(value) if value.id == "gfm.task" => {
                    Some(value.data.as_str())
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        let output = md.serialize(&doc).unwrap();

        assert_eq!(markers, ["[ ]", "[X]"]);
        assert!(output.contains("- [ ] parent"));
    }

    #[test]
    fn only_matching_single_and_double_tildes_form_strikes() {
        let md = Markdown::builder().plugin(Gfm).build().unwrap();
        let source = "a ~one~ ~~二~~ `~~code~~` ~~~three~~~ ~~ spaced ~~";

        let doc = md.parse(source).unwrap();
        let strikes = doc
            .walk()
            .filter_map(|node| match node.kind() {
                NodeKind::ExtensionInline(value) if value.id == "gfm.strikethrough" => {
                    Some(value.data.as_str())
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        let output = md.serialize(&doc).unwrap();

        assert_eq!(strikes, ["one", "二"]);
        assert!(output.contains("~~one~~ ~~二~~"));
    }

    #[test]
    fn bare_links_exclude_punctuation_and_do_not_override_explicit_links() {
        let md = Markdown::builder().plugin(Gfm).build().unwrap();
        let source = "See (https://example.org/a(b)), www.example.org. Me+tag@example.org! [www.example.org](/local) `a@b.co`";

        let doc = md.parse(source).unwrap();
        let urls = doc
            .walk()
            .filter_map(|node| match node.kind() {
                NodeKind::Link(link) => Some(link.url.as_str()),
                _ => None,
            })
            .collect::<Vec<_>>();
        let output = md.serialize(&doc).unwrap();

        assert_eq!(
            urls,
            [
                "https://example.org/a(b)",
                "http://www.example.org",
                "mailto:Me+tag@example.org",
                "/local"
            ]
        );
        assert!(output.contains(r"[www\.example.org](</local>)"));
    }

    #[test]
    fn literal_commonmark_text_survives_export_to_gfm() {
        let common = Markdown::builder().plugin(CommonMark).build().unwrap();
        let md = Markdown::builder().plugin(Gfm).build().unwrap();
        let doc = common
            .parse("- [x] ~~text~~ https://example.org www.example.org a@b.co")
            .unwrap();

        let output = md.serialize(&doc).unwrap();
        let restored = md.parse(&output).unwrap();

        assert!(!restored.walk().any(|node| matches!(
            node.kind(),
            NodeKind::ExtensionInline(_) | NodeKind::Link(_)
        )));
    }
}
