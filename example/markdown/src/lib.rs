//! Plug-ins selected by both example editors.

mod callouts;
mod objects;

/// ```
/// use stratalith_example_markdown::dialect;
/// let source = "[[Help]]";
///
/// let document = dialect().parse(source).unwrap();
///
/// assert_eq!(dialect().serialize(&document).unwrap(), "[[Help]]\n");
/// ```
pub fn dialect() -> stratalith_markdown::Markdown<'static> {
    use stratalith_markdown::{Markdown, SlashAction, SlashCommand, plugins::CommonMark};
    Markdown::builder()
        .block(objects::MERMAID)
        .block(objects::DISPLAY)
        .block(objects::PageBreak)
        .block(callouts::Callouts)
        .inline(objects::WIKI)
        .inline(objects::MATH)
        .plugin(CommonMark)
        .block(tables::Tables)
        .slash(SlashCommand {
            name: "table",
            label: "表",
            keywords: "table テーブル ひょう",
            action: SlashAction::Paste("| | |\n| --- | --- |\n| | |"),
        })
        .slash(SlashCommand {
            name: "math",
            label: "数式",
            keywords: "math すうしき latex 公式",
            action: SlashAction::Paste("$$\n\n$$"),
        })
        .slash(SlashCommand {
            name: "mermaid",
            label: "Mermaid 図",
            keywords: "フローチャート diagram 図表",
            action: SlashAction::Paste("```mermaid\n\n```"),
        })
        .build()
        .expect("valid example syntax")
}
mod tables;

fn exit_block(
    doc: &stratalith_document::Document,
    node: &stratalith_document::Node,
    remove: Option<stratalith_document::NodeId>,
) -> Option<stratalith_core::Command> {
    use stratalith_document::{Affinity, Edit, TextBlockPosition, Transaction, kind};
    let parent = node.parent();
    let siblings = parent
        .and_then(|id| doc.node(id))
        .map_or(doc.blocks(), |parent| parent.children());
    let index = siblings.iter().position(|id| *id == node.id())?;
    let block = doc.unissued_node_ids().next()?;
    Some(stratalith_core::Command::ApplyTransaction {
        transaction: Transaction::new(remove.into_iter().map(Edit::RemoveNode).chain([
            Edit::InsertNode {
                id: block,
                parent,
                index: index + usize::from(remove != Some(node.id())),
                kind: kind::Paragraph.into(),
            },
        ])),
        caret: TextBlockPosition {
            block,
            offset: 0,
            affinity: Affinity::Downstream,
        },
    })
}

#[cfg(test)]
mod tests;

/// Preview simple flowchart edges as inert text while keeping the source editable.
///
/// ```
/// let source = "flowchart TD\n  A --> B;";
///
/// let caption = stratalith_example_markdown::preview("example.mermaid", source);
///
/// assert_eq!(caption, "A → B");
/// ```
pub fn preview(id: &str, source: &str) -> String {
    if id != "example.mermaid" {
        return if source.is_empty() {
            "Math".into()
        } else {
            source.into()
        };
    }
    let label = |text: &str| {
        !text.is_empty()
            && text
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
    };
    let edges: Vec<_> = source
        .lines()
        .filter_map(|line| {
            let (a, b) = line.trim().trim_end_matches(';').split_once("-->")?;
            let a = a.trim();
            let b = b.trim();
            (label(a) && label(b)).then(|| format!("{a} → {b}"))
        })
        .collect();
    if edges.is_empty() {
        "Mermaid".into()
    } else {
        edges.join("\n")
    }
}

/// Build the presentation rules for the same extensions as [dialect].
///
/// ```
/// use stratalith_example_markdown::styles;
/// use stratalith_view::{PLAIN, Rule};
///
/// let extensions = styles(&PLAIN);
///
/// let wiki = Rule::resolve(&extensions.inlines, "example.wiki", "Guide", None).unwrap();
/// assert_eq!(wiki.color, Some(PLAIN.link_color));
/// ```
pub fn styles(theme: &stratalith_view::Theme) -> stratalith_view::ExtensionStyles {
    use stratalith_view::{BlockPresentation, ExtensionStyles, InlinePresentation};
    let mut rules = ExtensionStyles::default();
    callouts::Callouts.block_styles(theme, &mut rules.blocks);
    objects::DISPLAY.block_styles(theme, &mut rules.blocks);
    objects::MERMAID.block_styles(theme, &mut rules.blocks);
    tables::Tables.block_styles(theme, &mut rules.blocks);
    objects::WIKI.inline_styles(theme, &mut rules.inlines);
    objects::MATH.inline_styles(theme, &mut rules.inlines);
    rules
}
