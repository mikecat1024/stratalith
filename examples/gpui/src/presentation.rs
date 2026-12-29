use gpui::{prelude::*, *};
use std::sync::LazyLock;
use stratalith_core::{Document, ListKind, NodeId, NodeKind};
use stratalith_view::{BlockStyle, ExtensionStyles, InlineStyle, Rule, Styles, THEME};

pub(super) static STYLES: LazyLock<Styles> = LazyLock::new(|| THEME.styles());

pub(super) static EXTENSIONS: LazyLock<ExtensionStyles> =
    LazyLock::new(|| stratalith_example_markdown::styles(&THEME));

pub(super) fn highlight(mut parent: HighlightStyle, style: InlineStyle) -> HighlightStyle {
    if style.bold {
        parent.font_weight = Some(FontWeight::BOLD);
    }
    if style.italic {
        parent.font_style = Some(FontStyle::Italic);
    }
    if let Some(width) = style.underline {
        parent.underline = Some(UnderlineStyle {
            thickness: px(width),
            ..Default::default()
        });
    }
    if let Some(color) = style.color {
        parent.color = Some(rgba(color).into());
    }
    if let Some(color) = style.background {
        parent.background_color = Some(rgba(color).into());
    }
    parent
}

pub(super) fn frame(element: Div, style: BlockStyle) -> Div {
    element
        .pl(px(style.padding.start))
        .pr(px(style.padding.end))
        .pt(px(style.padding.top))
        .pb(px(style.padding.bottom))
        .rounded(px(style.radius))
        .when_some(style.typography, |s, text| {
            s.text_size(px(text.size)).line_height(px(text.line_height))
        })
        .when(style.text.bold, |s| s.font_weight(FontWeight::BOLD))
        .when(style.text.italic, |s| s.italic())
        .when_some(style.text.color, |s, color| s.text_color(rgba(color)))
        .when_some(style.text.background, |s, color| s.bg(rgba(color)))
        .when(style.monospace, |s| s.font_family("monospace"))
        .when(style.centered, |s| s.text_center())
        .when_some(style.leading_rule, |s, rule| {
            s.border_l(px(rule.width)).border_color(rgba(rule.color))
        })
        .when_some(style.border, |s, border| {
            s.border(px(border.width)).border_color(rgba(border.color))
        })
}

pub(super) fn rule() -> Div {
    div()
        .w_full()
        .h(px(STYLES.rule.width))
        .bg(rgba(STYLES.rule.color))
}

pub(super) const CHECKBOX_SIZE: f32 = 24.;

pub(super) fn checkbox(checked: bool, foreground: Hsla) -> Div {
    let accent = rgba(THEME.link_color);
    div()
        .absolute()
        .left_0()
        .top(px((STYLES.body.line_height - CHECKBOX_SIZE) / 2.))
        .size(px(CHECKBOX_SIZE))
        .rounded(px(4.))
        .cursor_pointer()
        .when(!checked, |el| el.border_2().border_color(foreground))
        .when(checked, |el| {
            el.bg(accent)
                .flex()
                .items_center()
                .justify_center()
                .text_color(white())
                .text_size(px(19.))
                .line_height(px(CHECKBOX_SIZE))
                .child("✓")
        })
}

fn item(kind: ListKind, depth: usize, index: usize, body: Div, task: bool) -> Div {
    let list = &STYLES.list;
    let marker = match kind {
        ListKind::Bullet if task => {
            return body.pl(px((list.indent - 2. * STYLES.body.size).max(0.)));
        }
        ListKind::Bullet => list.bullets[depth.min(list.bullets.len() - 1)].to_string(),
        ListKind::Ordered { start } => format!("{}.", start as usize + index),
    };
    div()
        .flex()
        .flex_wrap()
        .child(
            div()
                .flex()
                .justify_end()
                .min_w(px(list.indent))
                .pr(px(list.marker_gap))
                .h(px(STYLES.body.line_height))
                .child(marker),
        )
        // Move the body below the marker when another indent would leave
        // less than a short line of text in the available width.
        .child(
            body.w_auto()
                .flex_grow()
                .flex_basis(px(STYLES.body.size * 8.))
                .min_w_0(),
        )
}

// Text rows are stored in document order. At a table boundary skip the
// remaining cells in the row to reach the preceding or following block.
pub(super) fn vertical_step(doc: &Document, id: NodeId, up: bool) -> Option<usize> {
    let row = doc.node(doc.node(id)?.parent()?)?;
    if !matches!(row.kind(), NodeKind::ExtensionBlock(t) if t.id == "gfm.table" && t.data.is_empty())
    {
        return None;
    }
    let rows = doc.node(row.parent()?)?.children();
    let column = row.children().iter().position(|cell| *cell == id)?;
    let width = row.children().len();
    Some(if up && rows.first() == Some(&row.id()) {
        column + 1
    } else if !up && rows.last() == Some(&row.id()) {
        width - column
    } else {
        width
    })
}

enum Children {
    Blocks,
    Task,
    List(ListKind),
    Cells {
        alignment: String,
        style: BlockStyle,
    },
}

pub(super) struct Group {
    pub(super) element: Div,
    children: Children,
    list_gap: Option<f32>,
}

impl Group {
    pub(super) fn new(doc: &Document, id: NodeId) -> Self {
        let node = doc.node(id).unwrap();
        let kind = node.kind();
        let mut block = div().w_full().flex().flex_col().gap(px(STYLES.gap));
        let mut children = Children::Blocks;
        let mut list_gap = None;
        let spacing = |tight| {
            if tight {
                STYLES.list.tight_gap
            } else {
                STYLES.gap
            }
        };
        let parent = node.parent().and_then(|id| doc.node(id));
        match kind {
            NodeKind::BlockQuote(_) => block = frame(block, STYLES.quote),
            NodeKind::List(value) => {
                children = Children::List(value.kind);
                list_gap = Some(spacing(value.tight));
            }
            NodeKind::ListItem(_) => {
                let tight =
                    matches!(parent.map(|n| n.kind()), Some(NodeKind::List(list)) if list.tight);
                if matches!(parent.map(|n| n.kind()), Some(NodeKind::List(list)) if list.kind == ListKind::Bullet)
                    && let Some(first) = node.children().first().and_then(|id| doc.node(*id))
                    && let Some(marker) = first.children().first().and_then(|id| doc.node(*id))
                    && matches!(marker.kind(), NodeKind::ExtensionInline(value) if value.id == "gfm.task")
                {
                    children = Children::Task;
                }
                list_gap = Some(spacing(tight));
            }
            NodeKind::ExtensionBlock(ext) => {
                let style = |part| Rule::resolve(&EXTENSIONS.blocks, &ext.id, &ext.data, part);
                if let Some(body) = style(None) {
                    block = frame(block, body);
                }
                match ext.id.as_str() {
                    "example.page-break" => block = rule(),
                    "example.callout" => {
                        let title = if ext.data == "warning" {
                            "Warning"
                        } else {
                            "Note"
                        };
                        block = block.child(
                            frame(div(), style(Some("title")).unwrap_or_default()).child(title),
                        );
                    }
                    "example.display" | "example.mermaid" => {
                        if let Some(NodeKind::CodeBlock(source)) = node
                            .children()
                            .first()
                            .and_then(|id| doc.node(*id))
                            .map(|n| n.kind())
                        {
                            let caption =
                                stratalith_example_markdown::preview(&ext.id, &source.code);
                            block = block.child(
                                frame(div(), style(Some("caption")).unwrap_or_default())
                                    .child(caption),
                            );
                        }
                    }
                    "gfm.table" => {
                        block = block.gap_0();
                        if ext.data.is_empty()
                            && let Some(table) = parent
                            && let NodeKind::ExtensionBlock(t) = table.kind()
                            && t.id == ext.id
                        {
                            block = block.grid().grid_cols(node.children().len() as u16);
                            let header = table.children().first() == Some(&id);
                            children = Children::Cells {
                                alignment: t.data.clone(),
                                style: Rule::resolve(
                                    &EXTENSIONS.blocks,
                                    &t.id,
                                    &t.data,
                                    Some(if header { "header" } else { "cell" }),
                                )
                                .unwrap_or_default(),
                            };
                        } else {
                            // Resolve the table width before measuring wrapped text in each row.
                            block = block.block();
                        }
                    }
                    _ => (),
                }
            }
            _ => (),
        }

        Self {
            // Nested flex columns repeatedly measure the entire remaining list.
            element: block.when(list_gap.is_some(), |block| block.block()),
            children,
            list_gap,
        }
    }

    pub(super) fn child_depth(&self, depth: usize) -> usize {
        depth + usize::from(matches!(self.children, Children::List(_)))
    }

    pub(super) fn child(mut self, depth: usize, index: usize, body: Div, task: bool) -> Self {
        let child = match &self.children {
            Children::Blocks => body,
            Children::Task if index == 0 => body,
            Children::Task => div().pl(px(2. * STYLES.body.size)).child(body),
            Children::List(kind) => item(*kind, depth, index, body, task),
            Children::Cells { alignment, style } => {
                let align = match alignment.as_bytes().get(index) {
                    Some(b'c') => TextAlign::Center,
                    Some(b'r') => TextAlign::Right,
                    _ => TextAlign::Left,
                };
                frame(div().min_w_0().text_align(align), *style).child(body)
            }
        };
        let gap = self.list_gap.filter(|_| index > 0);
        self.element = self
            .element
            .child(child.when_some(gap, |child, gap| child.mt(px(gap))));
        self
    }
}
