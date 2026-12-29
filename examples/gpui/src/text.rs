use super::presentation::{EXTENSIONS, STYLES, highlight};
use gpui::{
    App, Bounds, Element, ElementId, GlobalElementId, HighlightStyle, InspectorElementId,
    IntoElement, LayoutId, Pixels, StyledText, TextLayout, Window, px,
};
use std::ops::Range;
use stratalith_core::kind;
use stratalith_core::{Affinity, Document, NodeId, NodeKind, TextBlockPosition};

/// Keep text measured for caret navigation while skipping glyph painting outside the viewport.
pub(super) struct EditorText(pub(super) StyledText);

impl IntoElement for EditorText {
    type Element = Self;

    fn into_element(self) -> Self::Element {
        self
    }
}

impl Element for EditorText {
    type RequestLayoutState = ();
    type PrepaintState = ();

    fn id(&self) -> Option<ElementId> {
        None
    }

    fn source_location(&self) -> Option<&'static std::panic::Location<'static>> {
        None
    }

    fn request_layout(
        &mut self,
        id: Option<&GlobalElementId>,
        inspector: Option<&InspectorElementId>,
        window: &mut Window,
        cx: &mut App,
    ) -> (LayoutId, ()) {
        self.0.request_layout(id, inspector, window, cx)
    }

    fn prepaint(
        &mut self,
        id: Option<&GlobalElementId>,
        inspector: Option<&InspectorElementId>,
        bounds: Bounds<Pixels>,
        layout: &mut (),
        window: &mut Window,
        cx: &mut App,
    ) {
        self.0.prepaint(id, inspector, bounds, layout, window, cx);
    }

    fn paint(
        &mut self,
        id: Option<&GlobalElementId>,
        inspector: Option<&InspectorElementId>,
        bounds: Bounds<Pixels>,
        layout: &mut (),
        prepaint: &mut (),
        window: &mut Window,
        cx: &mut App,
    ) {
        let viewport = window.content_mask().bounds;
        // Glyphs and their decorations can extend beyond the line box.
        let margin = self.0.layout().line_height();
        if bounds.bottom() + margin >= viewport.top() && bounds.top() - margin <= viewport.bottom()
        {
            self.0
                .paint(id, inspector, bounds, layout, prepaint, window, cx);
        }
    }
}

/// Byte boundaries in the displayed string for each engine offset. Images and
/// raw HTML each occupy one engine unit even when their labels span many bytes.
pub(super) struct BlockText {
    pub(super) id: NodeId,
    pub(super) task: Option<bool>,
    pub(super) start: usize,
    pub(super) text: String,
    pub(super) boundaries: Vec<usize>,
    pub(super) styles: Vec<(Range<usize>, HighlightStyle)>,
    pub(super) images: Vec<String>,
    pub(super) links: Vec<(Range<usize>, String)>,
    pub(super) layout: Option<TextLayout>,
}

impl BlockText {
    pub(super) fn rows(doc: &Document) -> Vec<Self> {
        let mut start = 0;
        doc.walk()
            .filter_map(|node| Self::new(doc, node.id()))
            .map(|mut row| {
                row.start = start;
                start += row.text.len() + 1;
                row
            })
            .collect()
    }

    pub(super) fn empty(id: NodeId) -> Self {
        Self {
            id,
            task: None,
            start: 0,
            text: String::new(),
            boundaries: vec![0],
            styles: Vec::new(),
            images: Vec::new(),
            links: Vec::new(),
            layout: None,
        }
    }

    fn new(doc: &Document, id: NodeId) -> Option<Self> {
        let node = doc.node(id)?;
        let mut block = Self::empty(id);
        match node.kind() {
            NodeKind::CodeBlock(kind::CodeBlock { code, .. }) => {
                block.push(code, false, HighlightStyle::default())
            }
            NodeKind::Paragraph(_) | NodeKind::Heading(_) => {
                for &child in node.children() {
                    block.inline(doc, child, HighlightStyle::default());
                }
                if block.task == Some(true) {
                    for (_, style) in block.styles.iter_mut().skip(1) {
                        style.color = Some(gpui::rgba(STYLES.placeholder).into());
                        style.strikethrough = Some(gpui::StrikethroughStyle {
                            thickness: px(1.5),
                            ..Default::default()
                        });
                    }
                }
            }
            _ => return None,
        }
        Some(block)
    }

    fn push(&mut self, text: &str, atomic: bool, style: HighlightStyle) {
        let start = self.text.len();
        self.text.push_str(text);
        if atomic {
            self.boundaries.push(self.text.len());
        } else {
            self.boundaries
                .extend(text.char_indices().map(|(i, c)| start + i + c.len_utf8()));
        }
        self.styles.push((start..self.text.len(), style));
    }

    fn inline(&mut self, doc: &Document, id: NodeId, mut style: HighlightStyle) {
        let node = doc.node(id).unwrap();
        let kind = node.kind();
        match kind {
            NodeKind::Paragraph(_)
            | NodeKind::Heading(_)
            | NodeKind::BlockQuote(_)
            | NodeKind::List(_)
            | NodeKind::ListItem(_)
            | NodeKind::ThematicBreak(_)
            | NodeKind::ExtensionBlock(_)
            | NodeKind::BlockHtml(_)
            | NodeKind::CodeBlock(_) => return,
            NodeKind::ExtensionInline(value) => {
                if value.id == "gfm.task" && self.text.is_empty() {
                    self.task = Some(value.data != "[ ]");
                    // Reserve two ems for the checkbox and gap as one caret step.
                    return self.push("\u{2003}\u{2003}", true, style);
                }
                if value.id == "gfm.strikethrough" {
                    style.strikethrough = Some(gpui::StrikethroughStyle {
                        thickness: px(1.),
                        ..Default::default()
                    });
                }
                let label = if value.data.is_empty() {
                    &value.id
                } else {
                    &value.data
                };
                let atom = stratalith_view::Rule::resolve(
                    &EXTENSIONS.inlines,
                    &value.id,
                    &value.data,
                    None,
                )
                .unwrap_or_default();
                return self.push(label, true, highlight(style, atom));
            }
            NodeKind::Text(kind::Text(value)) => return self.push(value, false, style),
            NodeKind::InlineHtml(kind::InlineHtml(value)) | NodeKind::Code(kind::Code(value)) => {
                style = highlight(style, STYLES.inline_code);
                return self.push(value, matches!(kind, NodeKind::InlineHtml(_)), style);
            }
            NodeKind::SoftBreak(_) | NodeKind::HardBreak(_) => {
                return self.push("\n", false, style);
            }
            NodeKind::Strong(_) => style = highlight(style, STYLES.strong),
            NodeKind::Emphasis(_) => style = highlight(style, STYLES.emphasis),
            NodeKind::Link(kind::Link { url, .. }) => {
                let start = self.text.len();
                style = highlight(style, STYLES.link);
                for &child in node.children() {
                    self.inline(doc, child, style);
                }
                if let Ok(url) = gpui::http_client::Url::parse(url)
                    && matches!(url.scheme(), "https" | "http" | "mailto")
                {
                    self.links.push((start..self.text.len(), url.into()));
                }
                return;
            }
            NodeKind::Image(kind::Image { url, .. }) => {
                if let Ok(url) = gpui::http_client::Url::parse(url)
                    && matches!(url.scheme(), "http" | "https")
                {
                    self.images.push(url.into());
                }
                let start = self.text.len();
                let offset = self.boundaries.len();
                for &child in node.children() {
                    self.inline(doc, child, style);
                }
                if start == self.text.len() {
                    self.text.push('\u{fffc}');
                }
                self.boundaries.truncate(offset);
                self.boundaries.push(self.text.len());
                return;
            }
        }
        for &child in node.children() {
            self.inline(doc, child, style);
        }
    }

    pub(super) fn logical_line(&self, byte: usize) -> Range<usize> {
        let start = self.text[..byte].rfind('\n').map_or(0, |i| i + 1);
        let end = self.text[byte..]
            .find('\n')
            .map_or(self.text.len(), |i| byte + i);
        start..end
    }

    pub(super) fn line_edge(&self, byte: usize, end: bool) -> TextBlockPosition {
        if let Some(layout) = &self.layout
            && let Some(mut point) = layout.position_for_index(byte)
        {
            let bounds = layout.bounds();
            point.y += layout.line_height() * 0.5;
            point.x = if end {
                bounds.right() + px(1.)
            } else {
                bounds.left() - px(1.)
            };
            return self.position(
                layout
                    .index_for_position(point)
                    .unwrap_or_else(|index| index),
            );
        }
        let line = self.logical_line(byte);
        self.position(if end { line.end } else { line.start })
    }

    pub(super) fn position(&self, byte: usize) -> TextBlockPosition {
        let offset = self
            .boundaries
            .partition_point(|&b| b <= byte)
            .saturating_sub(1);
        TextBlockPosition {
            block: self.id,
            offset,
            affinity: if offset == 0 {
                Affinity::Downstream
            } else {
                Affinity::Upstream
            },
        }
    }
}

/// Convert a native UTF-16 index to the preceding UTF-8 character boundary.
pub(super) fn byte_for_utf16(text: &str, index: usize) -> usize {
    let mut units = 0;
    for (byte, ch) in text.char_indices() {
        units += ch.len_utf16();
        if units > index {
            return byte;
        }
    }
    text.len()
}

#[cfg(test)]
mod tests {
    #[test]
    fn wiki_uses_registered_color_and_preserves_parent_emphasis() {
        let doc = stratalith_example_markdown::dialect()
            .parse("*[[Guide]]*")
            .unwrap();

        let rows = super::BlockText::rows(&doc);

        let style = rows[0].styles[0].1;
        assert_eq!(
            style.color,
            Some(gpui::rgba(stratalith_view::THEME.link_color).into())
        );
        assert_eq!(style.font_style, Some(gpui::FontStyle::Italic));
    }

    #[test]
    fn utf16_offsets_inside_a_surrogate_pair_resolve_to_its_start() {
        let text = "あ😀b";

        let offsets = (0..=4)
            .map(|i| super::byte_for_utf16(text, i))
            .collect::<Vec<_>>();

        assert_eq!(offsets, [0, 3, 3, 7, 8]);
    }

    #[test]
    fn an_image_description_occupies_one_engine_offset() {
        let doc =
            stratalith_markdown::parse("😀![**猫**です](https://example.org/cat.png)末").unwrap();
        let row = super::BlockText::new(&doc, doc.blocks()[0]).unwrap();

        let after_image = row.position("😀猫です".len());

        assert_eq!(after_image.offset, 2);
        assert_eq!(&row.text[row.boundaries[after_image.offset]..], "末");
    }
}
