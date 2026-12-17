use super::Theme;

/// Decorations are additive so that a link inside emphasis keeps its italics.
#[derive(Clone, Copy, Default)]
pub struct InlineStyle {
    pub bold: bool,
    pub italic: bool,
    pub underline: Option<f32>,
    pub color: Option<u32>,
    pub background: Option<u32>,
}

#[derive(Clone, Copy)]
pub struct Typography {
    pub size: f32,
    pub line_height: f32,
}

#[derive(Clone, Copy)]
pub struct Stroke {
    pub width: f32,
    pub color: u32,
}

#[derive(Clone, Copy, Default)]
pub struct Padding {
    pub top: f32,
    pub end: f32,
    pub bottom: f32,
    pub start: f32,
}

impl Padding {
    fn symmetric(vertical: f32, horizontal: f32) -> Self {
        Self {
            top: vertical,
            bottom: vertical,
            start: horizontal,
            end: horizontal,
        }
    }
}

/// An absent type scale inherits the enclosing block's text metrics.
#[derive(Clone, Copy, Default)]
pub struct BlockStyle {
    pub text: InlineStyle,
    pub typography: Option<Typography>,
    pub monospace: bool,
    pub centered: bool,
    pub padding: Padding,
    pub radius: f32,
    pub leading_rule: Option<Stroke>,
    pub border: Option<Stroke>,
}

pub struct PageLayout {
    pub width: f32,
    pub gutter: f32,
    pub min_padding: f32,
    pub max_padding: f32,
    pub viewport_fraction: f32,
}

pub struct ListStyle {
    pub indent: f32,
    pub marker_gap: f32,
    /// The final marker repeats at deeper nesting levels.
    pub bullets: [char; 3],
    pub tight_gap: f32,
}

pub struct Palette {
    pub foreground: u32,
    pub background: u32,
}

/// Resolved presentation rules for document elements. Renderers choose the
/// matching element and translate these values to their layout primitives.
pub struct Styles {
    pub page: PageLayout,
    pub light: Palette,
    pub dark: Palette,
    pub selection: u32,
    pub placeholder: u32,
    pub body: Typography,
    pub gap: f32,
    pub headings: [BlockStyle; 6],
    pub quote: BlockStyle,
    pub rule: Stroke,
    pub code: BlockStyle,
    pub list: ListStyle,
    pub strong: InlineStyle,
    pub emphasis: InlineStyle,
    pub link: InlineStyle,
    pub inline_code: InlineStyle,
}

impl Theme {
    /// Resolve relative sizes once, before measuring text or generating CSS.
    ///
    /// ```
    /// use stratalith_view::{PLAIN, Theme};
    /// let theme = Theme { line_height: 1.5, ..PLAIN };
    ///
    /// let styles = theme.styles();
    ///
    /// assert_eq!(styles.body.line_height, 24.);
    /// assert_eq!(styles.headings[0].typography.unwrap().line_height, 48.);
    /// ```
    pub fn styles(&self) -> Styles {
        let typography = |size| Typography {
            size,
            line_height: size * self.line_height,
        };
        let strong = InlineStyle {
            bold: true,
            ..InlineStyle::default()
        };
        let background = |color| InlineStyle {
            background: Some(color),
            ..InlineStyle::default()
        };
        let mut headings = self.heading_sizes.map(|size| BlockStyle {
            text: strong,
            typography: Some(typography(size)),
            ..BlockStyle::default()
        });
        headings[0].padding.bottom = self.title_extra_gap;
        Styles {
            page: PageLayout {
                width: 672.,
                gutter: 48.,
                min_padding: 24.,
                max_padding: 64.,
                viewport_fraction: 0.06,
            },
            light: Palette {
                foreground: 0x18181bff,
                background: 0xffffffff,
            },
            dark: Palette {
                foreground: 0xf4f4f5ff,
                background: 0x18181bff,
            },
            selection: 0x4285f477,
            placeholder: 0x808080ff,
            body: typography(self.body_size),
            gap: self.block_gap,
            headings,
            quote: BlockStyle {
                leading_rule: Some(Stroke {
                    width: self.quote_border,
                    color: self.rule_color,
                }),
                padding: Padding {
                    start: self.quote_indent,
                    ..Padding::default()
                },
                ..BlockStyle::default()
            },
            rule: Stroke {
                width: 1.,
                color: self.rule_color,
            },
            code: BlockStyle {
                text: background(self.code_background),
                monospace: true,
                padding: Padding::symmetric(self.code_padding, self.code_padding),
                radius: 4.,
                ..BlockStyle::default()
            },
            list: ListStyle {
                indent: 40.,
                marker_gap: 8.,
                bullets: ['•', '◦', '▪'],
                tight_gap: 0.,
            },
            strong,
            emphasis: InlineStyle {
                italic: true,
                ..InlineStyle::default()
            },
            link: InlineStyle {
                color: Some(self.link_color),
                underline: Some(1.),
                ..InlineStyle::default()
            },
            inline_code: background(self.inline_code_background),
        }
    }
}
