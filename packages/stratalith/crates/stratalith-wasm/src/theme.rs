//! Translate resolved document styles into nested rules scoped by the host.
use std::cell::OnceCell;
use std::fmt::Write;
use stratalith_view::{BlockStyle, ExtensionStyles, InlineStyle, Rule, THEME, Theme, Typography};

thread_local! {
    static EXTENSIONS: OnceCell<ExtensionStyles> = const { OnceCell::new() };
}

/// Install application styles once, before the host requests the stylesheet.
///
/// ```
/// use stratalith_view::ExtensionStyles;
/// let empty: fn(&stratalith_view::Theme) -> _ = |_| ExtensionStyles::default();
///
/// let result = stratalith_wasm::configure_styles(empty);
///
/// assert!(result.is_ok());
/// ```
pub fn configure_styles(build: fn(&Theme) -> ExtensionStyles) -> Result<(), &'static str> {
    EXTENSIONS.with(|cell| {
        cell.set(build(&THEME))
            .map_err(|_| "Styles already initialized")
    })
}

// Only registered metadata enters CSS. Document values stay in DOM attributes.
fn quoted(value: &str) -> String {
    let mut result = String::from("\"");
    for ch in value.chars() {
        if ch.is_ascii_alphanumeric() || matches!(ch, '.' | '-' | '_') {
            result.push(ch);
        } else {
            write!(result, "\\{:x} ", ch as u32).unwrap();
        }
    }
    result.push('"');
    result
}

// Exclude later matches so a more specific style replaces an earlier style
// completely, including properties that the replacement leaves unset.
fn selector<S>(kind: &str, rule: &Rule<S>, later: &[Rule<S>]) -> Option<String> {
    let mut selector = format!("[data-extension-{kind}={}]", quoted(rule.id));
    if let Some(data) = rule.data {
        write!(selector, "[data-extension-data={}]", quoted(data)).unwrap();
    }
    for next in later
        .iter()
        .filter(|next| next.id == rule.id && next.part == rule.part)
    {
        match next.data {
            None => return None,
            Some(value) if Some(value) == rule.data => return None,
            Some(value) if rule.data.is_none() => {
                write!(selector, ":not([data-extension-data={}])", quoted(value)).unwrap();
            }
            _ => {}
        }
    }
    if let Some(part) = rule.part {
        write!(selector, "[data-extension-part={}]", quoted(part)).unwrap();
    } else {
        selector.push_str(":not([data-extension-part])");
    }
    Some(selector)
}

fn extensions(css: &mut String, rules: &ExtensionStyles) {
    for (i, rule) in rules.blocks.iter().enumerate() {
        if let Some(target) = selector("block", rule, &rules.blocks[i + 1..]) {
            block(css, &target, rule.style);
        }
    }
    for (i, rule) in rules.inlines.iter().enumerate() {
        if let Some(target) = selector("inline", rule, &rules.inlines[i + 1..]) {
            write!(css, "& {target} {{").unwrap();
            inline(css, rule.style);
            css.push('}');
        }
    }
}

fn typography(css: &mut String, text: Typography) {
    write!(
        css,
        "font-size:{}px;line-height:{}px;",
        text.size, text.line_height
    )
    .unwrap();
}

fn inline(css: &mut String, style: InlineStyle) {
    if style.bold {
        css.push_str("font-weight:700;");
    }
    if style.italic {
        css.push_str("font-style:italic;");
    }
    if let Some(width) = style.underline {
        write!(
            css,
            "text-decoration:underline;text-decoration-thickness:{width}px;"
        )
        .unwrap();
    }
    if let Some(color) = style.color {
        write!(css, "color:#{color:08x};").unwrap();
    }
    if let Some(color) = style.background {
        write!(css, "background:#{color:08x};").unwrap();
    }
}

fn block(css: &mut String, selector: &str, style: BlockStyle) {
    write!(css, "& {selector} {{").unwrap();
    inline(css, style.text);
    if let Some(text) = style.typography {
        typography(css, text);
    }
    if style.monospace {
        css.push_str("font-family:monospace;font-size:inherit;white-space:pre-wrap;");
    }
    if style.centered {
        css.push_str("text-align:center;");
    }
    write!(
        css,
        "padding-block:{}px {}px;padding-inline:{}px {}px;border-radius:{}px;",
        style.padding.top,
        style.padding.bottom,
        style.padding.start,
        style.padding.end,
        style.radius
    )
    .unwrap();
    if let Some(rule) = style.leading_rule {
        write!(
            css,
            "border-inline-start:{}px solid #{:08x};",
            rule.width, rule.color
        )
        .unwrap();
    }
    if let Some(border) = style.border {
        write!(
            css,
            "border:{}px solid #{:08x};",
            border.width, border.color
        )
        .unwrap();
    }
    css.push('}');
}

#[unsafe(no_mangle)]
extern "C" fn theme_css() -> bool {
    crate::markdown::convert(|_| {
        let styles = THEME.styles();
        let page = styles.page;
        let list = styles.list;
        let mut css = format!(
            "color-scheme:light dark;font-family:system-ui,sans-serif;
             color:light-dark(#{:08x},#{:08x});background:light-dark(#{:08x},#{:08x});
             --stratalith-width:{}px;--stratalith-gutter:{}px;
             --stratalith-padding:clamp({}px,{}vh,{}px);
             --stratalith-placeholder:#{:08x};",
            styles.light.foreground,
            styles.dark.foreground,
            styles.light.background,
            styles.dark.background,
            page.width,
            page.gutter,
            page.min_padding,
            page.viewport_fraction * 100.,
            page.max_padding,
            styles.placeholder,
        );
        typography(&mut css, styles.body);
        write!(
            css,
            "&::selection, & *::selection {{ background:#{:08x}; }}
             & :where(p,h1,h2,h3,h4,h5,h6,pre,blockquote,ul,ol,hr,[data-extension-block]) {{ margin:0; }}
             & > * + *, & :is(blockquote,li,ul,ol,[data-extension-block]) > * + * {{ margin-top:{}px; }}
             & [data-tight=true] > li, & [data-tight=true] > li > * {{ margin-top:{}px; }}
             & hr {{ border:0;height:{}px;background:#{:08x}; }}
             & img {{ max-width:100%; }}
             & :is(ul,ol) {{ padding-inline-start:{}px; }}
             & ul {{ list-style-type:'{}'; }}
             & :is(ul,ol) ul {{ list-style-type:'{}'; }}
             & :is(ul,ol) :is(ul,ol) ul {{ list-style-type:'{}'; }}
             & li {{ padding-inline-start:{}px; }}
             & code {{ font:inherit; }}",
            styles.selection,
            styles.gap,
            list.tight_gap,
            styles.rule.width,
            styles.rule.color,
            list.indent - list.marker_gap,
            list.bullets[0],
            list.bullets[1],
            list.bullets[2],
            list.marker_gap,
        )
        .unwrap();
        for (index, heading) in styles.headings.into_iter().enumerate() {
            block(&mut css, &format!("h{}", index + 1), heading);
        }
        for (selector, style) in [("blockquote", styles.quote), ("pre", styles.code)] {
            block(&mut css, selector, style);
        }
        for (selector, style) in [
            ("strong", styles.strong),
            ("em", styles.emphasis),
            ("code", styles.inline_code),
            ("a", styles.link),
        ] {
            write!(css, "& {selector} {{").unwrap();
            inline(&mut css, style);
            css.push('}');
        }
        EXTENSIONS.with(|cell| extensions(&mut css, cell.get_or_init(ExtensionStyles::default)));
        Ok(css.into_bytes())
    })
}
