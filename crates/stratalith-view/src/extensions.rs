use crate::{BlockStyle, InlineStyle, Theme};

/// Match one extension or a named part of its rendered output.
/// A missing data filter matches every value.
pub struct Rule<S> {
    pub id: &'static str,
    pub data: Option<&'static str>,
    pub part: Option<&'static str>,
    pub style: S,
}

/// Optional block styling, independent of parsing and editing.
pub trait BlockPresentation {
    /// Append rules in increasing priority order.
    ///
    /// ```
    /// use stratalith_view::{BlockPresentation, BlockStyle, PLAIN, Rule, Theme};
    /// struct Panel;
    /// impl BlockPresentation for Panel {
    ///     fn block_styles(&self, theme: &Theme, rules: &mut Vec<Rule<BlockStyle>>) {
    ///         rules.push(Rule {
    ///             id: "panel", data: None, part: None,
    ///             style: BlockStyle { centered: true, ..BlockStyle::default() },
    ///         });
    ///     }
    /// }
    /// let mut rules = Vec::new();
    ///
    /// Panel.block_styles(&PLAIN, &mut rules);
    ///
    /// assert!(Rule::resolve(&rules, "panel", "", None).unwrap().centered);
    /// ```
    fn block_styles(&self, theme: &Theme, rules: &mut Vec<Rule<BlockStyle>>);
}

/// Optional inline styling, independent of parsing and editing.
pub trait InlinePresentation {
    /// Append rules in increasing priority order.
    ///
    /// ```
    /// use stratalith_view::{InlinePresentation, InlineStyle, PLAIN, Rule, Theme};
    /// struct Mention;
    /// impl InlinePresentation for Mention {
    ///     fn inline_styles(&self, theme: &Theme, rules: &mut Vec<Rule<InlineStyle>>) {
    ///         rules.push(Rule {
    ///             id: "mention", data: None, part: None,
    ///             style: InlineStyle { bold: true, ..InlineStyle::default() },
    ///         });
    ///     }
    /// }
    /// let mut rules = Vec::new();
    ///
    /// Mention.inline_styles(&PLAIN, &mut rules);
    ///
    /// assert!(Rule::resolve(&rules, "mention", "", None).unwrap().bold);
    /// ```
    fn inline_styles(&self, theme: &Theme, rules: &mut Vec<Rule<InlineStyle>>);
}

/// Register rules in increasing priority order. The last matching rule wins.
/// Adapters can enumerate the same rules when compiling a stylesheet.
///
/// ```
/// use stratalith_view::{ExtensionStyles, InlineStyle, Rule};
/// let mut extensions = ExtensionStyles::default();
/// extensions.inlines.push(Rule {
///     id: "mention", data: None, part: None,
///     style: InlineStyle { bold: true, ..InlineStyle::default() },
/// });
///
/// let mention = Rule::resolve(&extensions.inlines, "mention", "Ada", None);
///
/// assert!(mention.unwrap().bold);
/// ```
#[derive(Default)]
pub struct ExtensionStyles {
    pub blocks: Vec<Rule<BlockStyle>>,
    pub inlines: Vec<Rule<InlineStyle>>,
}

impl<S: Copy> Rule<S> {
    /// A missing match leaves the host's ordinary rendering intact.
    ///
    /// ```
    /// use stratalith_view::{BlockStyle, Rule};
    /// let rules = [Rule { id: "panel", data: Some("info"), part: None, style: BlockStyle::default() }];
    ///
    /// let missing = Rule::resolve(&rules, "panel", "other", None);
    ///
    /// assert!(missing.is_none());
    /// ```
    pub fn resolve(rules: &[Self], id: &str, data: &str, part: Option<&str>) -> Option<S> {
        rules
            .iter()
            .rev()
            .find(|rule| {
                rule.id == id && rule.part == part && rule.data.is_none_or(|value| value == data)
            })
            .map(|rule| rule.style)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn specific_rules_override_only_the_matching_data_and_part() {
        let rules = [
            Rule {
                id: "panel",
                data: None,
                part: None,
                style: 1,
            },
            Rule {
                id: "panel",
                data: Some("urgent"),
                part: None,
                style: 2,
            },
            Rule {
                id: "panel",
                data: None,
                part: Some("title"),
                style: 3,
            },
        ];
        for (id, data, part, expected) in [
            ("panel", "urgent", None, Some(2)),
            ("panel", "normal", None, Some(1)),
            ("panel", "urgent", Some("title"), Some(3)),
            ("panel", "urgent", Some("other"), None),
            ("other", "urgent", None, None),
        ] {
            let style = Rule::resolve(&rules, id, data, part);

            assert_eq!(style, expected);
        }
    }
}
