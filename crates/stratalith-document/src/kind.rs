#[path = "kind/macros.rs"]
#[macro_use]
mod macros;

#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::cmp::PartialEqSpec};

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HeadingLevel {
    H1,
    H2,
    H3,
    H4,
    H5,
    H6,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ListKind {
    Bullet,
    Ordered { start: u32 },
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Paragraph;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlockQuote;

/// Contains only list items. `tight` controls paragraph rendering within items.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct List {
    pub kind: ListKind,
    pub tight: bool,
}

/// Contains blocks and can only be inserted into a list.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ListItem;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ThematicBreak;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlockHtml(pub String);

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Heading {
    pub level: HeadingLevel,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CodeBlock {
    pub language: Option<String>,
    pub code: String,
}

/// Choose the style for a formatting command on selected text, such as
/// [`Strong`](Self::Strong) for a toolbar's bold button.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub enum InlineFormat {
    Emphasis,
    Strong,
    Code,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Text(pub String);

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Code(pub String);

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SoftBreak;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HardBreak;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InlineHtml(pub String);

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Strong;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Emphasis;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Link {
    pub url: String,
    pub title: Option<String>,
}

/// Inline children describe the image and supply its alternative text.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Image {
    pub url: String,
    pub title: Option<String>,
}

node_kinds! {
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
    /// The kind and attributes of a node in the document tree.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub enum NodeKind {
        Paragraph, BlockQuote, List, ListItem, ThematicBreak, BlockHtml, Heading, CodeBlock,
        Text, Code, SoftBreak, HardBreak, InlineHtml, Strong, Emphasis, Link, Image,
    }
}

node_kinds! {
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub enum BlockKind of NodeKind as belongs_to_blocks {
        Paragraph, BlockQuote, List, ListItem, ThematicBreak, BlockHtml, Heading, CodeBlock,
    }
}

node_kinds! {
    pub(crate) enum TopLevelBlockKind of BlockKind as belongs_to_top_level {
        Paragraph, BlockQuote, List, ThematicBreak, BlockHtml, Heading, CodeBlock,
    }
}

node_kinds! {
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub enum InlineKind of NodeKind as belongs_to_inlines {
        Text, Code, SoftBreak, HardBreak, InlineHtml, Strong, Emphasis, Link, Image,
    }
}

node_kinds! {
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
    /// A borrowed node kind that occupies cursor units within a text block.
    pub enum CursorKind<'doc> of NodeKind {
        Text, Code, CodeBlock, SoftBreak, HardBreak, InlineHtml, Image,
    }
}

impl CursorKind<'_> {
    /// Text counts Unicode scalar values. Breaks, images and inline HTML occupy one unit.
    ///
    /// ```
    /// use stratalith_document::{CursorKind, NodeKind, kind};
    /// for (kind, expected) in [
    ///     (NodeKind::from(kind::CodeBlock { language: None, code: "猫😀".into() }), Some(2)),
    ///     (kind::Text(String::new()).into(), Some(0)),
    ///     (kind::Image { url: "cat.png".into(), title: None }.into(), Some(1)),
    ///     (kind::Paragraph.into(), None),
    ///     (kind::ThematicBreak.into(), None),
    /// ] {
    ///
    ///     let length = CursorKind::try_from(&kind).ok().map(|node| usize::from(node.cursor_len()));
    ///
    ///     assert_eq!(length, expected);
    /// }
    /// ```
    pub fn cursor_len(&self) -> CursorLen {
        CursorLen(measure(self))
    }
}

// Duplicate detection compares every field of a patch, including attributes
// on the node kind. The derived PartialEq must satisfy this specification.
#[cfg(verus_keep_ghost)]
macro_rules! node_equality {
    ($($name:ident($($field:tt),*)),+ $(,)?) => {
        verus! {
            $(impl vstd::std_specs::cmp::PartialEqSpecImpl for $name {
                open spec fn obeys_eq_spec() -> bool { true }
                open spec fn eq_spec(&self, other: &Self) -> bool {
                    true $(&& PartialEqSpec::eq_spec(&self.$field, &other.$field))*
                }
            })+
            impl vstd::std_specs::cmp::PartialEqSpecImpl for NodeKind {
                open spec fn obeys_eq_spec() -> bool { true }
                open spec fn eq_spec(&self, other: &Self) -> bool {
                    match (self, other) {
                        $((Self::$name(x), Self::$name(y)) => PartialEqSpec::eq_spec(x, y),)+
                        _ => false,
                    }
                }
            }
        }
    };
}

#[cfg(verus_keep_ghost)]
node_equality! {
    Paragraph(), BlockQuote(), List(kind, tight), ListItem(), ThematicBreak(),
    BlockHtml(0), Heading(level), CodeBlock(language, code), Text(0), Code(0),
    SoftBreak(), HardBreak(), InlineHtml(0), Strong(), Emphasis(),
    Link(url, title), Image(url, title),
}

#[cfg(verus_keep_ghost)]
verus! {
impl vstd::std_specs::cmp::PartialEqSpecImpl for ListKind {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool { *self == *other }
}

impl vstd::std_specs::cmp::PartialEqSpecImpl for HeadingLevel {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool { *self == *other }
}
}

#[cfg(verus_keep_ghost)]
verus! {
pub open spec fn block_kind(kind: NodeKind) -> bool {
    matches!(kind, NodeKind::Paragraph(_) | NodeKind::BlockQuote(_) | NodeKind::List(_)
            | NodeKind::ListItem(_) | NodeKind::ThematicBreak(_) | NodeKind::BlockHtml(_)
            | NodeKind::Heading(_) | NodeKind::CodeBlock(_))
}

pub(crate) open spec fn children_of(k: NodeKind) -> Option<Children> {
    match k {
        NodeKind::Paragraph(_) | NodeKind::Heading(_) | NodeKind::Strong(_)
        | NodeKind::Emphasis(_) | NodeKind::Link(_) | NodeKind::Image(_) => Some(Children::Inlines),
        NodeKind::BlockQuote(_) | NodeKind::ListItem(_) => Some(Children::Blocks),
        NodeKind::List(_) => Some(Children::ListItems),
        _ => None,
    }
}

pub(crate) open spec fn accepts_child(parent: NodeKind, child: NodeKind) -> bool {
    match children_of(parent) {
        Some(Children::Blocks) => block_kind(child) && !(child is ListItem),
        Some(Children::ListItems) => child is ListItem,
        Some(Children::Inlines) => !block_kind(child),
        None => false,
    }
}

pub open(crate) spec fn ancestor_decision(
    child: NodeKind, ancestor: Option<&NodeKind>, immediate: bool,
) -> Option<bool> {
    match ancestor {
        None => Some(!immediate || (block_kind(child) && !(child is ListItem))),
        Some(a) => {
            if immediate && !accepts_child(*a, child) { Some(false) }
            else if !(child is Link) { Some(true) }
            else if *a is Link { Some(false) }
            else if block_kind(*a) || *a is Image { Some(true) }
            else { None }
        },
    }
}

pub(crate) open spec fn units(kind: CursorKind) -> nat {
    match kind {
        CursorKind::Text(t) => t.0@.len(),
        CursorKind::Code(c) => c.0@.len(),
        CursorKind::CodeBlock(b) => b.code@.len(),
        _ => 1,
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == units(*kind)))]
pub(crate) fn measure(kind: &CursorKind<'_>) -> usize {
    match kind {
        CursorKind::Text(Text(text))
        | CursorKind::Code(Code(text))
        | CursorKind::CodeBlock(CodeBlock { code: text, .. }) => text.chars().count(),
        CursorKind::SoftBreak(_)
        | CursorKind::HardBreak(_)
        | CursorKind::Image(_)
        | CursorKind::InlineHtml(_) => 1,
    }
}

/// A length in the cursor units used by [`crate::TextBlockPosition`].
pub struct CursorLen(usize);

impl From<CursorLen> for usize {
    fn from(len: CursorLen) -> Self {
        len.0
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) enum Children {
    Blocks,
    ListItems,
    Inlines,
}

impl NodeKind {
    /// ```
    /// use stratalith_document::{NodeKind, kind};
    /// for (kind, expected) in [(NodeKind::from(kind::ListItem), true), (kind::Text("a".into()).into(), false)] {
    ///
    ///     let is_block = kind.is_block();
    ///
    ///     assert_eq!(is_block, expected);
    /// }
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == block_kind(*self),
    ))]
    pub fn is_block(&self) -> bool {
        self.belongs_to_blocks()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (block_kind(*self) && !matches!(self, Self::ListItem(_)))))]
    pub(crate) fn is_top_level(&self) -> bool {
        self.belongs_to_top_level()
    }

    /// Check a placement from its immediate parent back towards the root.
    /// An empty ancestry checks a top-level placement.
    ///
    /// ```
    /// use stratalith_document::{kind, NodeKind};
    /// let paragraph = NodeKind::from(kind::Paragraph);
    /// let text = NodeKind::from(kind::Text("abc".into()));
    ///
    /// let allowed = text.can_be_placed_under([&paragraph]);
    ///
    /// assert!(allowed);
    /// ```
    pub fn can_be_placed_under<'a>(
        &self,
        ancestors: impl IntoIterator<Item = &'a NodeKind>,
    ) -> bool {
        let mut ancestors = ancestors.into_iter();
        let mut immediate = true;
        loop {
            if let Some(allowed) = self.check_ancestor(ancestors.next(), immediate) {
                return allowed;
            }
            immediate = false;
        }
    }

    /// Checks one ancestor while walking from the parent towards the root.
    ///
    /// Set `immediate` on the first call only. Pass `None` at the end of the
    /// chain. A result of `None` requests the next ancestor for a link check.
    /// For an iterator of ancestors, use [`Self::can_be_placed_under`].
    ///
    /// ```
    /// use stratalith_document::{kind, NodeKind};
    /// let link = NodeKind::from(kind::Link { url: "/".into(), title: None });
    /// let strong = NodeKind::from(kind::Strong);
    ///
    /// let parent = link.check_ancestor(Some(&strong), true);
    /// let outer = link.check_ancestor(Some(&link), false);
    ///
    /// assert_eq!(parent, None);
    /// assert_eq!(outer, Some(false));
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == ancestor_decision(*self, ancestor, immediate),
    ))]
    pub fn check_ancestor(&self, ancestor: Option<&Self>, immediate: bool) -> Option<bool> {
        let Some(kind) = ancestor else {
            return Some(!immediate || self.is_top_level());
        };
        if immediate && !kind.accepts(self) {
            return Some(false);
        }
        if !matches!(self, Self::Link(_)) {
            return Some(true);
        }
        // Image descriptions start a new context for links.
        if matches!(kind, Self::Link(_)) {
            return Some(false);
        }
        if kind.is_block() || matches!(kind, Self::Image(_)) {
            return Some(true);
        }
        None
    }

    /// A caret can be positioned within a paragraph, heading, or code block.
    ///
    /// ```
    /// use stratalith_document::{NodeKind, kind};
    /// for (kind, expected) in [
    ///     (NodeKind::from(kind::Paragraph), true),
    ///     (kind::Heading { level: kind::HeadingLevel::H1 }.into(), true),
    ///     (kind::CodeBlock { language: None, code: String::new() }.into(), true),
    ///     (kind::BlockQuote.into(), false),
    ///     (kind::Text("word".into()).into(), false),
    /// ] {
    ///
    ///     let is_text_block = kind.is_text_block();
    ///
    ///     assert_eq!(is_text_block, expected);
    /// }
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == matches!(self, Self::Paragraph(_) | Self::Heading(_) | Self::CodeBlock(_)),
    ))]
    pub fn is_text_block(&self) -> bool {
        matches!(self, Self::Paragraph(_) | Self::Heading(_) | Self::CodeBlock(_))
    }

    /// Checks the immediate parent-child relationship, without ancestor constraints.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (accepts_child(*self, *child))))]
    pub(super) fn accepts(&self, child: &Self) -> bool {
        match self.allowed_children() {
            Some(Children::Blocks) => child.is_block() && !matches!(child, Self::ListItem(_)),
            Some(Children::ListItems) => matches!(child, Self::ListItem(_)),
            Some(Children::Inlines) => child.belongs_to_inlines(),
            None => false,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (children_of(*self).is_some())))]
    pub(super) fn can_have_children(&self) -> bool {
        self.allowed_children().is_some()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (children_of(*self))))]
    fn allowed_children(&self) -> Option<Children> {
        match self {
            Self::Paragraph(_)
            | Self::Heading(_)
            | Self::Strong(_)
            | Self::Emphasis(_)
            | Self::Link(_)
            | Self::Image(_) => Some(Children::Inlines),
            Self::BlockQuote(_) | Self::ListItem(_) => Some(Children::Blocks),
            Self::List(_) => Some(Children::ListItems),
            Self::CodeBlock(_)
            | Self::ThematicBreak(_)
            | Self::BlockHtml(_)
            | Self::Text(_)
            | Self::Code(_)
            | Self::SoftBreak(_)
            | Self::HardBreak(_)
            | Self::InlineHtml(_) => None,
        }
    }
}
