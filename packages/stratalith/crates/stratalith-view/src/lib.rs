//! Presentation of the document tree, independent of editing and serialization.
//! Sizes are logical pixels. Colors use 0xRRGGBBAA.
//!
//! ```
//! use stratalith_view::{Theme, PLAIN};
//!
//! let custom = Theme { body_size: 18., ..PLAIN };
//!
//! assert_eq!(custom.body_size, 18.);
//! assert_eq!(custom.heading_sizes, PLAIN.heading_sizes);
//! ```

pub struct Theme {
    pub body_size: f32,
    /// Indexed by HeadingLevel, from H1 to H6.
    pub heading_sizes: [f32; 6],
    /// Multiplier of the current font size.
    pub line_height: f32,
    pub block_gap: f32,
    pub title_extra_gap: f32,
    pub quote_indent: f32,
    pub quote_border: f32,
    pub rule_color: u32,
    pub code_padding: f32,
    pub code_background: u32,
    pub inline_code_background: u32,
    pub link_color: u32,
}

/// Native equivalents of the browser's unthemed document styles.
/// Browser hosts can leave the user agent's own stylesheet in place.
pub const PLAIN: Theme = Theme {
    body_size: 16.,
    heading_sizes: [32., 24., 18.72, 16., 13.28, 10.72],
    line_height: 1.65,
    block_gap: 16.,
    title_extra_gap: 32. * 0.67 - 16.,
    quote_indent: 16.,
    quote_border: 3.,
    rule_color: 0x808080ff,
    code_padding: 12.,
    code_background: 0x88888822,
    inline_code_background: 0x88888828,
    link_color: 0x4989dfff,
};

/// Opt-in shared styling with light and dark palettes.
#[cfg(feature = "theme")]
pub const THEME: Theme = Theme {
    body_size: 17.,
    heading_sizes: [34., 28., 23., 20., 18., 17.],
    line_height: 1.6,
    block_gap: 14.,
    title_extra_gap: 6.,
    quote_indent: 14.,
    quote_border: 4.,
    rule_color: 0x758baaff,
    code_padding: 14.,
    code_background: 0x7891b524,
    inline_code_background: 0x7891b52e,
    link_color: 0x387acaff,
};

mod styles;
pub use styles::*;

mod extensions;
pub use extensions::{BlockPresentation, ExtensionStyles, InlinePresentation, Rule};
