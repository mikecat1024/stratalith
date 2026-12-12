use super::Writer;
use crate::{HeadingLevel, ListKind, NodeKind, kind};
#[cfg(verus_keep_ghost)]
use super::layout;
#[cfg(verus_keep_ghost)]
use crate::field::capacity_error;
#[cfg(verus_keep_ghost)]
use crate::reader::{self, view};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> reader::fits(view(value))
        && final(writer).bytes() == old(writer).bytes() + reader::encoded(view(value)),
        reader::fits(view(value)) && r.is_err() ==> capacity_error(r.unwrap_err()),
))]
fn string(writer: &mut Writer, value: Option<&str>) -> Result<(), &'static str> {
    writer.try_write_optional_str(value)?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(writer.bytes() =~= old(writer).bytes() + reader::encoded(view(value)));
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures view(r) == layout::optional(*value),
))]
fn optional(value: &Option<String>) -> Option<&str> {
    match value {
        Some(s) => Some(s.as_str()),
        None => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> layout::fits(*kind)
        && final(writer).bytes() == old(writer).bytes() + layout::bytes(*kind),
        layout::fits(*kind) && r.is_err() ==> capacity_error(r.unwrap_err()),
))]
pub(super) fn try_write_kind(writer: &mut Writer, kind: &NodeKind) -> Result<(), &'static str> {
    // The largest fixed part is an ordered list tag, start and tight flag.
    writer.try_reserve(6)?;
    match kind {
        NodeKind::Paragraph(_) => writer.write_u8(0),
        NodeKind::BlockQuote(_) => writer.write_u8(1),
        NodeKind::List(kind::List { kind, tight }) => {
            match kind {
                ListKind::Bullet => writer.write_u8(2),
                ListKind::Ordered { start } => {
                    writer.write_u8(3);
                    writer.write_u32_le(*start);
                }
            }
            writer.write_u8(if *tight { 1 } else { 0 });
        }
        NodeKind::ListItem(_) => writer.write_u8(4),
        NodeKind::ThematicBreak(_) => writer.write_u8(5),
        NodeKind::BlockHtml(html) => {
            writer.write_u8(6);
            string(writer, Some(html.0.as_str()))?;
        }
        NodeKind::Heading(heading) => {
            writer.write_u8(7);
            let level = match heading.level {
                HeadingLevel::H1 => 0,
                HeadingLevel::H2 => 1,
                HeadingLevel::H3 => 2,
                HeadingLevel::H4 => 3,
                HeadingLevel::H5 => 4,
                HeadingLevel::H6 => 5,
            };
            writer.write_u8(level);
        }
        NodeKind::CodeBlock(block) => {
            writer.write_u8(8);
            string(writer, optional(&block.language))?;
            string(writer, Some(block.code.as_str()))?;
        }
        NodeKind::Text(text) => {
            writer.write_u8(9);
            string(writer, Some(text.0.as_str()))?;
        }
        NodeKind::Code(code) => {
            writer.write_u8(10);
            string(writer, Some(code.0.as_str()))?;
        }
        NodeKind::SoftBreak(_) => writer.write_u8(11),
        NodeKind::HardBreak(_) => writer.write_u8(12),
        NodeKind::InlineHtml(html) => {
            writer.write_u8(13);
            string(writer, Some(html.0.as_str()))?;
        }
        NodeKind::Strong(_) => writer.write_u8(14),
        NodeKind::Emphasis(_) => writer.write_u8(15),
        NodeKind::Link(link) => {
            writer.write_u8(16);
            string(writer, Some(link.url.as_str()))?;
            string(writer, optional(&link.title))?;
        }
        NodeKind::Image(image) => {
            writer.write_u8(17);
            string(writer, Some(image.url.as_str()))?;
            string(writer, optional(&image.title))?;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(writer.bytes() =~= old(writer).bytes() + layout::bytes(*kind)); }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        count > u32::MAX ==> r == Err("Too many document children"),
        count <= u32::MAX && r.is_err() ==> capacity_error(r.unwrap_err()),
        r.is_err() ==> final(writer).bytes() == old(writer).bytes(),
        r.is_ok() ==> count <= u32::MAX
            && final(writer).bytes() == old(writer).bytes() + crate::field::word(count as u32),
))]
pub(crate) fn write_count(writer: &mut Writer, count: usize) -> Result<(), &'static str> {
    if count > u32::MAX as usize {
        return Err("Too many document children");
    }
    writer.try_reserve(4)?;
    writer.write_u32_le(count as u32);
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() ==> layout::fits(*kind) && count <= u32::MAX
        && final(writer).bytes() == old(writer).bytes() + layout::bytes(*kind)
            + crate::field::word(count as u32),
        layout::fits(*kind) && count <= u32::MAX && r.is_err() ==> capacity_error(r.unwrap_err()),
))]
pub(crate) fn write_node(
    writer: &mut Writer,
    kind: &NodeKind,
    count: usize,
) -> Result<(), &'static str> {
    try_write_kind(writer, kind)?;
    write_count(writer, count)
}
