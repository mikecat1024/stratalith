use crate::field::word;
use crate::reader::{self, encoded};
use crate::{HeadingLevel, ListKind, NodeKind};
use vstd::prelude::*;

verus! {
pub open spec fn optional(s: Option<String>) -> Option<Seq<char>> {
    match s { Some(text) => Some(text@), None => None }
}

pub open spec fn level(h: HeadingLevel) -> u8 {
    match h {
        HeadingLevel::H1 => 0,
        HeadingLevel::H2 => 1,
        HeadingLevel::H3 => 2,
        HeadingLevel::H4 => 3,
        HeadingLevel::H5 => 4,
        HeadingLevel::H6 => 5,
    }
}

pub open spec fn flag(tight: bool) -> u8 {
    if tight { 1 } else { 0 }
}

pub open spec fn bytes(k: NodeKind) -> Seq<u8> {
    match k {
        NodeKind::Paragraph(_) => seq![0u8],
        NodeKind::BlockQuote(_) => seq![1u8],
        NodeKind::List(list) => match list.kind {
            ListKind::Bullet => seq![2u8] + seq![flag(list.tight)],
            ListKind::Ordered { start } => seq![3u8] + word(start) + seq![flag(list.tight)],
        },
        NodeKind::ListItem(_) => seq![4u8],
        NodeKind::ThematicBreak(_) => seq![5u8],
        NodeKind::BlockHtml(html) => seq![6u8] + encoded(Some(html.0@)),
        NodeKind::Heading(heading) => seq![7u8] + seq![level(heading.level)],
        NodeKind::CodeBlock(block) => seq![8u8] + encoded(optional(block.language)) + encoded(Some(block.code@)),
        NodeKind::Text(text) => seq![9u8] + encoded(Some(text.0@)),
        NodeKind::Code(code) => seq![10u8] + encoded(Some(code.0@)),
        NodeKind::SoftBreak(_) => seq![11u8],
        NodeKind::HardBreak(_) => seq![12u8],
        NodeKind::InlineHtml(html) => seq![13u8] + encoded(Some(html.0@)),
        NodeKind::Strong(_) => seq![14u8],
        NodeKind::Emphasis(_) => seq![15u8],
        NodeKind::Link(link) => seq![16u8] + encoded(Some(link.url@)) + encoded(optional(link.title)),
        NodeKind::Image(image) => seq![17u8] + encoded(Some(image.url@)) + encoded(optional(image.title)),
    }
}

pub open spec fn fits(k: NodeKind) -> bool {
    match k {
        NodeKind::BlockHtml(html) => reader::fits(Some(html.0@)),
        NodeKind::CodeBlock(block) => reader::fits(optional(block.language)) && reader::fits(Some(block.code@)),
        NodeKind::Text(text) => reader::fits(Some(text.0@)),
        NodeKind::Code(code) => reader::fits(Some(code.0@)),
        NodeKind::InlineHtml(html) => reader::fits(Some(html.0@)),
        NodeKind::Link(link) => reader::fits(Some(link.url@)) && reader::fits(optional(link.title)),
        NodeKind::Image(image) => reader::fits(Some(image.url@)) && reader::fits(optional(image.title)),
        _ => true,
    }
}
}
