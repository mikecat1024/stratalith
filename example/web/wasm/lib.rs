//! Plug-ins selected by the example application.

#[cfg(any(test, target_arch = "wasm32"))]
mod callouts;
#[cfg(any(test, target_arch = "wasm32"))]
mod objects;

#[cfg(any(test, target_arch = "wasm32"))]
fn dialect() -> stratalith_markdown::Markdown<'static> {
    use stratalith_markdown::{
        BlockRule, COMMONMARK_BLOCKS, COMMONMARK_INLINES, InlineRule, Markdown,
    };
    let mut blocks = vec![
        BlockRule::Extension(&objects::MERMAID),
        BlockRule::Extension(&objects::DISPLAY),
        BlockRule::Extension(&objects::PageBreak),
        BlockRule::Extension(&callouts::Callouts),
    ];
    blocks.extend_from_slice(COMMONMARK_BLOCKS);
    blocks.push(BlockRule::Extension(&tables::Tables));
    let mut inlines = vec![
        InlineRule::Extension(&objects::WIKI),
        InlineRule::Extension(&objects::MATH),
    ];
    inlines.extend_from_slice(COMMONMARK_INLINES);
    Markdown::from_rules(&blocks, &inlines).expect("valid web editor syntax")
}
#[cfg(any(test, target_arch = "wasm32"))]
mod tables;

#[cfg(any(test, target_arch = "wasm32"))]
fn exit_block(
    doc: &stratalith_document::Document,
    node: &stratalith_document::Node,
    remove: stratalith_document::NodeId,
) -> Option<stratalith_core::Command> {
    use stratalith_document::{Affinity, Edit, TextBlockPosition, Transaction, kind};
    let parent = node.parent();
    let siblings = parent
        .and_then(|id| doc.node(id))
        .map_or(doc.blocks(), |parent| parent.children());
    let index = siblings.iter().position(|id| *id == node.id())?;
    let block = doc.unissued_node_ids().next()?;
    Some(stratalith_core::Command::ApplyTransaction {
        transaction: Transaction::new([
            Edit::RemoveNode(remove),
            Edit::InsertNode {
                id: block,
                parent,
                index: index + usize::from(remove != node.id()),
                kind: kind::Paragraph.into(),
            },
        ]),
        caret: TextBlockPosition {
            block,
            offset: 0,
            affinity: Affinity::Downstream,
        },
    })
}

#[cfg(test)]
mod tests;

#[cfg(target_arch = "wasm32")]
#[unsafe(no_mangle)]
extern "C" fn initialize_markdown() {
    stratalith_wasm::configure_markdown(dialect())
        .expect("register the demo's Markdown extensions");
}
