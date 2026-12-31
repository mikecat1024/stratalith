use stratalith_core::{
    Affinity, BlockSpan, Document, EditorEngine, NodeId, Selection, TextBlockPosition,
};

pub(super) fn blocks(document: &Document) -> impl Iterator<Item = NodeId> + '_ {
    document
        .walk()
        .filter(|node| node.kind().is_block())
        .map(|node| node.id())
}

pub(super) fn tracked(editor: &EditorEngine, coordinates: [usize; 5]) -> Result<Selection, String> {
    let [a, start, b, end, tag] = coordinates;
    let view = editor.view();
    if tag == 4 && start == 0 && end == 0 {
        let id = |index| {
            blocks(editor.document())
                .nth(index)
                .ok_or("Invalid selection block")
        };
        return view.track_blocks(id(a)?, id(b)?).map_err(|e| e.to_string());
    }
    if tag > 3 {
        return Err("Invalid selection tag".into());
    }
    view.track_selection(selection(editor.document(), coordinates)?)
        .map_err(|e| e.to_string())
}

pub(super) fn selection(document: &Document, coordinates: [usize; 5]) -> Result<BlockSpan, String> {
    let endpoint = |index, offset, upstream| {
        Ok::<_, String>(TextBlockPosition {
            block: blocks(document)
                .nth(index)
                .ok_or("Invalid selection block")?,
            offset,
            affinity: if upstream {
                Affinity::Upstream
            } else {
                Affinity::Downstream
            },
        })
    };
    let [anchor, start, focus, end, affinity] = coordinates;
    Ok(BlockSpan::new(
        endpoint(anchor, start, affinity & 1 != 0)?,
        endpoint(focus, end, affinity & 2 != 0)?,
    ))
}
