//! GitHub Flavored Markdown block extensions.

use stratalith_core::Command;
use stratalith_document::{
    Affinity, BlockSpan, Document, Edit, Node, NodeId, NodeKind, TextBlockPosition, Transaction,
    kind,
};
use stratalith_markdown_core::{
    BlockAction, BlockExtension, BlockWriter, ExtensionBlock, ExtensionChild, ExtensionStart,
    MarkdownError, OpenExtension, exit_block,
};
use stratalith_view::{BlockPresentation, BlockStyle, InlineStyle, Padding, Rule, Stroke, Theme};

/// GFM table syntax and serialization.
pub(super) struct Tables;

const ID: &str = "gfm.table";
const MAX_PADDED_CELLS: usize = 0x80000;
const SPACE: [char; 4] = [' ', '\t', '\x0b', '\x0c'];

struct Table {
    alignments: String,
    rows: Vec<ExtensionChild>,
    padded_cells: usize,
}

fn cells(line: &str) -> Vec<String> {
    let line = line.trim_matches(SPACE);
    let line = line.strip_prefix('|').unwrap_or(line);
    let mut cells = Vec::new();
    let mut cell_start = 0;
    for (offset, byte) in line.bytes().enumerate() {
        if byte == b'|' && (offset == 0 || line.as_bytes()[offset - 1] != b'\\') {
            cells.push(
                line[cell_start..offset]
                    .trim_matches(SPACE)
                    .replace("\\|", "|"),
            );
            cell_start = offset + 1;
        }
    }
    if cell_start < line.len() {
        cells.push(line[cell_start..].trim_matches(SPACE).replace("\\|", "|"));
    }
    cells
}

fn alignment(marker: &str) -> Option<char> {
    let dashes = marker.strip_prefix(':').unwrap_or(marker);
    let dashes = dashes.strip_suffix(':').unwrap_or(dashes);
    if dashes.is_empty() || !dashes.bytes().all(|byte| byte == b'-') {
        return None;
    }
    Some(match (marker.starts_with(':'), marker.ends_with(':')) {
        (false, false) => '-',
        (true, false) => 'l',
        (true, true) => 'c',
        (false, true) => 'r',
    })
}

fn row(cells: Vec<String>) -> ExtensionChild {
    ExtensionChild::Block(ExtensionBlock {
        data: String::new(),
        children: cells.into_iter().map(ExtensionChild::Inlines).collect(),
    })
}

impl BlockExtension for Tables {
    fn id(&self) -> &'static str {
        ID
    }

    fn start(&self, previous: Option<&str>, line: &str) -> Option<ExtensionStart> {
        let previous = previous?;
        // The delimiter row has only ASCII dashes, colons, pipes and whitespace.
        if !line
            .bytes()
            .all(|byte| matches!(byte, b'-' | b':' | b'|' | b' ' | b'\t' | 11 | 12))
        {
            return None;
        }
        let alignments: String = cells(line)
            .iter()
            .map(|cell| alignment(cell))
            .collect::<Option<_>>()?;
        let header = cells(previous);
        if alignments.is_empty()
            || alignments.len() != header.len()
            || header.len() > u16::MAX as usize
        {
            return None;
        }
        Some(ExtensionStart::WithPreviousLine(Box::new(Table {
            alignments,
            rows: vec![row(header)],
            padded_cells: 0,
        })))
    }

    fn command(
        &self,
        doc: &Document,
        selection: BlockSpan,
        action: BlockAction,
    ) -> Option<Command> {
        let focus = selection.focus();
        if selection.anchor().block != focus.block || selection.anchor().offset != focus.offset {
            return None;
        }
        let row = doc.node(doc.node(focus.block)?.parent()?)?;
        let table = doc.node(row.parent()?)?;
        let NodeKind::ExtensionBlock(extension) = table.kind() else {
            return None;
        };
        if extension.id != ID {
            return None;
        }
        if matches!(action, BlockAction::Backspace | BlockAction::Delete)
            && table.children() == [row.id()]
            && row.children() == [focus.block]
            && doc.node(focus.block)?.children().is_empty()
        {
            return exit_block(doc, table, Some(table.id()));
        }
        let length = stratalith_document::TextBlock::new(doc, focus.block)
            .ok()?
            .cursor_len();
        if action == BlockAction::Enter
            && focus.offset == length
            && row.children().last() == Some(&focus.block)
            && table.children().last() == Some(&row.id())
        {
            return exit_block(doc, table, None);
        }
        let action = match action {
            BlockAction::Left if focus.offset == 0 => BlockAction::BackTab,
            BlockAction::Right if focus.offset != length => return None,
            other => other,
        };
        let columns = extension.data.len();
        if columns == 0
            || row.children().len() != columns
            || !matches!(row.kind(), NodeKind::ExtensionBlock(block) if block.id == ID && block.data.is_empty())
        {
            return None;
        }
        let column = row.children().iter().position(|&id| id == focus.block)?;
        let row_index = table.children().iter().position(|&id| id == row.id())?;
        let caret_at = |block| TextBlockPosition {
            block,
            offset: 0,
            affinity: Affinity::Downstream,
        };
        let rows = table.children();
        let action = match action {
            BlockAction::AppendRow => BlockAction::InsertRow(rows.len()),
            BlockAction::AppendColumn => BlockAction::InsertColumn(columns),
            other => other,
        };
        let apply = |edits: Vec<Edit>, block| {
            Some(Command::ApplyTransaction {
                transaction: Transaction::new(edits),
                caret: caret_at(block),
            })
        };
        match action {
            BlockAction::InsertRow(gap) if gap <= rows.len() => {
                return insert_row(doc, table, gap, column, columns);
            }
            BlockAction::DeleteRow if rows.len() > 1 => {
                let next = rows
                    .get(row_index + 1)
                    .or_else(|| rows.get(row_index.checked_sub(1)?))?;
                return apply(
                    vec![Edit::RemoveNode(row.id())],
                    *doc.node(*next)?.children().get(column)?,
                );
            }
            BlockAction::MoveRow(gap)
                if gap <= rows.len() && !(row_index..=row_index + 1).contains(&gap) =>
            {
                return apply(
                    vec![Edit::MoveBlocks {
                        first: row.id(),
                        count: 1,
                        gap,
                    }],
                    focus.block,
                );
            }
            BlockAction::InsertColumn(_)
            | BlockAction::MoveColumn(_)
            | BlockAction::DeleteColumn => {
                return edit_column(doc, table, row, column, action);
            }
            BlockAction::Tab | BlockAction::BackTab | BlockAction::Right => {}
            _ => return None,
        }
        if action == BlockAction::BackTab {
            let previous = if column > 0 {
                row.children()[column - 1]
            } else {
                let last = table.children().get(row_index.checked_sub(1)?)?;
                *doc.node(*last)?.children().last()?
            };
            return Some(Command::MoveCaret(caret_at(previous)));
        }
        if let Some(&next) = row.children().get(column + 1) {
            return Some(Command::MoveCaret(caret_at(next)));
        }
        if let Some(&next_row) = table.children().get(row_index + 1) {
            let &first_cell = doc.node(next_row)?.children().first()?;
            return Some(Command::MoveCaret(caret_at(first_cell)));
        }

        if action == BlockAction::Right {
            return None;
        }
        insert_row(doc, table, rows.len(), 0, columns)
    }

    fn valid(&self, doc: &Document, root: &Node) -> bool {
        let NodeKind::ExtensionBlock(table) = root.kind() else {
            return false;
        };
        if is_table_row(root) {
            return root.parent().and_then(|id| doc.node(id)).is_some_and(|parent| {
                matches!(parent.kind(), NodeKind::ExtensionBlock(value) if value.id == ID && !value.data.is_empty())
            }) && root.children().iter().all(|id| {
                doc.node(*id).is_some_and(|cell| {
                    cell.is_kind(kind::Paragraph) && count_line_breaks(doc, cell) == 0
                })
            });
        }
        !root.children().is_empty()
            && table
                .data
                .bytes()
                .all(|b| matches!(b, b'-' | b'l' | b'c' | b'r'))
            && root.children().iter().all(|id| {
                doc.node(*id).is_some_and(|row| {
                    is_table_row(row) && row.children().len() == table.data.len()
                })
            })
    }

    fn write(
        &self,
        doc: &Document,
        root: &Node,
        writer: &BlockWriter<'_>,
    ) -> Result<String, MarkdownError> {
        let NodeKind::ExtensionBlock(extension) = root.kind() else {
            return Err(invalid_table());
        };
        let inlines = writer.inlines;
        let alignments = &extension.data;
        if writer.clipboard
            && root.children().iter().any(|id| {
                doc.node(*id)
                    .is_some_and(|row| row.children().len() != alignments.len())
            })
        {
            let mut rows = Vec::new();
            for id in root.children() {
                let row = doc.node(*id).ok_or_else(invalid_table)?;
                let mut cells = Vec::new();
                for cell in row.children() {
                    cells.push(inlines(
                        doc.node(*cell).ok_or_else(invalid_table)?.children(),
                    )?);
                }
                rows.push(cells.join("\t"));
            }
            return Ok(rows.join("\n"));
        }
        let (header, body) = root.children().split_first().ok_or_else(invalid_table)?;
        let markers = alignments
            .chars()
            .map(|alignment| match alignment {
                '-' => Ok("---"),
                'l' => Ok(":---"),
                'c' => Ok(":---:"),
                'r' => Ok("---:"),
                _ => Err(invalid_table()),
            })
            .collect::<Result<Vec<_>, _>>()?;
        if markers.is_empty() {
            return Err(invalid_table());
        }

        let mut output = String::new();
        write_row(&mut output, doc, *header, markers.len(), inlines)?;
        output.push('\n');
        write_cells(&mut output, markers);
        for &row in body {
            output.push('\n');
            write_row(&mut output, doc, row, alignments.len(), inlines)?;
        }
        Ok(output)
    }
}

impl OpenExtension for Table {
    fn push(&mut self, line: &str) -> bool {
        let mut cells = cells(line);
        if cells.is_empty() || self.padded_cells > MAX_PADDED_CELLS {
            return false;
        }
        let columns = self.alignments.len();
        self.padded_cells += columns.saturating_sub(cells.len());
        cells.resize(columns, String::new());
        self.rows.push(row(cells));
        true
    }

    fn finish(self: Box<Self>) -> Result<ExtensionBlock, MarkdownError> {
        Ok(ExtensionBlock {
            data: self.alignments,
            children: self.rows,
        })
    }
}

fn edit_column(
    doc: &Document,
    table: &Node,
    row: &Node,
    column: usize,
    action: BlockAction<'_>,
) -> Option<Command> {
    let NodeKind::ExtensionBlock(extension) = table.kind() else {
        return None;
    };
    let rows = table.children();
    let columns = extension.data.len();
    let mut data = extension.data.clone();
    if !data.is_ascii() {
        return None;
    }
    match action {
        BlockAction::InsertColumn(gap) if gap <= columns && columns < u16::MAX as usize => {
            data.insert(gap, '-')
        }
        BlockAction::DeleteColumn if columns > 1 => {
            data.remove(column);
        }
        BlockAction::MoveColumn(gap) if gap <= columns && !(column..=column + 1).contains(&gap) => {
            let alignment = data.remove(column);
            data.insert(gap - usize::from(gap > column), alignment);
        }
        _ => return None,
    }
    let mut edits = vec![Edit::SetExtensionData {
        block: table.id(),
        data,
    }];
    let mut ids = doc.unissued_node_ids();
    let mut target = row.children()[column];
    for &id in rows {
        let cells = doc.node(id)?.children();
        if cells.len() != columns {
            return None;
        }
        edits.push(match action {
            BlockAction::InsertColumn(index) => {
                let cell = ids.next()?;
                if id == row.id() {
                    target = cell;
                }
                Edit::InsertNode {
                    id: cell,
                    parent: Some(id),
                    index,
                    kind: kind::Paragraph.into(),
                }
            }
            BlockAction::DeleteColumn => {
                if id == row.id() {
                    target = cells
                        .get(column + 1)
                        .copied()
                        .unwrap_or_else(|| cells[column - 1]);
                }
                Edit::RemoveNode(cells[column])
            }
            BlockAction::MoveColumn(gap) => Edit::MoveBlocks {
                first: cells[column],
                count: 1,
                gap,
            },
            _ => unreachable!(),
        });
    }

    Some(Command::ApplyTransaction {
        transaction: Transaction::new(edits),
        caret: TextBlockPosition {
            block: target,
            offset: 0,
            affinity: Affinity::Downstream,
        },
    })
}

fn insert_row(
    doc: &Document,
    table: &Node,
    index: usize,
    column: usize,
    columns: usize,
) -> Option<Command> {
    let mut ids = doc.unissued_node_ids();
    let row = ids.next()?;
    let mut edits = vec![Edit::InsertNode {
        id: row,
        parent: Some(table.id()),
        index,
        kind: kind::ExtensionBlock {
            id: ID.into(),
            data: String::new(),
        }
        .into(),
    }];
    let mut target = None;
    for index in 0..columns {
        let id = ids.next()?;
        if index == column {
            target = Some(id);
        }
        edits.push(Edit::InsertNode {
            id,
            parent: Some(row),
            index,
            kind: kind::Paragraph.into(),
        });
    }
    Some(Command::ApplyTransaction {
        transaction: Transaction::new(edits),
        caret: TextBlockPosition {
            block: target?,
            offset: 0,
            affinity: Affinity::Downstream,
        },
    })
}

fn invalid_table() -> MarkdownError {
    MarkdownError::Unrepresentable(
        "GFM tables require a header row and the same number of single-line cells in every row",
    )
}

fn is_table_row(node: &Node) -> bool {
    matches!(node.kind(), NodeKind::ExtensionBlock(block) if block.id == ID && block.data.is_empty())
}

fn count_line_breaks(doc: &Document, node: &Node) -> usize {
    let breaks = match node.kind() {
        NodeKind::HardBreak(_) | NodeKind::SoftBreak(_) => 1,
        NodeKind::InlineHtml(kind::InlineHtml(value)) | NodeKind::Code(kind::Code(value)) => {
            usize::from(value.contains('\n'))
        }
        _ => 0,
    };
    breaks
        + node
            .children()
            .iter()
            .map(|&id| count_line_breaks(doc, doc.node(id).expect("linked inline node")))
            .sum::<usize>()
}

fn write_row(
    output: &mut String,
    doc: &Document,
    id: NodeId,
    columns: usize,
    inlines: &dyn Fn(&[NodeId]) -> Result<String, MarkdownError>,
) -> Result<(), MarkdownError> {
    let row = doc.node(id).ok_or_else(invalid_table)?;
    if !is_table_row(row) || row.children().len() != columns {
        return Err(invalid_table());
    }
    let cells = row
        .children()
        .iter()
        .map(|id| {
            let cell = doc.node(*id).ok_or_else(invalid_table)?;
            if !matches!(cell.kind(), NodeKind::Paragraph(_)) {
                return Err(invalid_table());
            }
            let text = inlines(cell.children())?;
            if text.contains('\n') {
                return Err(invalid_table());
            }
            Ok(text.replace('|', "\\|"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    write_cells(output, cells.iter().map(String::as_str));
    Ok(())
}

fn write_cells<'a>(output: &mut String, cells: impl IntoIterator<Item = &'a str>) {
    output.push('|');
    for cell in cells {
        output.push(' ');
        output.push_str(cell);
        output.push_str(" |");
    }
}

impl BlockPresentation for Tables {
    fn block_styles(&self, theme: &Theme, rules: &mut Vec<Rule<BlockStyle>>) {
        let cell = BlockStyle {
            padding: Padding {
                top: 6.,
                bottom: 6.,
                start: 12.,
                end: 12.,
            },
            border: Some(Stroke {
                width: 1.,
                color: theme.rule_color,
            }),
            ..BlockStyle::default()
        };
        let header = BlockStyle {
            text: InlineStyle {
                bold: true,
                background: Some(theme.code_background),
                ..InlineStyle::default()
            },
            ..cell
        };
        for (part, style) in [("header", header), ("cell", cell)] {
            rules.push(Rule {
                id: self.id(),
                data: None,
                part: Some(part),
                style,
            });
        }
    }
}
