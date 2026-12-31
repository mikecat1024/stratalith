import { type RenderExtensionBlock, markExtension } from "../../browser/src/index.js";

const alignments: Readonly<Record<string, string>> = {
  l: "left",
  c: "center",
  r: "right",
};

export const renderTable: RenderExtensionBlock = (node, rows) => {
  if (node.id !== "gfm.table" || !node.data || !rows.length) {
    return undefined;
  }

  const table = document.createElement("table");
  const head = table.createTHead();
  const body = table.createTBody();
  rows.forEach((row, index) => {
    let section = body;
    let tag: "th" | "td" = "td";
    if (index === 0) {
      section = head;
      tag = "th";
    }
    const rendered = section.insertRow();
    Array.from(row.children).forEach((cell, column) => {
      const element = document.createElement(tag);
      if (tag === "th") {
        element.scope = "col";
        markExtension(element, node, "header");
      } else {
        markExtension(element, node, "cell");
      }
      element.style.textAlign = alignments[node.data[column]] ?? "";
      element.append(cell);
      rendered.append(element);
    });
  });
  if (!body.rows.length) {
    body.remove();
  }
  table.style.setProperty("--table-columns", String(table.rows[0].cells.length));
  return table;
};
