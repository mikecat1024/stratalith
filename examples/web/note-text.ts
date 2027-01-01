import type { MarkdownNode } from "../../browser/src/wasm.js";

export function blockText(node: MarkdownNode): string {
  if ("value" in node) {
    return node.value;
  }
  if (node.kind === "extensionInline") {
    return node.data;
  }
  if (node.kind === "softBreak" || node.kind === "hardBreak") {
    return " ";
  }
  let separator = " ";
  if (
    ["paragraph", "heading", "emphasis", "strong", "link", "image"].includes(node.kind)
  ) {
    separator = "";
  }
  return node.children.map(blockText).join(separator);
}

export function searchTerm(value: string) {
  return value.normalize("NFKC").trim().replace(/\s+/gu, " ").toLowerCase();
}
