import {
  type RenderExtensionBlock,
  type RenderExtensionInline,
  markExtension,
} from "../../packages/browser/src/index.js";
import { renderTable } from "./table.js";

export const renderInline: RenderExtensionInline = (node) => {
  if (node.id !== "example.wiki" && node.id !== "example.math") {
    return undefined;
  }
  const element = document.createElement(
    { "example.wiki": "span", "example.math": "var" }[node.id],
  );
  element.textContent = node.data;
  return element;
};

export function renderExtensions(
  preview: (id: string, source: string) => string,
): RenderExtensionBlock {
  return (node, children) => {
    if (
      (node.id === "example.mermaid" || node.id === "example.display") &&
      children[0]
    ) {
      const source = children[0];
      const box = document.createElement("figure");
      const caption = document.createElement("figcaption");
      markExtension(caption, node, "caption");
      caption.contentEditable = "false";
      caption.textContent = preview(node.id, source.textContent ?? "");
      box.append(caption, source);
      return box;
    }
    if (node.id === "example.page-break") {
      const pageBreak = document.createElement("hr");
      pageBreak.setAttribute("aria-label", "Page break");
      return pageBreak;
    }
    if (node.id !== "example.callout") {
      return renderTable(node, children);
    }
    const aside = document.createElement("aside");
    aside.dataset.callout = node.data;
    aside.setAttribute("aria-label", node.data);
    const title = document.createElement("div");
    title.contentEditable = "false";
    markExtension(title, node, "title");
    aside.append(title, ...children);
    return aside;
  };
}
