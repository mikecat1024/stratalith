import type {
  RenderExtensionBlock,
  RenderExtensionInline,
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

// A small, inert preview of simple Mermaid flowchart edges. Keep source editable for the full grammar.
function previewSource(id: string, source: HTMLElement) {
  const box = document.createElement("figure");
  const preview = document.createElement("figcaption");
  preview.contentEditable = "false";
  const text = source.textContent ?? "";
  if (id === "example.mermaid") {
    const edges = text.split("\n").flatMap((line) => {
      const match = /^\s*([\w-]+)\s*-->\s*([\w-]+)\s*;?\s*$/u.exec(line);
      if (!match) {
        return [];
      }
      return [match[1] + " → " + match[2]];
    });
    preview.textContent = edges.join("\n") || "Mermaid";
  } else {
    const math = document.createElement("var");
    math.textContent = text || "Math";
    preview.append(math);
  }
  box.append(preview, source);
  return box;
}

export const renderExtensions: RenderExtensionBlock = (node, children) => {
  if ((node.id === "example.mermaid" || node.id === "example.display") && children[0]) {
    return previewSource(node.id, children[0]);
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
  aside.append(...children);
  return aside;
};
