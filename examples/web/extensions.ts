import { local, ui } from "./language.js";
import {
  type RenderExtensionBlock,
  type RenderExtensionInline,
  markExtension,
} from "../../browser/src/index.js";
import { renderTable } from "./table.js";

export const renderInline: RenderExtensionInline = (node) => {
  if (node.id === "gfm.strikethrough") {
    const element = document.createElement("del");
    element.textContent = node.data;
    return element;
  }
  if (node.id === "gfm.task") {
    const checkbox = document.createElement("input");
    checkbox.type = "checkbox";
    checkbox.dataset.activateInline = "";
    // Prevent a press from starting a text selection. The click still activates the task.
    checkbox.addEventListener("mousedown", (event) => event.preventDefault());
    checkbox.setAttribute("aria-label", ui("Complete task"));
    checkbox.checked = node.data !== "[ ]";
    return checkbox;
  }

  if (node.id !== "example.wiki" && node.id !== "example.math") {
    return undefined;
  }
  const element = document.createElement(
    { "example.wiki": "span", "example.math": "var" }[node.id],
  );
  element.textContent = node.data;
  if (node.id === "example.wiki") {
    element.setAttribute("role", "link");
    element.tabIndex = 0;
    element.title = local("Open note · " + node.data, "「" + node.data + "」を開く");
  }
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
      pageBreak.setAttribute("aria-label", ui("Page break"));
      return pageBreak;
    }
    if (node.id !== "example.callout") {
      return renderTable(node, children);
    }
    const aside = document.createElement("aside");
    aside.dataset.callout = node.data;
    let description = node.data;
    if (node.data === "note") {
      description = local("note", "メモ");
    }
    if (node.data === "warning") {
      description = local("warning", "注意");
    }
    aside.setAttribute("aria-label", description);
    const title = document.createElement("div");
    title.contentEditable = "false";
    markExtension(title, node, "title");
    aside.append(title, ...children);
    return aside;
  };
}
