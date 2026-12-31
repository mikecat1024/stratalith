import { local, ui } from "./language.js";
import {
  type Markdown,
  type MarkdownNode,
  renderDocument,
} from "../../browser/src/index.js";
import { type Change, highlightText } from "./changes.js";
import { renderExtensions, renderInline } from "./extensions.js";

function element<Tag extends keyof HTMLElementTagNameMap>(
  tag: Tag,
  className: string,
  text?: string,
) {
  const item = document.createElement(tag);
  item.className = className;
  if (text !== undefined) {
    item.textContent = text;
  }
  return item;
}

function paper(markdown: Markdown, nodes: MarkdownNode[]) {
  const view = element("div", "history-paper");
  renderDocument(view, nodes, {
    renderExtension: renderExtensions(markdown.preview),
    renderInline,
    showUrls: true,
  });
  for (const input of view.querySelectorAll("input")) {
    input.disabled = true;
  }
  for (const blank of view.querySelectorAll("p:empty")) {
    blank.append(element("span", "blank", ui("Empty paragraph")));
  }
  return view;
}

export function versionPreview(markdown: Markdown, nodes: MarkdownNode[]) {
  const view = paper(markdown, nodes);
  view.classList.add("history-preview");
  return view;
}

function plainText(nodes: MarkdownNode[]) {
  if (nodes.length !== 1) {
    return undefined;
  }
  const [node] = nodes;
  if (
    (node.kind !== "paragraph" && node.kind !== "heading") ||
    node.children.length !== 1
  ) {
    return undefined;
  }
  const [text] = node.children;
  if (text.kind !== "text") {
    return undefined;
  }
  return text.value;
}

function changeTitle(change: Change, saved: MarkdownNode[], current: MarkdownNode[]) {
  let nodes = current;
  let start = change.current.start;
  if (!nodes.length) {
    nodes = saved;
    start = change.saved.start;
  }
  if (nodes.length > 1) {
    return local(
      `Blocks ${start + 1}–${start + nodes.length}`,
      `ブロック ${start + 1}〜${start + nodes.length}`,
    );
  }
  return blockTitle(nodes[0], start + 1);
}

function blockTitle(node: MarkdownNode, number: number) {
  switch (node.kind) {
    case "heading":
      return local(`Heading · Block ${number}`, `見出し ${number}`);
    case "paragraph":
      return local(`Paragraph ${number}`, `段落 ${number}`);
    case "quote":
      return local(`Quote · Block ${number}`, `引用 ${number}`);
    case "codeBlock":
      return local(`Code · Block ${number}`, `コード ${number}`);
    case "bullet":
    case "ordered":
      return local(`List · Block ${number}`, `リスト ${number}`);
    case "extensionBlock":
      if (node.id === "gfm.table") {
        return local(`Table · Block ${number}`, `表 ${number}`);
      }
      return local(`Block ${number}`, `ブロック ${number}`);
    default:
      return local(`Block ${number}`, `ブロック ${number}`);
  }
}

function changeRow(label: string, kind: string, body: HTMLElement) {
  const line = element("div", `history-line ${kind}`);
  line.append(element("span", "", label), body);
  return line;
}

function changeBody(
  markdown: Markdown,
  saved: MarkdownNode[],
  current: MarkdownNode[],
) {
  const rows = document.createDocumentFragment();
  if (!saved.length) {
    return changeRow(ui("Current"), "current", paper(markdown, current));
  }
  if (!current.length) {
    return changeRow(ui("Earlier"), "saved", paper(markdown, saved));
  }
  const left = paper(markdown, saved);
  const right = paper(markdown, current);
  const before = plainText(saved);
  const after = plainText(current);
  if (before && after && before !== after) {
    const marked = highlightText(before, after);
    left.firstElementChild?.replaceChildren(marked.saved);
    right.firstElementChild?.replaceChildren(marked.current);
  }
  rows.append(
    changeRow(ui("Earlier"), "saved", left),
    changeRow(ui("Current"), "current", right),
  );
  return rows;
}

function restoreButton(change: Change, restore: (change: Change) => void) {
  const button = element("button", "history-apply");
  button.type = "button";
  let label = ui("Restore");
  if (change.saved.start === change.saved.end) {
    label = ui("Remove addition");
  } else if (change.current.start === change.current.end) {
    label = ui("Bring back");
  }
  button.innerHTML =
    '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="m8 4-5 5 5 5M4 9h10a6 6 0 0 1 6 6v4"/></svg>';
  button.append(label);
  button.addEventListener("click", () => restore(change));
  return button;
}

export function versionChanges(
  markdown: Markdown,
  saved: MarkdownNode[],
  current: MarkdownNode[],
  changes: Change[],
  restore: (change: Change) => void,
) {
  if (!changes.length) {
    return element("p", "history-empty", ui("This version matches the current note."));
  }
  const list = element("div", "history-changes");
  const more = element("button", "history-more", ui("Show more changes"));
  more.type = "button";
  let start = 0;
  const append = () => {
    more.remove();
    let first: HTMLElement | undefined;
    for (const change of changes.slice(start, start + 30)) {
      const before = saved.slice(change.saved.start, change.saved.end);
      const after = current.slice(change.current.start, change.current.end);
      const section = element("section", "history-change");
      const title = element("div", "history-change-title");
      const heading = element("h3", "", changeTitle(change, before, after));
      first ??= heading;
      heading.id = `change-${start}`;
      section.setAttribute("aria-labelledby", heading.id);
      title.append(heading);
      if (before.length !== saved.length || after.length !== current.length) {
        title.append(restoreButton(change, restore));
      }
      section.append(title, changeBody(markdown, before, after));
      list.append(section);
      start++;
    }
    if (start < changes.length) {
      list.append(more);
    }
    if (list.isConnected && first) {
      first.tabIndex = -1;
      first.focus();
    }
  };
  more.addEventListener("click", append);
  append();
  return list;
}
