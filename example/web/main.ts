import { attachEditor } from "../../packages/browser/src/editor.js";
import { openDraft } from "./draft.js";
import { connectRelay } from "./relay.js";
import { renderExtensions, renderInline } from "./extensions.js";
import {
  type DocumentSelection,
  EditCommand,
  type MarkdownNode,
  loadMarkdown,
} from "../../packages/browser/src/markdown.js";

const sample = `# Field notes

> Take the scenic route.

Leave room for **one more stop**.

| Stop | Plan |
| --- | --- |
| Coast | Walk |
| Harbor | Lunch |

:::note
Check [[Tide times]] before heading out.
:::

- Explore the coast
  - Walk the headland
- Pack a camera`;

const editor = document.querySelector("#editor");
const source = document.querySelector("#source");
const status = document.querySelector("#status");
const saveButton = document.querySelector("#save");
const draftStatus = document.querySelector("#draft-status");
if (
  !(editor instanceof HTMLElement) ||
  !(source instanceof HTMLElement) ||
  !(status instanceof HTMLElement) ||
  !(saveButton instanceof HTMLButtonElement) ||
  !(draftStatus instanceof HTMLElement)
) {
  throw new Error("Missing editor elements");
}

function showError(error: unknown) {
  if (status instanceof HTMLElement) {
    status.textContent = String(error);
    status.hidden = false;
  }
}

function inlineLength(node: MarkdownNode): number {
  switch (node.kind) {
    case "text":
    case "code":
      return Array.from(node.value).length;
    case "link":
    case "strong":
    case "emphasis":
      return node.children.reduce((sum, child) => sum + inlineLength(child), 0);
    default:
      return 1;
  }
}

// The clipboard API addresses blocks in preorder and text by Unicode scalar offset.
function documentRange(nodes: MarkdownNode[]): DocumentSelection {
  let index = 0;
  let first = -1;
  let last = 0;
  let end = 0;
  const visit = (node: MarkdownNode) => {
    const block = index++;
    if (
      ["quote", "item", "ordered", "bullet", "extensionBlock"].includes(node.kind) &&
      node.children.length
    ) {
      node.children.forEach(visit);
      return;
    }
    if (first < 0) {
      first = block;
    }
    last = block;
    if (node.kind === "codeBlock") {
      end = Array.from(node.value).length || 1;
    } else if (node.children.length) {
      end = node.children.reduce((sum, child) => sum + inlineLength(child), 0);
    } else {
      end = Number(node.kind !== "paragraph");
    }
  };
  nodes.forEach(visit);
  return [first, 0, last, end, 0];
}

try {
  let draft: Awaited<ReturnType<typeof openDraft>> | undefined;
  let latest = 0;
  const autosave = async (bytes: Uint8Array) => {
    if (!draft) {
      return;
    }
    const change = ++latest;
    draftStatus.textContent = "Saving…";
    try {
      await draft.save(bytes);
      if (change === latest) {
        draftStatus.textContent = "Saved locally";
      }
    } catch (error) {
      if (change === latest) {
        draftStatus.textContent = `Autosave failed: ${String(error)}`;
      }
    }
  };
  const markdown = await loadMarkdown("./stratalith.wasm", (bytes, nodes) => {
    void autosave(bytes);
    updateSource(nodes);
  });
  const updateSource = (nodes: MarkdownNode[]) => {
    try {
      source.textContent = markdown.selected(documentRange(nodes));
    } catch (error) {
      source.textContent = String(error);
    }
  };
  const restoreLocalDraft = async () => {
    try {
      const stored = await openDraft();
      if (stored.snapshot) {
        markdown.restoreDraft(stored.snapshot);
        updateSource(markdown.current().nodes);
        draftStatus.textContent = "Saved locally";
      } else {
        markdown.edit(EditCommand.Paste, markdown.current().selection, sample);
      }
      draft = stored;
    } catch (error) {
      draftStatus.textContent = `Autosave unavailable: ${String(error)}`;
    }
  };
  const relay = new URLSearchParams(location.search).get("relay");
  if (!relay) {
    await restoreLocalDraft();
  }
  const mounted = attachEditor(
    editor,
    markdown,
    showError,
    renderExtensions,
    renderInline,
  );
  if (relay) {
    connectRelay(mounted.sharing, relay, (message) => {
      draftStatus.textContent = message;
    });
  }
  const save = () => {
    try {
      const file = new Blob([markdown.toMarkdown()], {
        type: "text/markdown;charset=utf-8",
      });
      const url = URL.createObjectURL(file);
      const link = document.createElement("a");
      link.download = "document.md";
      link.href = url;
      link.click();
      window.setTimeout(() => URL.revokeObjectURL(url), 1000);
      status.hidden = true;
    } catch (error) {
      showError(error);
    }
  };
  saveButton.addEventListener("click", save);
  document.addEventListener("keydown", (event) => {
    if (
      (event.metaKey || event.ctrlKey) &&
      !event.altKey &&
      !event.shiftKey &&
      !event.isComposing &&
      event.key.toLowerCase() === "s"
    ) {
      event.preventDefault();
      if (!event.repeat) {
        save();
      }
    }
  });
  saveButton.disabled = false;
  status.hidden = true;
} catch (error) {
  showError(error);
}
