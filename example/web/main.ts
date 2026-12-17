import { attachEditor } from "../../packages/browser/src/editor.js";
import { openDraft } from "./draft.js";
import { connectRelay } from "./relay.js";
import { renderExtensions, renderInline } from "./extensions.js";
import { EditCommand, type MarkdownNode, loadMarkdown } from "../../packages/browser/src/markdown.js";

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

const template = document.querySelector<HTMLElement>("#editor")!;
const source = document.querySelector<HTMLElement>("#source")!;
const status = document.querySelector<HTMLElement>("#status")!;
const saveButton = document.querySelector<HTMLButtonElement>("#save")!;
const newButton = document.querySelector<HTMLButtonElement>("#new-note")!;
const list = document.querySelector<HTMLElement>("#notes")!;
const draftStatus = document.querySelector<HTMLElement>("#draft-status")!;
const relay = new URLSearchParams(location.search).get("relay");
const original = "original";
const catalogKey = `stratalith-notes:${relay ? new URL(relay, location.href).href : "local"}`;

type Note = { id: string; title: string };
type Page = {
  element: HTMLElement;
  markdown: Awaited<ReturnType<typeof loadMarkdown>>;
  status: string;
  error: string;
  focus: () => void;
};

function readNotes(): Note[] {
  try {
    const saved: unknown = JSON.parse(localStorage.getItem(catalogKey) ?? "null");
    if (Array.isArray(saved)) {
      return saved.filter((note): note is Note =>
        note && typeof note.title === "string" &&
        (note.id === original || (typeof note.id === "string" && /^[0-9a-f]{32}$/.test(note.id)))
      );
    }
  } catch (error) {
    showError(error);
  }
  return [];
}

function showError(error: unknown) {
  status.textContent = String(error);
  status.hidden = false;
}

const notes = readNotes();
if (!notes.some(({ id }) => id === original)) {
  notes.unshift({ id: original, title: relay ? "" : "Field notes" });
}
const pages = new Map<string, Page>();
let active: Page | undefined;
let selected = original;

function storeNote(note: Note) {
  try {
    const saved = new Map(readNotes().map((entry) => [entry.id, entry]));
    saved.set(note.id, note);
    localStorage.setItem(catalogKey, JSON.stringify([...saved.values()]));
    for (const entry of saved.values()) {
      if (!notes.some(({ id }) => id === entry.id)) notes.push(entry);
    }
  } catch (error) {
    showError(error);
  }
}

function renderNotes() {
  list.replaceChildren(...notes.map((note) => {
    const button = document.createElement("button");
    button.type = "button";
    button.textContent = note.title || "Untitled";
    if (note.id === selected) {
      button.setAttribute("aria-current", "page");
    }
    button.addEventListener("click", () => void openNote(note));
    return button;
  }));
}

function heading(nodes: MarkdownNode[]): MarkdownNode | undefined {
  for (const node of nodes) {
    if (node.kind === "heading" && node.level === 1) {
      return node;
    }
    const nested = heading(node.children);
    if (nested) {
      return nested;
    }
  }
}

function inlineText(node: MarkdownNode): string {
  if (node.kind === "text" || node.kind === "code") {
    return node.value;
  }
  if (node.kind === "extensionInline") {
    return node.data;
  }
  if (node.kind === "softBreak" || node.kind === "hardBreak") {
    return " ";
  }
  return node.children.map(inlineText).join("");
}

function updateTitle(note: Note, nodes: MarkdownNode[]) {
  const h1 = heading(nodes);
  const title = h1 ? inlineText(h1).replace(/\s+/g, " ").trim() : "";
  if (note.title !== title) {
    note.title = title;
    storeNote(note);
    renderNotes();
  }
}

function updateSource(page: Page) {
  try {
    source.textContent = page.markdown.toMarkdown();
  } catch (error) {
    source.textContent = String(error);
  }
}

async function createPage(note: Note) {
  const element = template.cloneNode(false) as HTMLElement;
  let draft: Awaited<ReturnType<typeof openDraft>> | undefined;
  let latest = 0;
  const setStatus = (message: string) => {
    page.status = message;
    if (page === active) draftStatus.textContent = message;
  };
  const autosave = async (
    stored: Awaited<ReturnType<typeof openDraft>>,
    bytes: Uint8Array,
    nodes: MarkdownNode[],
  ) => {
    const change = ++latest;
    setStatus("Saving…");
    try {
      await stored.save(bytes);
      if (change === latest) {
        updateTitle(note, nodes);
        setStatus("Saved locally");
      }
    } catch (error) {
      if (change === latest) setStatus(`Autosave failed: ${String(error)}`);
    }
  };
  const markdown = await loadMarkdown("./stratalith.wasm", (bytes, nodes) => {
    if (page === active) updateSource(page);
    if (draft) {
      void autosave(draft, bytes, nodes);
    } else {
      updateTitle(note, nodes);
    }
  });
  const page: Page = {
    element,
    markdown,
    status: "",
    error: "",
    focus: () => mounted.focus(),
  };
  if (!relay) {
    try {
      const stored = await openDraft(note.id);
      if (stored.snapshot) {
        page.markdown.restoreDraft(stored.snapshot);
        setStatus("Saved locally");
      } else if (note.id === original) {
        page.markdown.edit(EditCommand.Paste, page.markdown.current().selection, sample);
      }
      draft = stored;
      updateTitle(note, page.markdown.current().nodes);
    } catch (error) {
      setStatus(`Autosave unavailable: ${String(error)}`);
    }
  }
  const mounted = attachEditor(
    element,
    page.markdown,
    (error) => {
      page.error = String(error);
      if (page === active) {
        showError(error);
      }
    },
    { renderExtension: renderExtensions(markdown.preview), renderInline },
  );
  if (relay) {
    const target = note.id === original
      ? new TextEncoder().encode("stratalith-demo1")
      : Uint8Array.from(note.id.match(/../g)!, (byte) => parseInt(byte, 16));
    connectRelay(mounted.sharing, relay, target, setStatus);
  }
  return page;
}

let opening = false;
async function openNote(note: Note) {
  if (opening || (active && note.id === selected)) return;
  opening = true;
  newButton.disabled = true;
  try {
    let page = pages.get(note.id);
    if (!page) {
      page = await createPage(note);
      pages.set(note.id, page);
    }
    (active?.element ?? template).replaceWith(page.element);
    active = page;
    selected = note.id;
    page.focus();
    draftStatus.textContent = page.status;
    status.hidden = !page.error;
    status.textContent = page.error;
    updateSource(page);
    renderNotes();
    saveButton.disabled = false;
  } catch (error) {
    showError(error);
  } finally {
    opening = false;
    newButton.disabled = false;
  }
}

newButton.addEventListener("click", () => {
  const id = Array.from(
    crypto.getRandomValues(new Uint8Array(16)),
    (byte) => byte.toString(16).padStart(2, "0"),
  ).join("");
  const note = { id, title: "" };
  notes.push(note);
  storeNote(note);
  renderNotes();
  void openNote(note);
});

function save() {
  if (!active) return;
  try {
    const file = new Blob([active.markdown.toMarkdown()], { type: "text/markdown;charset=utf-8" });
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
}
saveButton.addEventListener("click", save);
document.addEventListener("keydown", (event) => {
  if ((event.metaKey || event.ctrlKey) &&
      !event.altKey && !event.shiftKey && !event.isComposing &&
      event.key.toLowerCase() === "s") {
    event.preventDefault();
    if (!event.repeat) save();
  }
});
renderNotes();
await openNote(notes.find(({ id }) => id === original)!);
