import { openDraft } from "./draft.js";
import { connectRelay } from "./relay.js";
import { renderExtensions, renderInline } from "./extensions.js";
import {
  type DraftCapture,
  EditCommand,
  type MarkdownNode,
  attachEditor,
  loadMarkdown,
} from "../../browser/src/index.js";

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

function elementById(id: string) {
  const element = document.getElementById(id);
  if (!element) {
    throw new Error(`Missing #${id}`);
  }
  return element;
}

function buttonById(id: string) {
  const button = elementById(id);
  if (!(button instanceof HTMLButtonElement)) {
    throw new Error(`Expected a button for #${id}`);
  }
  return button;
}

const template = elementById("editor");
const source = elementById("source");
const status = elementById("status");
const saveButton = buttonById("save");
const newButton = buttonById("new-note");
const list = elementById("notes");
const draftStatus = elementById("draft-status");
const relay = new URLSearchParams(location.search).get("relay");
const syncButton = buttonById("sync");
syncButton.hidden = !relay;
const original = "original";
let catalogKey = "stratalith-notes:local";
if (relay) {
  catalogKey = `stratalith-notes:${new URL(relay, location.href).href}`;
}

type Note = { id: string; title: string };
type Page = {
  element: HTMLElement;
  markdown: Awaited<ReturnType<typeof loadMarkdown>>;
  status: string;
  error: string;
  focus: () => void;
  disconnect?: () => void;
  toggleSync: () => void;
};

function isNote(value: unknown): value is Note {
  if (!value || typeof value !== "object" || !("id" in value) || !("title" in value)) {
    return false;
  }
  return (
    typeof value.title === "string" &&
    typeof value.id === "string" &&
    (value.id === original || /^[0-9a-f]{32}$/.test(value.id))
  );
}

function readNotes(): Note[] {
  try {
    const saved: unknown = JSON.parse(localStorage.getItem(catalogKey) ?? "null");
    if (Array.isArray(saved)) {
      return saved.filter(isNote);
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
let firstNote = notes.find(({ id }) => id === original);
if (!firstNote) {
  firstNote = { id: original, title: "" };
  if (!relay) {
    firstNote.title = "Field notes";
  }
  notes.unshift(firstNote);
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
      if (!notes.some(({ id }) => id === entry.id)) {
        notes.push(entry);
      }
    }
  } catch (error) {
    showError(error);
  }
}

function renderNotes() {
  list.replaceChildren(
    ...notes.map((note) => {
      const button = document.createElement("button");
      button.type = "button";
      button.textContent = note.title || "Untitled";
      if (note.id === selected) {
        button.setAttribute("aria-current", "page");
      }
      button.addEventListener("click", () => void openNote(note));
      return button;
    }),
  );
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
  return undefined;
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

function updateTitle(noteId: string, nodes: MarkdownNode[]) {
  const note = notes.find(({ id }) => id === noteId);
  const h1 = heading(nodes);
  let title = "";
  if (h1) {
    title = inlineText(h1).replace(/\s+/g, " ").trim();
  }
  if (note && note.title !== title) {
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
  const element = template.cloneNode(false);
  if (!(element instanceof HTMLElement)) {
    throw new Error("Invalid editor template");
  }
  let draft: Awaited<ReturnType<typeof openDraft>> | undefined;
  let latest = 0;
  let connection = "";
  let storage = "";
  const renderStatus = () => {
    page.status = storage;
    if (connection && (storage === "Saved locally" || !storage)) {
      page.status = connection;
    }
    if (page === active) {
      draftStatus.textContent = page.status;
    }
  };
  const setStatus = (message: string) => {
    storage = message;
    renderStatus();
  };
  const setConnection = (message: string) => {
    connection = message;
    renderStatus();
  };
  let draftId = note.id;
  if (relay) {
    draftId = `${catalogKey}:${note.id}`;
  }
  const pausedKey = `stratalith-paused:${draftId}`;
  const autosave = async (
    stored: Awaited<ReturnType<typeof openDraft>>,
    snapshot: DraftCapture,
    nodes: MarkdownNode[],
  ) => {
    const change = ++latest;
    setStatus("Saving…");
    try {
      await stored.save(snapshot, page.markdown.mergeDraft);
      if (change === latest) {
        updateTitle(note.id, nodes);
        setStatus("Saved locally");
      }
    } catch (error) {
      if (change === latest) {
        setStatus(`Autosave failed: ${String(error)}`);
      }
    }
  };
  const markdown = await loadMarkdown("./stratalith.wasm", (snapshot, nodes) => {
    if (page === active) {
      updateSource(page);
    }
    if (draft) {
      void autosave(draft, snapshot, nodes);
    } else {
      updateTitle(note.id, nodes);
    }
  });
  const page: Page = {
    element,
    markdown,
    status: "",
    error: "",
    focus: () => mounted.focus(),
    toggleSync() {
      if (!relay) {
        return;
      }
      if (page.disconnect) {
        page.disconnect();
        page.disconnect = undefined;
        setConnection("");
        localStorage.setItem(pausedKey, "1");
        return;
      }

      let target = new TextEncoder().encode("stratalith-demo1");
      if (note.id !== original) {
        target = Uint8Array.from(note.id.match(/../g) ?? [], (byte) =>
          parseInt(byte, 16),
        );
      }
      page.disconnect = connectRelay(mounted.sharing, relay, target, setConnection);
      localStorage.removeItem(pausedKey);
    },
  };
  try {
    let initialize;
    if (!relay && note.id === original) {
      initialize = () => {
        page.markdown.edit(
          EditCommand.Paste,
          page.markdown.current().selection,
          sample,
        );
      };
    }
    const stored = await openDraft(draftId, page.markdown, initialize);
    if (stored.found) {
      setStatus("Saved locally");
    }
    draft = stored;
    updateTitle(note.id, page.markdown.current().nodes);
  } catch (error) {
    setStatus(`Autosave unavailable: ${String(error)}`);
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
  if (relay && !localStorage.getItem(pausedKey)) {
    page.toggleSync();
  }
  return page;
}

function renderSyncButton() {
  syncButton.disabled = !active;
  syncButton.textContent = "Resume sync";
  if (active?.disconnect) {
    syncButton.textContent = "Pause sync";
  }
}

syncButton.addEventListener("click", () => {
  try {
    active?.toggleSync();
    renderSyncButton();
  } catch (error) {
    showError(error);
  }
});

let opening = false;
async function openNote(note: Note) {
  if (opening || (active && note.id === selected)) {
    return;
  }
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
    renderSyncButton();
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
  const id = Array.from(crypto.getRandomValues(new Uint8Array(16)), (byte) =>
    byte.toString(16).padStart(2, "0"),
  ).join("");
  const note = { id, title: "" };
  notes.push(note);
  storeNote(note);
  renderNotes();
  void openNote(note);
});

function save() {
  if (!active) {
    return;
  }
  try {
    const file = new Blob([active.markdown.toMarkdown()], {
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
}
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
renderNotes();
await openNote(firstNote);
