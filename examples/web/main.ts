import { isNoteId, locateNote, newId, original, workspaceFor } from "./workspace.js";
import { setupCompletion } from "./completion.js";
import { forgetAppearance, pageAppearance, writingTools } from "./appearance.js";
import { buttonById, elementById } from "./elements.js";
import { download, filename, previewImage, setupImport } from "./files.js";
import {
  type HistoryPage,
  closeHistory,
  historyChanged,
  openHistory,
} from "./history.js";
import { deleteDraft, openDraft } from "./draft.js";
import {
  forgetPosition,
  lastNote,
  rememberNote,
  rememberPosition,
  restoreScroll,
  resumePosition,
} from "./resume.js";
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

setupCompletion();
const template = elementById("editor");
const source = elementById("source");
const status = elementById("status");
const saveButton = buttonById("save");
const historyButton = buttonById("history-open");
const newButton = buttonById("new-note");
const dialog = elementById("delete-dialog");
if (!(dialog instanceof HTMLDialogElement)) {
  throw new Error("Expected a dialog for #delete-dialog");
}
const deleteDialog = dialog;
const deleteTitle = elementById("delete-title");
const cancelDelete = buttonById("cancel-delete");
const confirmDelete = buttonById("confirm-delete");
const list = elementById("notes");
const titleLabel = elementById("title");
const sidebar = elementById("sidebar");
const workspaceElement = elementById("workspace");
const toggle = buttonById("toggle");
const shade = elementById("shade");
const compact = matchMedia("(max-width: 760px)");
const searchInput = elementById("search");
if (!(searchInput instanceof HTMLInputElement)) {
  throw new Error("Expected an input for #search");
}
const search = searchInput;
const empty = elementById("empty");
const markdownButton = buttonById("markdown");
const draftStatus = elementById("draft-status");
const workspace = workspaceFor(new URL(location.href));
const { catalogKey } = workspace;
const syncButton = buttonById("sync");
syncButton.hidden = workspace.kind === "local";
if (workspace.kind === "demo") {
  elementById("import-help").hidden = true;
  elementById("device").querySelector("span")?.replaceChildren("Shared demo");
  elementById("storage-help").textContent =
    "This demo shares edits and history with everyone on the relay. Keep private notes out of the demo.";
  elementById("delete-description").textContent =
    "This deletes the note and its history from this browser and stops syncing it. The shared copy stays on the server.";
}

type Note = { id: string; title: string; copyLabel?: string };
type NoteContent = { version: Uint8Array; blocks: number } | { markdown: string };
type Page = HistoryPage & {
  element: HTMLElement;
  appearance(): void;
  status: string;
  error: string;
  remember: () => void;
  dispose: () => void;
  disconnect?: () => void;
  toggleSync: () => void;
};

function isNote(value: unknown): value is Note {
  if (!value || typeof value !== "object" || !("id" in value) || !("title" in value)) {
    return false;
  }
  return (
    typeof value.title === "string" &&
    isNoteId(value.id) &&
    (!("copyLabel" in value) || typeof value.copyLabel === "string")
  );
}

function originalNote(): Note {
  if (workspace.kind === "demo") {
    return { id: original, title: "" };
  }
  return { id: original, title: "Field notes" };
}

function readNotes(): Note[] {
  let notes: Note[] = [];
  try {
    const saved: unknown = JSON.parse(localStorage.getItem(catalogKey) ?? "null");
    if (
      saved &&
      typeof saved === "object" &&
      "notes" in saved &&
      Array.isArray(saved.notes)
    ) {
      const entries = saved.notes.filter(isNote);
      if (entries.length) {
        return entries;
      }
    }
    if (Array.isArray(saved)) {
      notes = saved.filter(isNote);
    }
  } catch (error) {
    showError(error);
  }
  // Older catalogs left the sample implicit until its title changed.
  if (!notes.some(({ id }) => id === original)) {
    notes.unshift(originalNote());
  }
  return notes;
}

function showError(error: unknown) {
  status.textContent = String(error);
  status.hidden = false;
}

let notes = readNotes();
const last = lastNote(catalogKey);
const firstNote = notes.find(({ id }) => id === last) ?? notes[0];
const pages = new Map<string, Page>();
let active: Page | undefined;
let selected = firstNote.id;
let pendingDelete: Note | undefined;

function writeNotes(entries: Note[]) {
  localStorage.setItem(catalogKey, JSON.stringify({ notes: entries }));
}

function storeNote(note: Note, create = false) {
  try {
    const saved = new Map(readNotes().map((entry) => [entry.id, entry]));
    // A delayed autosave must not bring back a note deleted in another tab.
    if (!create && !saved.has(note.id)) {
      return;
    }
    saved.set(note.id, note);
    const entries = [...saved.values()];
    writeNotes(entries);
    notes = entries;
  } catch (error) {
    showError(error);
  }
}

function noteLabel(note: Note) {
  return note.copyLabel ?? (note.title || "Untitled");
}

function copyName(entries: Note[], title: string) {
  const labels = new Set(entries.map(noteLabel));
  const base = title || "Untitled";
  let copyLabel = `Copy of ${base}`;
  for (let index = 2; labels.has(copyLabel); index++) {
    copyLabel = `Copy ${index} of ${base}`;
  }
  return copyLabel;
}

function registerNote(id: string, nodes: MarkdownNode[], seed: NoteContent) {
  const entries = readNotes();
  const title = noteTitle(nodes);
  const entry: Note = { id, title };
  if ("version" in seed) {
    entry.copyLabel = copyName(entries, title);
  }
  entries.push(entry);
  writeNotes(entries);
  notes = entries;
  search.value = "";
}

function setSidebar(open: boolean) {
  sidebar.hidden = !open;
  workspaceElement.inert = compact.matches && open;
  shade.hidden = !workspaceElement.inert;
  toggle.setAttribute("aria-expanded", String(open));
}

setSidebar(!compact.matches);
writingTools(
  search,
  () => setSidebar(true),
  () => {
    if (active && source.hidden && !workspaceElement.inert) {
      active.element.focus({ preventScroll: true });
    }
  },
);
buttonById("close-sidebar").addEventListener("click", () => {
  setSidebar(false);
  toggle.focus();
});
compact.addEventListener("change", () => setSidebar(!compact.matches));
toggle.addEventListener("click", () => {
  setSidebar(!!sidebar.hidden);
  if (!sidebar.hidden) {
    search.focus();
  }
});
shade.addEventListener("click", () => {
  setSidebar(false);
  toggle.focus();
});
sidebar.addEventListener("keydown", (event) => {
  if (event.key === "Escape" && !event.isComposing) {
    if (event.target === search && search.value) {
      return;
    }
    setSidebar(false);
    toggle.focus();
  }
});
history.scrollRestoration = "manual";
function rememberActive() {
  if (source.hidden) {
    active?.remember();
  }
}

window.addEventListener("pagehide", rememberActive);
document.addEventListener("visibilitychange", () => {
  if (document.hidden) {
    rememberActive();
  }
});

function displayPage(page: Page, showSource: boolean) {
  page.element.toggleAttribute("hidden", showSource);
  source.hidden = !showSource;
  page.appearance();
  markdownButton.setAttribute("aria-pressed", String(showSource));
  if (showSource) {
    markdownButton.title = "Back to visual editor";
    updateSource(page);
    window.scrollTo(0, 0);
  } else {
    markdownButton.title = "Markdown source";
    source.textContent = "";
    page.focus();
  }
}

markdownButton.addEventListener("click", () => {
  if (!active) {
    return;
  }
  rememberActive();
  displayPage(active, !!source.hidden);
});

function filterNotes() {
  const query = search.value.trim().toLowerCase();
  for (const row of list.querySelectorAll<HTMLElement>(".note-row")) {
    row.hidden = !(row.textContent ?? "").toLowerCase().includes(query);
  }
  empty.hidden = !!list.querySelector(".note-row:not([hidden])");
}

search.addEventListener("input", filterNotes);

function renderNotes() {
  elementById("note-count").textContent = String(notes.length);
  list.replaceChildren(
    ...notes.map((note) => {
      const row = document.createElement("div");
      row.className = "note-row";
      const button = document.createElement("button");
      button.type = "button";
      const label = document.createElement("span");
      label.id = `note-${note.id}`;
      label.textContent = noteLabel(note);
      button.title = label.textContent;
      button.innerHTML = '<svg aria-hidden="true"><use href="#file"/></svg>';
      button.append(label);
      if (note.id === selected) {
        button.setAttribute("aria-current", "page");
        titleLabel.textContent = label.textContent;
        document.title = label.textContent + " · Stratalith";
      }
      button.addEventListener("click", () => void openNote(note));
      const remove = document.createElement("button");
      remove.type = "button";
      remove.className = "delete-note";
      remove.title = "Delete note";
      remove.setAttribute("aria-label", remove.title);
      remove.setAttribute("aria-describedby", label.id);
      remove.setAttribute("aria-haspopup", "dialog");
      remove.innerHTML = '<svg aria-hidden="true"><use href="#trash"/></svg>';
      remove.addEventListener("click", () => {
        if (!opening) {
          pendingDelete = note;
          deleteTitle.textContent = noteLabel(note);
          deleteDialog.showModal();
        }
      });
      row.append(button, remove);
      return row;
    }),
  );
  filterNotes();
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

function firstLine(nodes: MarkdownNode[]): string {
  for (const node of nodes) {
    let line: string;
    if (node.kind === "paragraph" || node.kind === "heading") {
      line = inlineText(node).trim();
    } else if (node.kind === "codeBlock") {
      [line] = node.value.trim().split("\n", 1);
    } else {
      line = firstLine(node.children);
    }
    if (line) {
      return line;
    }
  }
  return "";
}

function noteTitle(nodes: MarkdownNode[]) {
  const h1 = heading(nodes);
  let title = "";
  if (h1) {
    title = inlineText(h1).trim();
  }
  if (!title) {
    title = firstLine(nodes);
  }
  return Array.from(title.replace(/\s+/gu, " ")).slice(0, 80).join("");
}

function updateTitle(noteId: string, nodes: MarkdownNode[]) {
  const note = notes.find(({ id }) => id === noteId);
  const title = noteTitle(nodes);
  if (note && note.title !== title) {
    note.title = title;
    delete note.copyLabel;
    storeNote(note);
    renderNotes();
  }
}

function updateSource(page: Page) {
  try {
    source.textContent = page.markdown.toMarkdown({ preview: true });
  } catch (error) {
    source.textContent = String(error);
  }
}

function pageInitializer(page: HistoryPage, note: Note, copy?: NoteContent) {
  const { markdown } = page;
  if (copy && "markdown" in copy) {
    return () => {
      if (
        !markdown.edit(EditCommand.Paste, markdown.current().selection, copy.markdown)
      ) {
        throw new Error("This Markdown could not be read.");
      }
    };
  }
  if (copy) {
    // Only the selected tree crosses into the new note, never the original operation log.
    return () => {
      const initial = markdown.current();
      const result = markdown.edit(
        EditCommand.ReplaceBlocks,
        initial.selection,
        undefined,
        undefined,
        {
          version: copy.version,
          operationCount: 0,
          current: { start: 0, end: initial.nodes.length },
          saved: { start: 0, end: copy.blocks },
        },
      );
      if (!result) {
        throw new Error("Could not copy this version.");
      }
    };
  }
  if (!page.shared && note.id === original) {
    return () => {
      markdown.edit(EditCommand.Paste, markdown.current().selection, sample);
    };
  }
  return undefined;
}

function showDraftStatus(message: string) {
  draftStatus.textContent = message;
  draftStatus.removeAttribute("data-state");
  if (message === "Saved locally") {
    draftStatus.dataset.state = "saved";
  } else if (message.startsWith("Autosave")) {
    draftStatus.dataset.state = "error";
  }
}

function showSampleCover(note: Note) {
  return (
    workspace.kind === "local" &&
    note.id === original &&
    note.title === originalNote().title
  );
}

async function createPage(note: Note, copy?: NoteContent) {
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
      showDraftStatus(page.status);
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
  const { draftId, sync } = locateNote(workspace, note.id);
  const sampleCover = showSampleCover(note);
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
    historyChanged(page);
    if (page === active && status.querySelector("button")) {
      // A local or shared edit may have moved the paragraph named by the warning.
      status.replaceChildren();
      status.hidden = true;
    }
    if (page === active && !source.hidden) {
      updateSource(page);
    }
    if (draft) {
      void autosave(draft, snapshot, nodes);
    } else {
      updateTitle(note.id, nodes);
    }
  });
  let position: ReturnType<typeof rememberPosition>;
  const page: Page = {
    element,
    markdown,
    shared: !!sync,
    appearance() {
      pageAppearance(draftId, sampleCover);
    },
    get versions() {
      return draft?.versions;
    },
    openCopy(version, blocks) {
      if (active === page && !sync) {
        void openNote(blankNote(), false, { version, blocks });
      }
    },
    async isCurrent() {
      return active === page && (!draft || (await draft.isCurrent()));
    },
    async restore(replacement) {
      if (active !== page) {
        return false;
      }
      displayPage(page, false);
      return mounted.replaceBlocks(replacement);
    },
    status: "",
    error: "",
    focus() {
      if (page !== active || !source.hidden) {
        return;
      }
      mounted.focus();
      restoreScroll(element, position);
    },
    remember() {
      position = rememberPosition(
        draftId,
        element,
        draft?.revision(),
        mounted.selection(),
      );
    },
    dispose() {
      closeHistory(page);
      latest++;
      page.disconnect?.();
      mounted.destroy();
      draft?.close();
      draft = undefined;
    },
    toggleSync() {
      if (!sync) {
        return;
      }
      if (page.disconnect) {
        page.disconnect();
        page.disconnect = undefined;
        setConnection("");
        localStorage.setItem(sync.pausedKey, "1");
        return;
      }

      page.disconnect = connectRelay(
        mounted.sharing,
        sync.relay,
        sync.target,
        setConnection,
      );
      localStorage.removeItem(sync.pausedKey);
    },
  };
  try {
    const initialize = pageInitializer(page, note, copy);
    const stored = await openDraft(draftId, page.markdown, initialize);
    if (stored.found) {
      setStatus("Saved locally");
    } else if (!sync) {
      setStatus("Ready to write");
    }
    draft = stored;
    const revision = stored.revision();
    if (revision !== undefined) {
      position = resumePosition(draftId, revision, markdown);
    }
    updateTitle(note.id, page.markdown.current().nodes);
  } catch (error) {
    if (copy) {
      draft?.close();
      throw error;
    }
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
    {
      renderExtension: renderExtensions(markdown.preview),
      renderInline,
      renderImage: previewImage,
    },
  );
  if (sync && !localStorage.getItem(sync.pausedKey)) {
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

historyButton.addEventListener("click", () => {
  if (active && !opening) {
    rememberActive();
    openHistory(active, titleLabel.textContent ?? "");
  }
});

let opening = false;
let refreshPending = false;
function finishOpening() {
  opening = false;
  newButton.disabled = false;
  markdownButton.disabled = !active;
  historyButton.disabled = !active;
  if (refreshPending) {
    refreshNotes();
  }
}

function returnToEditor(page: Page) {
  if (source.hidden) {
    page.remember();
    page.focus();
  }
}

async function preparePage(note: Note, copy?: NoteContent) {
  const existing = pages.get(note.id);
  if (existing) {
    return existing;
  }
  const page = await createPage(note, copy);
  if (copy) {
    // Advertise the new note to other tabs only after its contents are durable.
    try {
      registerNote(note.id, page.markdown.current().nodes, copy);
    } catch (error) {
      page.dispose();
      await deleteDraft(locateNote(workspace, note.id).draftId);
      throw error;
    }
  }
  pages.set(note.id, page);
  return page;
}

function isImport(seed?: NoteContent) {
  return seed && "markdown" in seed;
}
async function openNote(note: Note, showSource = !source.hidden, copy?: NoteContent) {
  if (compact.matches) {
    setSidebar(false);
  }
  if (opening) {
    return;
  }
  if (active && note.id === selected) {
    returnToEditor(active);
    return;
  }
  opening = true;
  newButton.disabled = true;
  markdownButton.disabled = true;
  historyButton.disabled = true;
  try {
    const page = await preparePage(note, copy);
    rememberActive();
    (active?.element ?? template).replaceWith(page.element);
    active = page;
    renderSyncButton();
    selected = note.id;
    rememberNote(catalogKey, note.id);
    displayPage(page, showSource);
    showDraftStatus(page.status);
    status.hidden = !page.error;
    status.textContent = page.error;
    renderNotes();
    saveButton.disabled = false;
  } catch (error) {
    if (isImport(copy)) {
      throw error;
    }
    showError(error);
  } finally {
    finishOpening();
  }
}

function blankNote(): Note {
  return { id: newId(), title: "" };
}

setupImport(
  workspace.kind === "local",
  () => !opening && !!active,
  (markdown) => openNote(blankNote(), false, { markdown }),
  (message) => {
    elementById("import-error").textContent = message;
    const failure = elementById("import-dialog");
    if (failure instanceof HTMLDialogElement) {
      failure.showModal();
    }
  },
);

newButton.addEventListener("click", () => {
  search.value = "";
  const note = blankNote();
  notes.push(note);
  storeNote(note, true);
  renderNotes();
  void openNote(note, false);
});

function refreshNotes() {
  if (opening) {
    refreshPending = true;
    return;
  }
  refreshPending = false;
  const index = notes.findIndex(({ id }) => id === selected);
  notes = readNotes();
  const present = new Set(notes.map(({ id }) => id));
  if (pendingDelete && !present.has(pendingDelete.id)) {
    deleteDialog.close();
  }
  for (const [id, page] of pages) {
    if (!present.has(id)) {
      page.dispose();
      pages.delete(id);
      forgetPosition(locateNote(workspace, id).draftId);
    }
  }
  renderNotes();
  if (present.has(selected)) {
    return;
  }

  active?.element.replaceWith(template);
  active = undefined;
  saveButton.disabled = true;
  renderSyncButton();
  source.hidden = true;
  source.textContent = "";
  search.value = "";
  void openNote(notes[index] ?? notes[notes.length - 1], false);
}

window.addEventListener("storage", (event) => {
  if (event.key === catalogKey) {
    refreshNotes();
  }
});

async function removeNote(note: Note) {
  const { draftId, sync } = locateNote(workspace, note.id);
  confirmDelete.disabled = true;
  cancelDelete.disabled = true;
  try {
    await deleteDraft(draftId, () => {
      const remaining = readNotes().filter((entry) => entry.id !== note.id);
      if (!remaining.length) {
        remaining.push(blankNote());
      }
      writeNotes(remaining);
    });
    deleteDialog.close();
    refreshNotes();
    forgetPosition(draftId);
    forgetAppearance(draftId);
    if (sync) {
      localStorage.removeItem(sync.pausedKey);
    }
  } catch (error) {
    deleteDialog.close();
    showError(error);
  } finally {
    confirmDelete.disabled = false;
    cancelDelete.disabled = false;
  }
}

deleteDialog.addEventListener("cancel", (event) => {
  if (confirmDelete.disabled) {
    event.preventDefault();
  }
});
deleteDialog.addEventListener("close", () => {
  pendingDelete = undefined;
  deleteTitle.textContent = "";
});
cancelDelete.addEventListener("click", () => deleteDialog.close());
confirmDelete.addEventListener("click", () => {
  if (pendingDelete) {
    void removeNote(pendingDelete);
  }
});

function showExportError(page: Page, error: unknown) {
  const { nodes } = page.markdown.current();
  const index = nodes.findIndex(
    (node, position) =>
      position < nodes.length - 1 && node.kind === "paragraph" && !node.children.length,
  );
  if (index < 0) {
    showError(error);
    return;
  }
  showError(
    "Markdown can’t keep this empty paragraph. Add text or remove it to export.",
  );
  const locate = document.createElement("button");
  locate.type = "button";
  locate.textContent = "Go to empty paragraph";
  locate.addEventListener("click", () => {
    status.hidden = true;
    status.replaceChildren();
    if (!source.hidden) {
      displayPage(page, false);
    } else {
      page.focus();
    }
    const paragraph = page.element.children[index];
    document.getSelection()?.collapse(paragraph, 0);
    paragraph.scrollIntoView({ block: "center" });
  });
  status.append(locate);
  status.scrollIntoView({ block: "nearest" });
}

function save() {
  if (!active) {
    return;
  }
  try {
    const file = new Blob([active.markdown.toMarkdown()], {
      type: "text/markdown;charset=utf-8",
    });
    download(file, filename(noteTitle(active.markdown.current().nodes)));
    status.hidden = true;
  } catch (error) {
    showExportError(active, error);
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
