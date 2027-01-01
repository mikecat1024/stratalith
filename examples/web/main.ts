import { controlLabel, issue, local, setLanguage, ui } from "./language.js";
import { chooseWorkspace } from "./shared-demo.js";
import { locateNote, original } from "./workspace.js";
import { type Note, blankNote, createCatalog, noteLabel } from "./catalog.js";
import { setupTrash } from "./trash.js";
import { bindSearch, revealResult } from "./search.js";
import { setupBackup } from "./backup.js";
import { setupRecovery } from "./recovery.js";
import { cloudPanel } from "./cloud.js";
import { type CloudAccount, connectCloud } from "./cloud-relay.js";
import { setupCompletion } from "./completion.js";
import { setupFormatting } from "./formatting.js";
import { setupNoteLinks } from "./note-links.js";
import { noteRow, revealNote } from "./note-rows.js";
import { setupOffline } from "./offline.js";
import {
  forgetAppearance,
  noteActions,
  pageAppearance,
  writingTools,
} from "./appearance.js";
import { buttonById, elementById } from "./elements.js";
import {
  type NoteFile,
  downloadNote,
  noteFile,
  previewImage,
  setupImport,
} from "./files.js";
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

const sample = local(
  `# Field notes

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
- Pack a camera`,
  `# 海辺の散歩

> 今日は少し遠回りして帰ろう。

次は、**小さな港**に寄ってみる。

| 場所 | 楽しみ |
| --- | --- |
| 海岸 | 朝の散歩 |
| 港 | とれたての魚で昼ごはん |

:::note
出かける前に[[潮見表]]を確認する。
:::

- 海沿いを歩く
  - 岬の灯台まで足を延ばす
- カメラを忘れずに`,
);

setLanguage(
  () =>
    !opening &&
    !recovery.hasRemoved() &&
    [...pages.values()].every(
      (page) => !page.status.startsWith("Autosave") && page.status !== "Saving…",
    ),
);

const template = elementById("editor");
const source = elementById("source");
const status = elementById("status");
const saveButton = buttonById("save");
const historyButton = buttonById("history-open");
const newButton = buttonById("new-note");
const quickNote = buttonById("quick-note");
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
const markdownButton = buttonById("markdown");
const draftStatus = elementById("draft-status");
const cloud = document.documentElement.hasAttribute("data-cloud");
const workspaceUrl = new URL(location.href);
if (cloud) {
  workspaceUrl.searchParams.delete("relay");
}
const workspace = await chooseWorkspace(workspaceUrl);
const { catalogKey } = workspace;
const syncButton = buttonById("sync");
syncButton.hidden = workspace.kind === "local";

type NoteContent =
  | { version: Uint8Array; blocks: number }
  | { markdown: string; linkedTitle?: string };
type Page = HistoryPage & {
  element: HTMLElement;
  toggleFormat: ReturnType<typeof attachEditor>["toggleFormat"];
  prepareLink: ReturnType<typeof attachEditor>["prepareLink"];
  appearance(): void;
  resume(): void;
  retrySave(): void;
  canReuse(): Promise<boolean>;
  status: string;
  error: string;
  remember: () => void;
  dispose: () => void;
  disconnect?: () => void;
  toggleSync: () => void;
  toggleCloud: (account: CloudAccount, id: string) => void;
};

function originalNote(): Note {
  if (workspace.kind === "demo") {
    return { id: original, title: "" };
  }
  return { id: original, title: local("Field notes", "海辺の散歩") };
}

const catalog = createCatalog(catalogKey, originalNote, showError);
const { writeNotes } = catalog;
function readNotes() {
  return catalog.list().notes;
}

function showError(error: unknown) {
  status.textContent = issue(error);
  status.hidden = false;
}

function showOpenError(error: unknown) {
  if (active || workspace.kind !== "local") {
    showError(error);
    return;
  }

  const title = document.createElement("span");
  title.className = "startup-title";
  title.setAttribute("role", "heading");
  title.setAttribute("aria-level", "1");
  title.textContent = local("The editor couldn’t open", "エディタを開けませんでした");
  const detail = document.createElement("span");
  detail.textContent = local(
    "Check your connection and reload the editor. Before clearing site data, back up the notes saved in this browser.",
    "接続を確認して再読み込みしてください。サイトデータを消すと、このブラウザに保存したノートも消えます。",
  );

  const reload = document.createElement("button");
  reload.type = "button";
  reload.textContent = local("Reload editor", "再読み込み");
  reload.addEventListener("click", () => {
    if (!active && !opening) {
      location.reload();
    }
  });

  const backup = document.createElement("button");
  backup.type = "button";
  backup.textContent = ui("Storage & backups");
  backup.addEventListener("click", () => buttonById("device").click());
  status.replaceChildren(title, detail, reload, backup);
  status.hidden = false;
}

let notes = readNotes();
const last = lastNote(catalogKey);
const firstNote = notes.find(({ id }) => id === last) ?? notes[0];
const pages = new Map<string, Page>();
let active: Page | undefined;
let opening = false;
let selected = firstNote.id;
let pendingDelete: Note | undefined;
const recovery = setupRecovery({
  current() {
    if (active) {
      return selected;
    }
    return undefined;
  },
  open(id) {
    const note = notes.find((entry) => entry.id === id);
    if (note) {
      void selectNote(note);
    }
  },
  retry() {
    active?.retrySave();
    resumeWriting();
  },
  async keep(snapshot) {
    const note = blankNote();
    await openNote(note, false, snapshot);
    return selected === note.id;
  },
  download: () => save("recovery"),
  resume: resumeWriting,
});

setupFormatting(() => {
  if (!opening && source.hidden) {
    return active;
  }
  return undefined;
});

function storeNote(note: Note, create = false) {
  try {
    const saved = new Map(readNotes().map((entry) => [entry.id, entry]));
    // A delayed autosave must not bring back a note deleted in another tab.
    if (!create && !saved.has(note.id)) {
      return false;
    }
    const current = saved.get(note.id);
    if (current && !create) {
      current.title = note.title;
      delete current.copyLabel;
    } else {
      saved.set(note.id, note);
    }
    const entries = [...saved.values()];
    writeNotes(entries);
    notes = entries;
    return true;
  } catch (error) {
    if (!create) {
      showError(error);
    }
    return false;
  }
}

function copyName(entries: Note[], title: string) {
  const labels = new Set(entries.map(noteLabel));
  const base = title || ui("Untitled");
  let copyLabel = local(`Copy of ${base}`, `${base}のコピー`);
  for (let index = 2; labels.has(copyLabel); index++) {
    copyLabel = local(`Copy ${index} of ${base}`, `${base}のコピー ${index}`);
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
  if (open && !search.value) {
    revealNote(selected);
  }
}

setSidebar(!compact.matches);
function resumeWriting() {
  if (active && source.hidden && !workspaceElement.inert) {
    active.resume();
  }
}
writingTools(search, () => setSidebar(true), resumeWriting);
noteActions(compact);
setupCompletion(resumeWriting);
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
    if (event.target === search) {
      if (search.value) {
        return;
      }
      if (compact.matches) {
        setSidebar(false);
      }
      if (active && source.hidden) {
        active.resume();
      } else {
        toggle.focus();
      }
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

// Give notes without a top-level heading a navigable title outside the editable text.
function titleHeading(enabled: boolean) {
  if (titleLabel.hasAttribute("role") === enabled) {
    return;
  }
  if (enabled) {
    titleLabel.setAttribute("role", "heading");
    titleLabel.setAttribute("aria-level", "1");
  } else {
    titleLabel.removeAttribute("role");
    titleLabel.removeAttribute("aria-level");
  }
}

function displayPage(page: Page, showSource: boolean) {
  page.element.toggleAttribute("hidden", showSource);
  source.hidden = !showSource;
  titleHeading(showSource || !page.element.querySelector("h1"));
  page.appearance();
  markdownButton.setAttribute("aria-pressed", String(showSource));
  if (showSource) {
    markdownButton.title = ui("Back to visual editor");
    updateSource(page);
    window.scrollTo(0, 0);
  } else {
    markdownButton.title = ui("Markdown source");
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

const filterNotes = bindSearch(search);
const refreshLinks = setupNoteLinks({
  notebook: catalog,
  canCreate: workspace.kind === "local",
  current() {
    if (opening || !active) {
      return undefined;
    }
    return selected;
  },
  async navigate(note, linkedTitle) {
    if (!linkedTitle) {
      search.value = "";
      await openNote(note, false);
      return;
    }
    // A note title is literal user text, even if it resembles a link or an image.
    const markdown = "# " + linkedTitle.replaceAll(/[!-/:-@\x5b-\x60{-~]/gu, "\\$&");
    await openNote(note, false, { markdown, linkedTitle });
  },
  resume: resumeWriting,
});

async function selectNote(note: Note, block?: string) {
  if (opening) {
    return;
  }
  if (search.value) {
    search.value = "";
    filterNotes();
  }
  if (block === undefined) {
    await openNote(note);
    return;
  }
  if (active && selected === note.id && !source.hidden) {
    displayPage(active, false);
  }
  await openNote(note, false);
  if (active && selected === note.id) {
    revealResult(active.element, Number(block));
  }
}

function changePin(id: string, enabled: boolean) {
  if (opening) {
    return;
  }
  const warning = elementById("pin-error");
  warning.hidden = true;
  try {
    notes = catalog.pin(id, enabled);
  } catch {
    warning.hidden = false;
    return;
  }
  renderNotes();
  if (search.value) {
    search.focus({ preventScroll: true });
    return;
  }
  revealNote(id, true);
}

function askToDelete(note: Note) {
  if (!opening) {
    pendingDelete = note;
    deleteTitle.textContent = noteLabel(note);
    deleteDialog.showModal();
  }
}

function renderNotes() {
  refreshLinks(notes, selected);
  const ordered = [
    ...notes.filter((note) => note.pinned),
    ...notes.filter((note) => !note.pinned),
  ];
  const actions = {
    select: (note: Note, block?: string) => void selectNote(note, block),
    remove: askToDelete,
    pin: changePin,
  };
  list.replaceChildren(
    ...ordered.map((note) =>
      noteRow(note, locateNote(workspace, note.id).draftId, selected, actions),
    ),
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
        throw new Error(ui("This Markdown could not be read."));
      }
      if (copy.linkedTitle) {
        const state = markdown.current();
        if (
          noteTitle(state.nodes) !== copy.linkedTitle ||
          !markdown.edit(EditCommand.Enter, state.selection)
        ) {
          throw new Error(
            local(
              "Could not create the linked note.",
              "リンク先のノートを作成できませんでした。",
            ),
          );
        }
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
        throw new Error(ui("Could not copy this version."));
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
  draftStatus.textContent = ui(message);
  draftStatus.removeAttribute("data-state");
  if (message === "Saved locally") {
    draftStatus.dataset.state = "saved";
  } else if (message.startsWith("Autosave")) {
    draftStatus.dataset.state = "error";
    draftStatus.textContent = local("Not saved", "未保存");
  }
}

function showSampleCover(note: Note) {
  return (
    workspace.kind === "local" &&
    note.id === original &&
    ["Field notes", "海辺の散歩"].includes(note.title)
  );
}

async function createPage(note: Note, copy?: NoteContent) {
  const element = template.cloneNode(false);
  if (!(element instanceof HTMLElement)) {
    throw new Error("Invalid editor template");
  }
  let draft: Awaited<ReturnType<typeof openDraft>> | undefined;
  let mountedForWriting = false;
  let latest = 0;
  let connection = "";
  let storage = "";
  const renderStatus = () => {
    page.status = storage;
    if (
      connection &&
      (storage === "Saved locally" || storage === "Ready to write" || !storage)
    ) {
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
    recovery.saving(note.id);
    setStatus("Saving…");
    try {
      await stored.save(snapshot, page.markdown.mergeDraft);
      if (change === latest) {
        recovery.clear(note.id);
        updateTitle(note.id, nodes);
        setStatus("Saved locally");
      }
    } catch (error) {
      if (change === latest) {
        if (error instanceof DOMException && error.name === "QuotaExceededError") {
          recovery.problem(note.id, "full", true);
        } else {
          recovery.problem(note.id, "failed", true);
        }
        setStatus("Autosave failed");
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
    if (page === active) {
      if (source.hidden) {
        titleHeading(!heading(nodes));
      } else {
        updateSource(page);
      }
    }
    if (draft) {
      void autosave(draft, snapshot, nodes);
    } else if (mountedForWriting) {
      // Never replace the catalog title if the original draft could not be read.
      recovery.problem(note.id, "unavailable", true);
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
    resume() {
      mounted.focus();
    },
    retrySave() {
      if (draft && page === active && page.status === "Autosave failed") {
        void autosave(draft, markdown.captureDraft, markdown.current().nodes);
      }
    },
    toggleFormat(style) {
      return mounted.toggleFormat(style);
    },
    prepareLink(label) {
      return mounted.prepareLink(label);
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
    async canReuse() {
      return !canRelease(page) || !draft || (await draft.isCurrent());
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
      recovery.clear(note.id);
      latest++;
      page.disconnect?.();
      mounted.destroy();
      draft?.close();
      draft = undefined;
    },
    toggleCloud(account, id) {
      if (page.disconnect) {
        page.disconnect();
        page.disconnect = undefined;
        setConnection("");
        return;
      }
      page.disconnect = connectCloud(
        account,
        id,
        mounted.sharing,
        () => noteTitle(markdown.current().nodes),
        setConnection,
      );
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
    recovery.problem(note.id, "unavailable", false);
    setStatus("Autosave unavailable");
  }
  const mounted = attachEditor(
    element,
    page.markdown,
    (error) => {
      page.error = issue(error);
      if (page === active) {
        showError(error);
      }
    },
    {
      renderExtension: renderExtensions(markdown.preview),
      renderInline,
      renderImage: previewImage,
      controlLabel,
    },
  );
  mountedForWriting = true;
  if (sync && !localStorage.getItem(sync.pausedKey)) {
    page.toggleSync();
  }
  return page;
}

function renderSyncButton() {
  syncButton.disabled = !active;
  syncButton.textContent = ui("Resume sync");
  if (active?.disconnect) {
    syncButton.textContent = ui("Pause sync");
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

let refreshPending = false;
function setOpening(waiting: boolean) {
  opening = waiting;
  newButton.disabled = waiting || !active;
  quickNote.disabled = waiting || !active;
  markdownButton.disabled = waiting || !active;
  historyButton.disabled = waiting || !active;
  list.inert = waiting;
  if (workspace.kind === "local") {
    buttonById("device").disabled = waiting;
    buttonById("trash-open").disabled = waiting;
  }
  refreshImport?.();
}

function finishOpening() {
  setOpening(false);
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

function canRelease(page: Page) {
  return (
    !page.shared &&
    (page.status === "Saved locally" || page.status === "Ready to write")
  );
}

function trimRecentPages() {
  // A mounted page retains its own Wasm instance, rendered tree and undo data.
  // Keep the editor and the two most recent notes available for quick switching.
  for (const [id, page] of pages) {
    if (pages.size <= 3) {
      break;
    }
    if (page !== active && canRelease(page)) {
      pages.delete(id);
      page.dispose();
    }
  }
}

async function preparePage(note: Note, copy?: NoteContent) {
  const existing = pages.get(note.id);
  if (existing) {
    const reuse = await existing.canReuse();
    pages.delete(note.id);
    if (reuse) {
      pages.set(note.id, existing);
      return existing;
    }
    existing.dispose();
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
    revealNote(note.id);
    returnToEditor(active);
    return;
  }
  setOpening(true);
  try {
    const page = await preparePage(note, copy);
    rememberActive();
    (active?.element ?? template).replaceWith(page.element);
    active = page;
    trimRecentPages();
    renderSyncButton();
    selected = note.id;
    rememberNote(catalogKey, note.id);
    displayPage(page, showSource);
    showDraftStatus(page.status);
    recovery.render();
    status.hidden = !page.error;
    status.textContent = page.error;
    renderNotes();
    revealNote(note.id);
    saveButton.disabled = false;
  } catch (error) {
    if (isImport(copy)) {
      throw error;
    }
    showOpenError(error);
  } finally {
    finishOpening();
  }
}

function reopen(note: Note) {
  search.value = "";
  refreshNotes();
  void openNote(note, false);
}

function setupLocalNotebook() {
  if (workspace.kind !== "local") {
    return undefined;
  }
  setupBackup(
    catalog,
    () => !opening && !recovery.hasRemoved() && [...pages.values()].every(canRelease),
    reopen,
  );
  return setupTrash(catalog, () => !opening, reopen);
}
const trash = setupLocalNotebook();

const refreshImport = setupImport(
  workspace.kind === "local",
  () => !opening && !!active,
  (markdown) => openNote(blankNote(), false, { markdown }),
  (message) => {
    elementById("import-error").textContent = ui(message);
    const failure = elementById("import-dialog");
    if (failure instanceof HTMLDialogElement) {
      failure.showModal();
    }
  },
);

function createNote() {
  const note = blankNote();
  const warning = elementById("create-error");
  warning.hidden = storeNote(note, true);
  if (!warning.hidden) {
    setSidebar(true);
    newButton.focus();
    return;
  }
  search.value = "";
  renderNotes();
  void openNote(note, false);
}
newButton.addEventListener("click", createNote);
quickNote.addEventListener("click", createNote);

function refreshNotes() {
  if (opening) {
    refreshPending = true;
    return;
  }
  refreshPending = false;
  trash?.render();
  const index = notes.findIndex(({ id }) => id === selected);
  notes = readNotes();
  const present = new Set(notes.map(({ id }) => id));
  if (pendingDelete && !present.has(pendingDelete.id)) {
    deleteDialog.close();
  }
  for (const [id, page] of pages) {
    if (!present.has(id)) {
      recovery.preserve(
        id,
        page,
        () => noteTitle(page.markdown.current().nodes) || ui("Untitled"),
      );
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
    if (sync) {
      await deleteDraft(draftId, () => catalog.remove(note.id, false));
      forgetAppearance(draftId);
      localStorage.removeItem(sync.pausedKey);
    } else {
      const entry = catalog.remove(note.id, true);
      if (entry) {
        trash?.notify(entry);
      }
    }
    deleteDialog.close();
    refreshNotes();
    forgetPosition(draftId);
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

function locateEmptyParagraph(page: Page, index: number) {
  const locate = document.createElement("button");
  locate.type = "button";
  locate.textContent = ui("Go to empty paragraph");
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
}

function exportMessage(file: NoteFile, empty: boolean) {
  if (file.format === "text") {
    return local(
      "Only a plain text copy is available. Check the file before closing this tab.",
      "プレーンテキストでのみ書き出せます。タブを閉じる前にファイルの内容をご確認ください。",
    );
  }
  if (empty) {
    return local(
      "The Markdown file keeps the blank lines. Readers may collapse empty paragraphs.",
      "ファイルに空行を残します。開き直すと、空の段落が省かれることがあります。",
    );
  }
  return local(
    "Some formatting may change when you reopen this Markdown.",
    "Markdownを開き直すと、書式の一部が変わる場合があります。",
  );
}

function exportOptions(page: Page, file: NoteFile, title: string, recovering: boolean) {
  const { nodes } = page.markdown.current();
  const index = nodes.findIndex(
    (node, position) =>
      position < nodes.length - 1 && node.kind === "paragraph" && !node.children.length,
  );
  showError(exportMessage(file, index >= 0));
  const action = document.createElement("button");
  action.type = "button";
  action.textContent = local("Export as shown", "そのまま書き出す");
  if (file.format === "text") {
    action.textContent = local("Download text", "テキストで書き出す");
  }
  if (recovering) {
    action.textContent = local("Dismiss", "閉じる");
  }
  action.addEventListener("click", () => {
    if (page !== active || !action.isConnected) {
      return;
    }
    if (!recovering) {
      downloadNote(title, file);
    }
    status.hidden = true;
    status.replaceChildren();
    resumeWriting();
  });
  status.append(action);
  if (index >= 0) {
    locateEmptyParagraph(page, index);
  }
  status.scrollIntoView({ block: "nearest" });
}

function save(mode: "normal" | "recovery" = "normal") {
  const page = active;
  if (!page) {
    return;
  }
  try {
    const file = noteFile(page.markdown, () => page.element.innerText);
    const title = noteTitle(page.markdown.current().nodes);
    if (mode === "recovery" || file.format === "markdown") {
      downloadNote(title, file);
    }
    if (file.format !== "markdown") {
      exportOptions(page, file, title, mode === "recovery");
    } else {
      status.hidden = true;
      status.replaceChildren();
    }
  } catch (error) {
    showError(error);
  }
}
saveButton.addEventListener("click", () => save());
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
if (cloud) {
  elementById("delete-description").textContent = local(
    "Move the local copy to Trash. Any synced copy stays on the server.",
    "この端末のノートをゴミ箱に移します。同期済みのコピーはサーバーに残ります。",
  );
  cloudPanel(
    () => ({ id: selected, connected: !!active?.disconnect }),
    async (id) => {
      const saved = catalog.list();
      let note = saved.notes.find((entry) => entry.id === id);
      if (!note) {
        if (saved.trash.some((entry) => entry.note.id === id)) {
          throw new Error(
            local(
              "Restore this note from Trash first.",
              "先にゴミ箱からノートを復元してください。",
            ),
          );
        }
        note = { id, title: "" };
        if (!storeNote(note, true)) {
          throw new Error(ui("Could not read the note list in this browser."));
        }
      }
      await openNote(note, false);
    },
    (account, id) => active?.toggleCloud(account, id),
  );
} else if (workspace.kind === "local" && active) {
  setupOffline();
}
