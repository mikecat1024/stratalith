import { issue, local, ui } from "./language.js";
import {
  type BlockReplacement,
  type Markdown,
  type MarkdownNode,
  versionNodes,
} from "../../browser/src/index.js";
import { type Change, blockChanges } from "./changes.js";
import type { NamedVersion, NamedVersions } from "./draft.js";
import { buttonById, elementById } from "./elements.js";
import { versionChanges, versionPreview } from "./history-view.js";
import { closeVersionDialog, openVersionDialog } from "./version-dialog.js";

export interface HistoryPage {
  markdown: Markdown;
  readonly shared: boolean;
  readonly versions?: NamedVersions;
  focus(): void;
  openCopy(version: Uint8Array, blocks: number): void;
  isCurrent(): Promise<boolean>;
  restore(change: BlockReplacement): Promise<boolean>;
}

interface Comparison {
  page: HistoryPage;
  operationCount: number;
  current: MarkdownNode[];
  version: Uint8Array;
  saved: MarkdownNode[];
  changes: Change[];
}

const modal = elementById("history-dialog");
const slider = elementById("history-range");
const picker = elementById("history-select");
if (
  !(modal instanceof HTMLDialogElement) ||
  !(slider instanceof HTMLInputElement) ||
  !(picker instanceof HTMLSelectElement)
) {
  throw new Error("Missing version controls");
}
const dialog = modal;
const range = slider;
const select = picker;
const timeline = elementById("history-timeline");
const timestamp = elementById("history-time");
const save = buttonById("history-save");
const remove = buttonById("history-remove");
const numberLabel = elementById("history-number");
const content = elementById("history-content");
const summary = elementById("history-summary");
const message = elementById("history-message");
const older = buttonById("history-older");
const newer = buttonById("history-newer");
const restore = buttonById("history-restore");
const copy = buttonById("history-copy");
const cancel = buttonById("history-cancel");
const previewButton = buttonById("history-preview");
const changesButton = buttonById("history-changes");

let review: Comparison | undefined;
let session: HistoryPage | undefined;
let named: NamedVersion[] = [];
let loading: NamedVersion | undefined;
let pending: number | undefined;
let preview = false;

function resetConfirmation() {
  copy.hidden = session?.shared ?? true;
  cancel.hidden = true;
  restore.textContent = ui("Restore version");
  message.textContent = ui("History on this device");
  if (session?.shared) {
    message.textContent = ui(
      "Named versions stay here. Restored edits are shared when sync is on.",
    );
  }
}

function invalidate(reason: string) {
  review = undefined;
  closeVersionDialog();
  select.disabled = true;
  remove.disabled = true;
  save.disabled = true;
  loading = undefined;
  window.clearTimeout(pending);
  pending = undefined;
  range.disabled = true;
  older.disabled = true;
  newer.disabled = true;
  restore.disabled = true;
  copy.disabled = true;
  changesButton.disabled = true;
  previewButton.disabled = true;
  content.replaceChildren();
  summary.textContent = ui("Comparison unavailable");
  resetConfirmation();
  message.textContent = reason;
}

// The editor keeps one empty title or paragraph for the caret in an empty note.
// Empty paragraphs within a longer document are part of the author's draft.
function writtenBlocks(nodes: MarkdownNode[]) {
  if (
    nodes.length === 1 &&
    (nodes[0].kind === "paragraph" ||
      (nodes[0].kind === "heading" && nodes[0].level === 1)) &&
    !nodes[0].children.length
  ) {
    return [];
  }
  return nodes;
}

function showChanges(comparison: Comparison) {
  const { changes, saved, current, page } = comparison;
  const before = writtenBlocks(saved);
  const after = writtenBlocks(current);
  save.disabled = !before.length && !after.length;
  copy.disabled = !before.length;
  const total = changes.length;
  summary.textContent = local(`${total} changes`, `変更${total}件`);
  if (total === 1) {
    summary.textContent = local("1 change", "変更1件");
  }
  previewButton.setAttribute("aria-pressed", String(preview));
  changesButton.setAttribute("aria-pressed", String(!preview));
  restore.disabled = total === 0;
  resetConfirmation();
  if (!comparison.operationCount) {
    content.replaceChildren();
    const empty = document.createElement("p");
    empty.className = "history-empty";
    empty.textContent = ui("Start writing to see earlier versions here.");
    content.append(empty);
  } else if (preview) {
    content.replaceChildren(versionPreview(page.markdown, saved));
  } else {
    content.replaceChildren(
      versionChanges(page.markdown, before, after, changes, (change) => {
        // Replace the empty block instead of inserting an extra blank line.
        let target = change.current;
        if (!after.length) {
          target = { start: 0, end: current.length };
        }
        void apply(comparison, { saved: change.saved, current: target });
      }),
    );
  }
  content.scrollTop = 0;
}

function display(comparison: Comparison, version: Uint8Array) {
  const saved = versionNodes(version);
  const changes = blockChanges(writtenBlocks(saved), writtenBlocks(comparison.current));
  review = { ...comparison, saved, version, changes };
  showChanges(review);
}

function compare(comparison: Comparison, index: number) {
  window.clearTimeout(pending);
  pending = undefined;
  try {
    display(comparison, comparison.page.markdown.version(index));
  } catch (error) {
    invalidate(issue(error));
  }
}

function navigate(index: number, defer = false) {
  const comparison = review;
  if (!comparison) {
    return;
  }
  const count = comparison.operationCount;
  range.valueAsNumber = Math.max(0, Math.min(count, index));
  const target = range.valueAsNumber;
  numberLabel.textContent = local(
    `Revision ${target} of ${count}`,
    `履歴 ${target} / ${count}`,
  );
  range.setAttribute("aria-valuetext", numberLabel.textContent);
  older.disabled = target === 0;
  newer.disabled = target === count;
  if (defer) {
    window.clearTimeout(pending);
    restore.disabled = true;
    copy.disabled = true;
    save.disabled = true;
    resetConfirmation();
    pending = window.setTimeout(() => compare(comparison, target), 80);
  } else {
    compare(comparison, target);
  }
}

function isActive(comparison: Comparison) {
  return !loading && !pending && review === comparison && dialog.open;
}

async function apply(comparison: Comparison, change: Change) {
  if (!isActive(comparison)) {
    return;
  }
  const { page, version, operationCount } = comparison;
  try {
    const current = await page.isCurrent();
    if (!isActive(comparison)) {
      return;
    }
    if (!current) {
      invalidate(ui("Another tab changed this note. Reload before restoring."));
      return;
    }
    dialog.close();
    if (!(await page.restore({ version, operationCount, ...change }))) {
      throw new Error(
        ui("Could not restore this version. Reopen history and try again."),
      );
    }
  } catch (error) {
    if (dialog.open) {
      invalidate(issue(error));
    } else {
      const status = elementById("status");
      status.textContent = issue(error);
      status.hidden = false;
    }
  }
}

function switchMode(showPreview: boolean) {
  if (review && isActive(review)) {
    preview = showPreview;
    showChanges(review);
  }
}

function renderNames(selected = "") {
  const group = document.createElement("optgroup");
  group.label = ui("Named versions");
  const occurrences = new Map<string, number>();
  for (const item of named) {
    const count = (occurrences.get(item.name) ?? 0) + 1;
    occurrences.set(item.name, count);
    let label = item.name;
    if (count > 1) {
      label += ` (${count})`;
    }
    group.append(new Option(label, item.id));
  }
  select.replaceChildren(new Option(ui("Edit history"), ""), group);
  select.value = selected;
  select.hidden = named.length === 0;
}

async function loadNames(versions: NamedVersions) {
  const initial = named;
  try {
    const records = await versions.list();
    if (initial === named && review && dialog.open) {
      named = records;
      renderNames();
    }
  } catch (error) {
    if (initial === named && review && dialog.open) {
      message.textContent = issue(error);
    }
  }
}

function selectedVersion() {
  return named.find((item) => item.id === select.value);
}

async function chooseVersion(version?: NamedVersion) {
  const comparison = review;
  if (!comparison) {
    return;
  }
  loading = version;
  remove.disabled = !!version;
  timeline.hidden = !!version;
  remove.hidden = !version;
  timestamp.hidden = !version;
  if (!version) {
    navigate(range.valueAsNumber);
    return;
  }
  window.clearTimeout(pending);
  pending = undefined;
  timestamp.textContent = new Date(version.created).toLocaleString(
    document.documentElement.lang,
    {
      dateStyle: "medium",
      timeStyle: "short",
    },
  );
  resetConfirmation();
  restore.disabled = true;
  copy.disabled = true;
  save.disabled = true;
  summary.textContent = ui("Loading…");
  content.replaceChildren();
  try {
    const tree = await version.content.arrayBuffer();
    if (loading === version && review === comparison && dialog.open) {
      loading = undefined;
      remove.disabled = false;
      display(comparison, new Uint8Array(tree));
    }
  } catch (error) {
    if (loading === version || (review === comparison && select.value === version.id)) {
      invalidate(issue(error));
    }
  }
}

select.addEventListener("change", () => void chooseVersion(selectedVersion()));
save.addEventListener("click", () => {
  const comparison = review;
  if (!comparison || !isActive(comparison) || !comparison.page.versions) {
    return;
  }
  let earlier;
  if (!select.value && range.valueAsNumber < comparison.operationCount) {
    earlier = { index: range.valueAsNumber, content: comparison.version };
  }
  openVersionDialog({
    mode: "add",
    versions: comparison.page.versions,
    current: () => comparison.page.markdown.version(),
    earlier,
    saved(version) {
      if (!version || !isActive(comparison)) {
        return;
      }
      named = [version, ...named];
      renderNames(version.id);
      void chooseVersion(version);
      select.focus();
    },
  });
});
remove.addEventListener("click", () => {
  const comparison = review;
  const selected = selectedVersion();
  if (!comparison || !selected || !isActive(comparison) || !comparison.page.versions) {
    return;
  }
  openVersionDialog({
    mode: "remove",
    selected,
    versions: comparison.page.versions,
    saved() {
      if (!isActive(comparison)) {
        return;
      }
      named = named.filter((item) => item !== selected);
      renderNames();
      void chooseVersion();
      range.focus();
    },
  });
});

export function openHistory(page: HistoryPage, title: string) {
  session = page;
  named = [];
  select.replaceChildren();
  select.disabled = false;
  select.hidden = true;
  save.hidden = !page.versions;
  remove.hidden = true;
  remove.disabled = false;
  timeline.hidden = false;
  timestamp.hidden = true;
  loading = undefined;
  const operationCount = page.markdown.captureDraft.count();
  const current = page.markdown.current().nodes;
  review = {
    page,
    operationCount,
    current,
    saved: current,
    version: new Uint8Array(),
    changes: [],
  };
  elementById("history-note").textContent = title;
  preview = false;
  range.max = String(operationCount);
  range.disabled = !operationCount;
  changesButton.disabled = false;
  previewButton.disabled = false;
  let first = operationCount;
  if (first > 1) {
    first--;
  }
  navigate(first);
  dialog.showModal();
  if (page.versions) {
    void loadNames(page.versions);
  }
}

export function historyChanged(page: HistoryPage) {
  if (dialog.open && review?.page === page) {
    invalidate(
      ui(
        "The note changed while you were viewing it. Reopen history to compare again.",
      ),
    );
  }
}

export function closeHistory(page: HistoryPage) {
  if (session === page) {
    closeVersionDialog();
    dialog.close();
  }
}

function dismiss(event: Event) {
  event.preventDefault();
  const page = session;
  dialog.close();
  page?.focus();
}

dialog.addEventListener("cancel", dismiss);
elementById("history-close").addEventListener("click", dismiss);
dialog.addEventListener("close", () => {
  if (dialog.open) {
    return;
  }
  window.clearTimeout(pending);
  pending = undefined;
  session = undefined;
  named = [];
  loading = undefined;
  review = undefined;
  select.replaceChildren();
  content.replaceChildren();
});
range.addEventListener("input", () => navigate(range.valueAsNumber, true));
range.addEventListener("change", () => navigate(range.valueAsNumber));
older.addEventListener("click", () => navigate(range.valueAsNumber - 1));
newer.addEventListener("click", () => navigate(range.valueAsNumber + 1));
previewButton.addEventListener("click", () => switchMode(true));
changesButton.addEventListener("click", () => switchMode(false));
cancel.addEventListener("click", () => {
  resetConfirmation();
  restore.focus();
});
copy.addEventListener("click", () => {
  const comparison = review;
  if (comparison && isActive(comparison) && !comparison.page.shared && !copy.disabled) {
    dialog.close();
    comparison.page.openCopy(comparison.version, comparison.saved.length);
  }
});
restore.addEventListener("click", () => {
  if (!review || restore.disabled) {
    return;
  }
  if (cancel.hidden) {
    cancel.hidden = false;
    copy.hidden = true;
    restore.textContent = ui("Confirm restore");
    message.textContent = ui(
      "Replace the entire note with this version? You can undo this edit.",
    );
    if (review.page.shared) {
      message.textContent = ui(
        "Replace the shared note for everyone when it syncs? You can undo this edit.",
      );
    }
    cancel.focus();
    return;
  }
  void apply(review, {
    saved: { start: 0, end: review.saved.length },
    current: { start: 0, end: review.current.length },
  });
});
