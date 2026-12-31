import {
  type BlockReplacement,
  type Markdown,
  type MarkdownNode,
  versionNodes,
} from "../../browser/src/index.js";
import { type Change, blockChanges } from "./changes.js";
import { buttonById, elementById } from "./elements.js";
import { versionChanges, versionPreview } from "./history-view.js";

export interface HistoryPage {
  markdown: Markdown;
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
if (!(modal instanceof HTMLDialogElement) || !(slider instanceof HTMLInputElement)) {
  throw new Error("Missing version controls");
}
const dialog = modal;
const range = slider;
const numberLabel = elementById("history-number");
const content = elementById("history-content");
const summary = elementById("history-summary");
const message = elementById("history-message");
const older = buttonById("history-older");
const newer = buttonById("history-newer");
const restore = buttonById("history-restore");
const cancel = buttonById("history-cancel");
const previewButton = buttonById("history-preview");
const changesButton = buttonById("history-changes");

let review: Comparison | undefined;
let pending: number | undefined;
let preview = false;

function resetConfirmation() {
  cancel.hidden = true;
  restore.textContent = "Restore version";
  message.textContent = "History on this device";
}

function invalidate(reason: string) {
  review = undefined;
  window.clearTimeout(pending);
  pending = undefined;
  range.disabled = true;
  older.disabled = true;
  newer.disabled = true;
  restore.disabled = true;
  changesButton.disabled = true;
  previewButton.disabled = true;
  content.replaceChildren();
  summary.textContent = "Comparison unavailable";
  resetConfirmation();
  message.textContent = reason;
}

function showChanges(comparison: Comparison) {
  const { changes, saved, current, page } = comparison;
  const total = changes.length;
  summary.textContent = `${total} changes`;
  if (total === 1) {
    summary.textContent = "1 change";
  }
  previewButton.setAttribute("aria-pressed", String(preview));
  changesButton.setAttribute("aria-pressed", String(!preview));
  restore.disabled = total === 0;
  resetConfirmation();
  if (!comparison.operationCount) {
    content.replaceChildren();
    const empty = document.createElement("p");
    empty.className = "history-empty";
    empty.textContent = "Start writing to see earlier versions here.";
    content.append(empty);
  } else if (preview) {
    content.replaceChildren(versionPreview(page.markdown, saved));
  } else {
    content.replaceChildren(
      versionChanges(page.markdown, saved, current, changes, (change) => {
        void apply(comparison, change);
      }),
    );
  }
  content.scrollTop = 0;
}

function compare(comparison: Comparison, index: number) {
  window.clearTimeout(pending);
  pending = undefined;
  try {
    const version = comparison.page.markdown.version(index);
    const saved = versionNodes(version);
    const changes = blockChanges(saved, comparison.current);
    review = { ...comparison, saved, version, changes };
    showChanges(review);
  } catch (error) {
    invalidate(String(error));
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
  numberLabel.textContent = `Revision ${target} of ${count}`;
  range.setAttribute("aria-valuetext", numberLabel.textContent);
  older.disabled = target === 0;
  newer.disabled = target === count;
  if (defer) {
    window.clearTimeout(pending);
    restore.disabled = true;
    resetConfirmation();
    pending = window.setTimeout(() => compare(comparison, target), 80);
  } else {
    compare(comparison, target);
  }
}

function isActive(comparison: Comparison) {
  return !pending && review === comparison && dialog.open;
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
      invalidate("Another tab changed this note. Reload before restoring.");
      return;
    }
    dialog.close();
    if (!(await page.restore({ version, operationCount, ...change }))) {
      throw new Error("Could not restore this version. Reopen history and try again.");
    }
  } catch (error) {
    if (dialog.open) {
      invalidate(String(error));
    } else {
      const status = elementById("status");
      status.textContent = String(error);
      status.hidden = false;
    }
  }
}

function switchMode(showPreview: boolean) {
  if (review && !pending) {
    preview = showPreview;
    showChanges(review);
  }
}

export function openHistory(page: HistoryPage, title: string) {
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
}

export function historyChanged(page: HistoryPage) {
  if (dialog.open && review?.page === page) {
    invalidate(
      "The note changed while you were viewing it. Reopen history to compare again.",
    );
  }
}

export function closeHistory(page: HistoryPage) {
  if (review?.page === page) {
    dialog.close();
  }
}

dialog.addEventListener("close", () => {
  if (dialog.open) {
    return;
  }
  window.clearTimeout(pending);
  pending = undefined;
  review = undefined;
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
restore.addEventListener("click", () => {
  if (!review || restore.disabled) {
    return;
  }
  if (cancel.hidden) {
    cancel.hidden = false;
    restore.textContent = "Confirm restore";
    message.textContent =
      "Replace the entire note with this version? You can undo this edit.";
    cancel.focus();
    return;
  }
  void apply(review, {
    saved: { start: 0, end: review.saved.length },
    current: { start: 0, end: review.current.length },
  });
});
