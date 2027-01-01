import { type PreviewItem } from "./archive-worker.js";
import { buttonById, elementById } from "./elements.js";
import { local, ui } from "./language.js";
import { searchTerm } from "./note-text.js";

type Choice = { item: PreviewItem; label: string; text: string };
const batch = 40;

function inputById(id: string) {
  const input = elementById(id);
  if (!(input instanceof HTMLInputElement)) {
    throw new Error("Expected an input for " + id);
  }
  return input;
}

function choice(item: PreviewItem): Choice {
  const label = (item.copyLabel ?? item.title).trim() || ui("Untitled");
  return { item, label, text: searchTerm(label + " " + item.excerpt) };
}

function select(selected: Set<Choice>, entry: Choice, checked: boolean) {
  if (checked) {
    selected.add(entry);
  } else {
    selected.delete(entry);
  }
}

function noteRow(entry: Choice, selected: Set<Choice>, update: () => void) {
  const row = document.createElement("li");
  const label = document.createElement("label");
  const checkbox = document.createElement("input");
  checkbox.type = "checkbox";
  checkbox.checked = selected.has(entry);
  checkbox.addEventListener("change", () => {
    select(selected, entry, checkbox.checked);
    update();
  });
  const text = document.createElement("span");
  text.dir = "auto";
  text.textContent = entry.label;
  if (entry.item.excerpt) {
    const summary = document.createElement("small");
    summary.dir = "auto";
    summary.textContent = entry.item.excerpt;
    text.append(summary);
  }
  label.append(checkbox, text);
  row.append(label);
  return row;
}

function selectionLabel(total: number, visible: number) {
  const hidden = total - visible;
  if (hidden) {
    return local(
      `${total} selected (${hidden} outside search)`,
      `計${total}件を選択（検索外${hidden}件）`,
    );
  }
  return local(`${total} selected`, `計${total}件を選択`);
}

function actionLabel(total: number) {
  if (total === 0) {
    return ui("Add notes");
  }
  if (total === 1) {
    return local("Add 1 note", "1件を追加");
  }
  return local(`Add ${total} notes`, `${total}件を追加`);
}

export function backupSelection() {
  const tools = elementById("backup-tools");
  const filter = inputById("backup-filter");
  const all = inputById("backup-all");
  const scope = elementById("backup-scope");
  const count = elementById("backup-selected");
  const add = buttonById("backup-add");
  const list = elementById("backup-items");
  const more = buttonById("backup-more");
  const empty = elementById("backup-empty");
  const selected = new Set<Choice>();
  let entries: Choice[] = [];
  let matches: Choice[] = [];

  // The master checkbox applies to every match, even beyond the current
  // batch. Keep individual choices across searches and restore in file order.
  const update = () => {
    const chosen = matches.filter((row) => selected.has(row)).length;
    all.disabled = matches.length === 0;
    all.indeterminate = chosen > 0 && chosen < matches.length;
    all.checked = chosen > 0 && chosen === matches.length;
    add.disabled = selected.size === 0;
    add.textContent = actionLabel(selected.size);
    count.textContent = selectionLabel(selected.size, chosen);
  };
  const append = () => {
    const start = list.childElementCount;
    const rows = matches
      .slice(start, start + batch)
      .map((row) => noteRow(row, selected, update));
    list.append(...rows);
    more.hidden = list.childElementCount >= matches.length;
    return rows[0];
  };
  const render = () => {
    const query = searchTerm(filter.value);
    matches = entries.filter((entry) => entry.text.includes(query));
    scope.textContent = ui("Select all");
    if (query) {
      scope.textContent = local(
        `Select matches (${matches.length})`,
        `検索結果${matches.length}件を選択`,
      );
    }
    list.replaceChildren();
    list.hidden = !matches.length;
    empty.hidden = !!matches.length;
    append();
    list.scrollTop = 0;
    update();
  };
  filter.addEventListener("input", render);
  filter.addEventListener("keydown", (event) => {
    if (event.key === "Escape" && filter.value && !event.isComposing) {
      event.preventDefault();
      filter.value = "";
      render();
    }
  });
  all.addEventListener("change", () => {
    for (const row of matches) {
      select(selected, row, all.checked);
    }
    for (const checkbox of list.querySelectorAll("input")) {
      checkbox.checked = all.checked;
    }
    update();
  });
  more.addEventListener("click", () => append()?.querySelector("input")?.focus());

  return {
    show(notes: PreviewItem[]) {
      entries = notes.map(choice);
      tools.hidden = entries.length === 1;
      if (tools.hidden) {
        const [entry] = entries;
        selected.add(entry);
        const row = document.createElement("li");
        row.textContent = entry.label;
        list.hidden = false;
        list.replaceChildren(row);
        add.disabled = false;
        add.textContent = ui("Add notes");
        return;
      }
      render();
    },
    clear() {
      selected.clear();
      entries = [];
      matches = [];
      filter.value = "";
      list.replaceChildren();
      empty.hidden = true;
      more.hidden = true;
      add.disabled = true;
    },
    selected() {
      return entries.filter((entry) => selected.has(entry)).map((entry) => entry.item);
    },
  };
}
