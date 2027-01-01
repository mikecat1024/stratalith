import { local, ui } from "./language.js";
import { buttonById, elementById } from "./elements.js";
import type { Markdown } from "../../browser/src/index.js";

const importButton = buttonById("import-note");
const overlay = elementById("file-drop");
const fileLimit = 2 * 1024 * 1024;

export function previewImage(image: HTMLImageElement, url: string) {
  const placeholder = document.createElement("span");
  if (!/^https?:\/\//iu.test(url)) {
    placeholder.title = url;
    placeholder.textContent = image.alt || ui("Local image");
    placeholder.className = "local-image";
    return placeholder;
  }
  const host = new URL(url).host;
  const button = document.createElement("button");
  button.type = "button";
  button.textContent = [
    image.alt,
    local("Load image from " + host, host + " から画像を読み込む"),
  ]
    .filter(Boolean)
    .join(" · ");
  button.title = url;
  placeholder.append(button);
  image.setAttribute("referrerpolicy", "no-referrer");
  button.addEventListener("keydown", (event) => event.stopPropagation());
  button.addEventListener("click", (event) => {
    event.preventDefault();
    event.stopPropagation();
    button.disabled = true;
    button.textContent = ui("Loading image…");
    image.setAttribute("src", url);
  });
  image.addEventListener("load", () => placeholder.replaceChildren(image));
  image.addEventListener("error", () => {
    button.disabled = false;
    button.textContent = local(
      "Couldn’t load image. Retry " + host,
      host + " から再読み込み",
    );
  });
  return placeholder;
}

export function filename(title: string) {
  const clean = title
    .replace(/[/\\:*?"<>|\p{Cc}\p{Cf}]/gu, " ")
    .replace(/\s+/gu, " ")
    .trim()
    .replace(/\.md$/iu, "");
  const stem = Array.from(clean)
    .slice(0, 60)
    .join("")
    .replace(/^[. ]+|[. ]+$/gu, "");
  if (!stem) {
    return "document.md";
  }
  if (/^(?:con|prn|aux|nul|com\d|lpt\d)(?:\.|$)/iu.test(stem)) {
    return "_" + stem + ".md";
  }
  return stem + ".md";
}

export function download(file: Blob, name: string) {
  const url = URL.createObjectURL(file);
  const link = document.createElement("a");
  link.download = name;
  link.href = url;
  link.click();
  window.setTimeout(() => URL.revokeObjectURL(url), 1000);
}

export type NoteFile = { format: "markdown" | "source" | "text"; text: string };

export function noteFile(markdown: Markdown, fallback: () => string): NoteFile {
  try {
    return { format: "markdown", text: markdown.toMarkdown() };
  } catch {
    // The preview preserves unfinished paragraphs that a Markdown reader may merge.
    try {
      return { format: "source", text: markdown.toMarkdown({ preview: true }) };
    } catch {
      return { format: "text", text: fallback() };
    }
  }
}

export function downloadNote(title: string, file: NoteFile) {
  let name = filename(title);
  let type = "text/markdown;charset=utf-8";
  if (file.format === "text") {
    name = name.slice(0, -3) + ".txt";
    type = "text/plain;charset=utf-8";
  }
  download(new Blob([file.text], { type }), name);
}

async function readMarkdown(files: File[]) {
  const [file] = files;
  if (files.length !== 1 || !/\.(md|markdown)$/iu.test(file.name)) {
    throw new Error(ui("Choose one Markdown file (.md or .markdown)."));
  }
  if (file.size > fileLimit) {
    throw new Error(ui("Choose a Markdown file up to 2 MB."));
  }
  const bytes = await file.arrayBuffer();
  let source: string;
  try {
    source = new TextDecoder("utf-8", { fatal: true }).decode(bytes);
  } catch {
    throw new Error(ui("Save the file as UTF-8 and try again."));
  }
  if (source.includes("\0")) {
    throw new Error(ui("Choose a UTF-8 text file."));
  }
  if (!source.trim()) {
    throw new Error(ui("This file is empty. Choose a file with text."));
  }
  return source.replace(/\r\n?/gu, "\n");
}

function dropFiles(allowed: () => boolean, accept: (files: File[]) => void) {
  document.addEventListener(
    "dragover",
    (event) => {
      const data = event.dataTransfer;
      if (!data?.types.includes("Files")) {
        return;
      }
      event.preventDefault();
      overlay.hidden = !allowed();
      data.dropEffect = "none";
      if (!overlay.hidden) {
        data.dropEffect = "copy";
      }
    },
    true,
  );
  document.addEventListener(
    "dragleave",
    (event) => {
      if (!event.relatedTarget) {
        overlay.hidden = true;
      }
    },
    true,
  );
  window.addEventListener("blur", () => {
    overlay.hidden = true;
  });
  document.addEventListener(
    "drop",
    (event) => {
      overlay.hidden = true;
      const data = event.dataTransfer;
      if (!data?.types.includes("Files")) {
        return;
      }
      event.preventDefault();
      event.stopPropagation();
      if (allowed()) {
        accept(Array.from(data.files));
      }
    },
    true,
  );
}

export function setupImport(
  personal: boolean,
  available: () => boolean,
  open: (source: string) => Promise<void>,
  report: (message: string) => void,
) {
  const picker = elementById("file-input");
  if (!(picker instanceof HTMLInputElement)) {
    throw new Error("Missing file picker");
  }
  importButton.hidden = !personal;
  let reading = false;
  const refresh = () => {
    importButton.disabled = reading || !available();
  };
  const allowed = () =>
    personal && !reading && available() && !document.querySelector("dialog[open]");
  const accept = async (files: File[]) => {
    if (!allowed()) {
      return;
    }
    reading = true;
    refresh();
    try {
      const contents = await readMarkdown(files);
      if (!available() || document.querySelector("dialog[open]")) {
        throw new Error(ui("Finish the current action and import again."));
      }
      await open(contents);
    } catch (error) {
      if (error instanceof Error) {
        report(error.message);
      } else {
        report(String(error));
      }
    } finally {
      reading = false;
      refresh();
    }
  };
  dropFiles(allowed, (files) => {
    void accept(files);
  });
  if (!personal) {
    return undefined;
  }
  importButton.addEventListener("click", () => {
    if (allowed()) {
      picker.click();
    }
  });
  picker.addEventListener("change", () => {
    const files = Array.from(picker.files ?? []);
    picker.value = "";
    if (files.length) {
      void accept(files);
    }
  });
  document.addEventListener("keydown", (event) => {
    if (
      (event.ctrlKey || event.metaKey) &&
      !event.isComposing &&
      !event.shiftKey &&
      !event.altKey &&
      event.code === "KeyO" &&
      allowed()
    ) {
      event.preventDefault();
      if (!event.repeat) {
        picker.click();
      }
    }
  });
  return refresh;
}
