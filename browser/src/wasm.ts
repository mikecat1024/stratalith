// Keep the tag order and field layout in sync with stratalith-document/src/binary.rs.
const kinds = [
  "paragraph",
  "quote",
  "bullet",
  "ordered",
  "item",
  "rule",
  "htmlBlock",
  "heading",
  "codeBlock",
  "text",
  "code",
  "softBreak",
  "hardBreak",
  "htmlInline",
  "strong",
  "emphasis",
  "link",
  "image",
  "extensionBlock",
  "extensionInline",
] as const;

type Kind = (typeof kinds)[number];

export type MarkdownNode = { children: MarkdownNode[] } & (
  | {
      kind:
        | "paragraph"
        | "quote"
        | "item"
        | "rule"
        | "softBreak"
        | "hardBreak"
        | "strong"
        | "emphasis";
    }
  | { kind: "bullet"; tight: boolean }
  | { kind: "ordered"; tight: boolean; start: number }
  | { kind: "heading"; level: number }
  | { kind: "codeBlock"; language: string | null; value: string }
  | { kind: "htmlBlock" | "htmlInline" | "text" | "code"; value: string }
  | { kind: "link" | "image"; url: string; title: string | null }
  | { kind: "extensionInline"; id: string; data: string }
  | { kind: "extensionBlock"; id: string; data: string }
);

const absent = 0xffffffff;
const encoder = new TextEncoder();
const decoder = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });
const graphemes = new Intl.Segmenter(undefined, { granularity: "grapheme" });
const words = new Intl.Segmenter(undefined, { granularity: "word" });

// The editor counts Unicode scalars, while Segmenter indexes UTF-16 code units.
function utf16Index(text: string, offset: number) {
  let index = 0;
  let remaining = offset;
  for (const character of text) {
    if (remaining === 0) {
      break;
    }
    index += character.length;
    remaining -= 1;
  }

  return index;
}

function textBoundary(text: string, offset: number, left: boolean, word: boolean) {
  const index = utf16Index(text, offset);
  let segmenter = graphemes;
  if (word) {
    segmenter = words;
  }
  const segments = segmenter.segment(text);
  let edge = index;
  let part = segments.containing(edge - Number(left));
  while (part) {
    edge = part.index;
    if (!left) {
      edge += part.segment.length;
    }
    if (!word || part.segment.trim()) {
      break;
    }
    part = segments.containing(edge - Number(left));
  }

  if (left) {
    return offset - Array.from(text.slice(edge, index)).length;
  }
  return offset + Array.from(text.slice(index, edge)).length;
}

class TreeReader {
  private offset = 0;
  private readonly bytes: Uint8Array;
  private readonly view: DataView;

  constructor(bytes: Uint8Array) {
    this.bytes = bytes;
    this.view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  }

  private byte() {
    return this.view.getUint8(this.offset++);
  }

  private number() {
    const value = this.view.getUint32(this.offset, true);
    this.offset += 4;
    return value;
  }

  private optionalString() {
    const length = this.number();
    if (length === absent) {
      return null;
    }
    const end = this.offset + length;
    const value = decoder.decode(this.bytes.subarray(this.offset, end));
    this.offset = end;
    return value;
  }

  private string() {
    const value = this.optionalString();
    if (value === null) {
      throw new Error("Received invalid document data from Wasm");
    }
    return value;
  }

  // oxlint-disable-next-line complexity -- One case per wire layout.
  private node(kind: Kind): MarkdownNode {
    switch (kind) {
      case "extensionInline":
      case "extensionBlock":
        return { kind, id: this.string(), data: this.string(), children: this.nodes() };
      case "bullet":
        return { kind, tight: this.byte() !== 0, children: this.nodes() };
      case "ordered":
        return {
          kind,
          start: this.number(),
          tight: this.byte() !== 0,
          children: this.nodes(),
        };
      case "heading":
        return { kind, level: this.byte() + 1, children: this.nodes() };
      case "codeBlock":
        return {
          kind,
          language: this.optionalString(),
          value: this.string(),
          children: this.nodes(),
        };
      case "htmlBlock":
      case "htmlInline":
      case "text":
      case "code":
        return { kind, value: this.string(), children: this.nodes() };
      case "link":
      case "image":
        return {
          kind,
          url: this.string(),
          title: this.optionalString(),
          children: this.nodes(),
        };
      default:
        return { kind, children: this.nodes() };
    }
  }

  nodes(): MarkdownNode[] {
    const count = this.number();
    const result: MarkdownNode[] = [];
    for (let index = 0; index < count; index++) {
      const kind = kinds[this.byte()];
      if (kind === undefined) {
        throw new Error("Received invalid document data from Wasm");
      }
      result.push(this.node(kind));
    }
    return result;
  }
}

/** Decode a version without changing the mounted document or its undo cursor. */
export function versionNodes(bytes: Uint8Array) {
  return new TreeReader(bytes).nodes();
}

interface MarkdownExports extends WebAssembly.Exports {
  memory: WebAssembly.Memory;
  prepare_markdown_input(length: number): number;
  paragraph_exit(block: number, level: number): number;
  search_slash(...selection: DocumentSelection): number;
  document_markdown(preview: number): number;
  selected_markdown(...arguments_: [...DocumentSelection, number]): number;
  edit_rich_text(
    command: number,
    ...arguments_: [...DocumentSelection, number, ...DocumentSelection, number]
  ): number;
  join_relay(): number;
  leave_relay(): number;
  relay_subscribe(): number;
  relay_receive(...selection: DocumentSelection): number;
  relay_next_upload(): number;
  document_operation(index: number): number;
  apply_document_operation(...selection: DocumentSelection): number;
  rich_text_state(): number;
  rich_text_draft(first: number): number;
  rich_text_count(): number;
  rich_text_version(count: number): number;
  rich_text_checkpoint(previous: number): number;
  rich_text_saved(count: number): void;
  merge_rich_text_draft(): number;
  restore_rich_text(): number;
  begin_draft(): number;
  read_draft_pages(): number;
  finish_draft(first: number, undoSize: number): number;
  cancel_draft(): void;
  required_undo_page(redo: number): number;
  load_undo_page(index: number): number;
  markdown_output_pointer(): number;
  markdown_output_length(): number;
}

function isMarkdownApi(api: WebAssembly.Exports): api is MarkdownExports & {
  initialize_markdown?: () => void;
  theme_css?: () => number;
  preview_block?: () => number;
} {
  return (
    api.memory instanceof WebAssembly.Memory &&
    (api.preview_block === undefined || typeof api.preview_block === "function") &&
    (api.theme_css === undefined || typeof api.theme_css === "function") &&
    (api.initialize_markdown === undefined ||
      typeof api.initialize_markdown === "function") &&
    [
      "prepare_markdown_input",
      "paragraph_exit",
      "search_slash",
      "document_markdown",
      "selected_markdown",
      "edit_rich_text",
      "join_relay",
      "leave_relay",
      "relay_subscribe",
      "relay_receive",
      "relay_next_upload",
      "document_operation",
      "apply_document_operation",
      "rich_text_state",
      "rich_text_draft",
      "rich_text_count",
      "rich_text_version",
      "rich_text_checkpoint",
      "rich_text_saved",
      "merge_rich_text_draft",
      "restore_rich_text",
      "begin_draft",
      "read_draft_pages",
      "finish_draft",
      "cancel_draft",
      "required_undo_page",
      "load_undo_page",
      "markdown_output_pointer",
      "markdown_output_length",
    ].every((name) => typeof api[name] === "function")
  );
}

/** Preorder block indices and scalar offsets, followed by the two affinity bits.
 * Tag 4 selects whole roots from anchor through focus and requires zero offsets. */
export const blockSelectionTag = 4;
export type DocumentSelection = [number, number, number, number, number];

export const EditCommand = {
  InsertText: 0,
  Backspace: 1,
  Delete: 2,
  Enter: 3,
  Undo: 4,
  Redo: 5,
  HardBreak: 6,
  Indent: 7,
  Outdent: 8,
  ReplaceRange: 9,
  Paste: 10,
  Tab: 11,
  ClearDocument: 12,
  BackTab: 13,
  Left: 14,
  Right: 15,
  ToggleBlock: 16,
  PreviousBlock: 17,
  NextBlock: 18,
  ExtendBlockUp: 19,
  ExtendBlockDown: 20,
  SetSelection: 21,
  MoveBlocksTo: 24,
  InsertRow: 25,
  InsertColumn: 26,
  DeleteRow: 27,
  DeleteColumn: 28,
  MoveRow: 29,
  MoveColumn: 30,
  SetCodeLanguage: 31,
  SelectAll: 32,
  ExtendLeft: 33,
  ExtendRight: 34,
  AppendRow: 35,
  AppendColumn: 36,
  WordLeft: 37,
  WordRight: 38,
  ExtendWordLeft: 39,
  ExtendWordRight: 40,
  TryExtensionLeft: 41,
  TryExtensionRight: 42,
  Slash: 43,
  InsertParagraphAfter: 44,
  CommitParagraph: 45,
  ActivateInline: 46,
  ActivateLeadingInline: 47,
  MoveListItem: 48,
  ReplaceBlocks: 51,
  ToggleBold: 52,
  ToggleItalic: 53,
  ToggleCode: 54,
  SetLink: 55,
  RemoveLink: 56,
  EnablePageTitle: 57,
} as const;

export type EditCommand = (typeof EditCommand)[keyof typeof EditCommand];

/** Half-open ranges of top-level blocks in the current and saved trees. */
export interface BlockReplacement {
  version: Uint8Array;
  operationCount: number;
  current: { start: number; end: number };
  saved: { start: number; end: number };
}

type EditDestination =
  | DocumentSelection
  | BlockReplacement
  | { item: number; list: number; gap: number }
  | { item: number; parent: number }
  | { item: number; rootGap: number }
  | { gap: number }
  | { direction: "up" | "down" };

function replacementTarget(command: EditCommand, replacement: BlockReplacement) {
  const { version, operationCount, current, saved } = replacement;
  const target: DocumentSelection = [
    current.start,
    current.end,
    saved.start,
    saved.end,
    0,
  ];
  if (
    command !== EditCommand.ReplaceBlocks ||
    ![...target, operationCount].every(
      (index) => Number.isInteger(index) && index >= 0 && index <= 0xffff_ffff,
    )
  ) {
    throw new RangeError("Invalid block replacement");
  }
  return { op: command, target, gap: operationCount, bytes: version };
}

function editTarget(
  command: EditCommand,
  selection: DocumentSelection,
  destination: EditDestination,
) {
  if ("version" in destination) {
    return replacementTarget(command, destination);
  }
  let target = selection;
  let gap = 0;
  let op: number = command;
  if ("direction" in destination) {
    if (command !== EditCommand.MoveBlocksTo) {
      throw new Error("Only block moves accept a relative destination");
    }
    op = { up: 22, down: 23 }[destination.direction];
  } else if ("item" in destination) {
    if (command !== EditCommand.MoveListItem) {
      throw new Error("Only list item moves accept a list destination");
    }
    if ("rootGap" in destination) {
      op = 50;
      target = [destination.item, 0, 0, 0, 0];
      gap = destination.rootGap;
    } else if ("parent" in destination) {
      op = 49;
      target = [destination.item, 0, destination.parent, 0, 0];
    } else {
      target = [destination.item, 0, destination.list, 0, 0];
      gap = destination.gap;
    }
  } else if ("gap" in destination) {
    gap = destination.gap;
  } else {
    target = destination;
  }
  return { op, target, gap, bytes: undefined };
}

function readEditorState(output: Uint8Array) {
  const view = new DataView(output.buffer, output.byteOffset, output.byteLength);
  const endpoint = (index: number) => view.getUint32(index * 4, true);
  const selection: DocumentSelection = [
    endpoint(0),
    endpoint(1),
    endpoint(2),
    endpoint(3),
    endpoint(4),
  ];
  return { nodes: versionNodes(output.subarray(20)), selection };
}

function bindSharing(
  api: MarkdownExports,
  convert: (input: Uint8Array, run: () => number) => Uint8Array,
  changed: (bytes: Uint8Array) => ReturnType<typeof readEditorState>,
) {
  return {
    joinRelay(target: Uint8Array) {
      if (target.length !== 16) {
        throw new Error("Expected a 16-byte target ID");
      }
      convert(target, () => api.join_relay());
      return {
        leave() {
          convert(new Uint8Array(), () => api.leave_relay());
        },
        subscribe: () => convert(new Uint8Array(), () => api.relay_subscribe()).slice(),
        receive(frame: Uint8Array, cursor: DocumentSelection) {
          const output = convert(frame, () => api.relay_receive(...cursor));
          if (output.length > 1) {
            return { subscribed: false, state: changed(output) };
          }
          return { subscribed: output.length === 1, state: undefined };
        },
        nextUpload: () =>
          convert(new Uint8Array(), () => api.relay_next_upload()).slice(),
      };
    },
    /** Read a log entry by zero-based index, including imported entries. */
    operation(this: void, index: number) {
      if (!Number.isInteger(index) || index < 0 || index > 0xffffffff) {
        throw new RangeError("Invalid operation index");
      }
      const bytes = convert(new Uint8Array(), () => api.document_operation(index));
      if (!bytes.length) {
        return null;
      }
      return bytes.slice();
    },
    applyRemote(operation: Uint8Array, selection?: DocumentSelection) {
      const cursor =
        selection ??
        readEditorState(convert(new Uint8Array(), () => api.rich_text_state()))
          .selection;
      const output = convert(operation, () => api.apply_document_operation(...cursor));
      if (!output.length) {
        return null;
      }
      return changed(output);
    },
  };
}

export type DraftCapture = ((first?: number) => Uint8Array) & {
  count(): number;
  checkpoint(previous: number): Uint8Array;
  saved(count: number, keptUndoPages: number): void;
  loadHistory(): Promise<void>;
};

export type Markdown = Awaited<ReturnType<typeof loadMarkdown>>;
export type InputEdit = Parameters<Markdown["edit"]>;

export async function loadMarkdown(
  wasmUrl: string | URL,
  onChange?: (snapshot: DraftCapture, nodes: MarkdownNode[]) => void,
) {
  const response = await fetch(wasmUrl);
  if (!response.ok) {
    throw new Error(response.statusText);
  }
  const { instance } = await WebAssembly.instantiate(await response.arrayBuffer(), {
    host: {
      writer_id(ptr: number) {
        crypto.getRandomValues(new Uint8Array(memory.buffer, ptr, 16));
      },
      text_boundary(
        ptr: number,
        len: number,
        offset: number,
        left: number,
        word: number,
      ) {
        const text = decoder.decode(new Uint8Array(memory.buffer, ptr, len));
        return textBoundary(text, offset, Boolean(left), Boolean(word));
      },
      update() {
        throw new Error("Unexpected plain-text editor patch");
      },
    },
  });
  const api = instance.exports;
  if (!isMarkdownApi(api)) {
    throw new Error("Could not load the Wasm API");
  }
  const memory = api.memory;
  api.initialize_markdown?.();

  const convert = (input: Uint8Array, run: () => number) => {
    const ptr = api.prepare_markdown_input(input.length);
    new Uint8Array(api.memory.buffer, ptr, input.length).set(input);
    const result = run();
    const output = new Uint8Array(
      api.memory.buffer,
      api.markdown_output_pointer(),
      api.markdown_output_length(),
    );
    if (!result) {
      throw new Error(decoder.decode(output));
    }
    return output;
  };

  let deferred = new Map<number, () => Promise<Uint8Array>>();
  const loadUndo = async (index: number) => {
    const pages = deferred;
    const page = pages.get(index);
    if (!page) {
      throw new Error("Missing undo page");
    }
    const data = await page();
    if (pages === deferred && pages.has(index)) {
      convert(data, () => api.load_undo_page(index));
      pages.delete(index);
    }
  };

  const captureDraft: DraftCapture = Object.assign(
    (first = 0) => {
      if (!Number.isInteger(first) || first < 0 || first > 0xffffffff) {
        throw new RangeError("Invalid draft operation index");
      }
      return convert(new Uint8Array(), () => api.rich_text_draft(first)).slice();
    },
    {
      count: () => api.rich_text_count() >>> 0,
      checkpoint(previous: number) {
        return convert(new Uint8Array(), () =>
          api.rich_text_checkpoint(previous),
        ).slice();
      },
      saved(count: number, keptUndoPages: number) {
        api.rich_text_saved(count);
        // A new edit after undo may have replaced the old redo branch.
        // Release its pinned blobs once the new checkpoint is durable.
        for (const index of deferred.keys()) {
          if (index >= keptUndoPages) {
            deferred.delete(index);
          }
        }
      },
      async loadHistory() {
        for (const index of deferred.keys()) {
          await loadUndo(index);
        }
      },
    },
  );

  const changed = (bytes: Uint8Array) => {
    const state = readEditorState(bytes);
    onChange?.(captureDraft, state.nodes);
    return state;
  };

  const sharing = bindSharing(api, convert, changed);
  let theme: string | undefined;
  if (api.theme_css) {
    theme = decoder.decode(convert(new Uint8Array(), api.theme_css));
  }
  return {
    theme,
    paragraphExit(block: number, level: number) {
      return api.paragraph_exit(block, level) - 1;
    },
    searchSlash(selection: DocumentSelection, query: string) {
      const result = decoder.decode(
        convert(encoder.encode(query), () => api.search_slash(...selection)),
      );

      if (!result) {
        return [];
      }
      return result.split("\n").map((row) => {
        const [name, label] = row.split("\t");
        return { name, label };
      });
    },
    preview(this: void, id: string, source: string) {
      if (!api.preview_block) {
        return source;
      }
      return decoder.decode(
        convert(encoder.encode(`${id}\0${source}`), api.preview_block),
      );
    },
    sharing,
    captureDraft,
    /** Return the visible tree only. Operation counts are local to this replica. */
    version(count = captureDraft.count()) {
      if (!Number.isInteger(count) || count < 0 || count > captureDraft.count()) {
        throw new RangeError("Invalid version");
      }
      return convert(new Uint8Array(), () => api.rich_text_version(count)).slice();
    },
    mergeDraft(this: void, saved: Uint8Array) {
      return convert(saved, () => api.merge_rich_text_draft()).slice();
    },
    restoreDraft(snapshot: Uint8Array) {
      convert(snapshot, () => api.restore_rich_text());
      deferred = new Map();
    },
    beginDraft(metadata: Uint8Array) {
      convert(metadata, () => api.begin_draft());
      return {
        push(page: Uint8Array) {
          convert(page, () => api.read_draft_pages());
        },
        finish(
          first: number,
          undo: Uint8Array,
          suffix: Uint8Array,
          remaining: Map<number, () => Promise<Uint8Array>>,
        ) {
          const data = new Uint8Array(undo.length + suffix.length);
          data.set(undo);
          data.set(suffix, undo.length);
          convert(data, () => api.finish_draft(first, undo.length));
          deferred = remaining;
        },
        cancel() {
          api.cancel_draft();
        },
      };
    },
    /** Direct clients can await this before undo or redo on a paged draft. */
    prepareHistory(command: EditCommand) {
      if (command !== EditCommand.Undo && command !== EditCommand.Redo) {
        return undefined;
      }
      const page = api.required_undo_page(Number(command === EditCommand.Redo));
      if (page > 0) {
        return loadUndo(page - 1);
      }
      return undefined;
    },
    /** Preview also shows unfinished edits that cannot yet round-trip through Markdown. */
    toMarkdown(this: void, options?: { preview?: boolean }) {
      const preview = Number(options?.preview === true);
      return decoder.decode(
        convert(new Uint8Array(), () => api.document_markdown(preview)),
      );
    },
    current() {
      return readEditorState(convert(new Uint8Array(), () => api.rich_text_state()));
    },
    edit(
      command: EditCommand,
      selection: DocumentSelection,
      text?: string,
      typingAt?: number,
      destination: EditDestination = selection,
    ) {
      const { op, target, gap, bytes } = editTarget(command, selection, destination);
      let movedCaret = false;
      const output = convert(bytes ?? encoder.encode(text), () => {
        const status = api.edit_rich_text(
          op,
          ...selection,
          (typingAt ?? -1) + 1,
          ...target,
          gap,
        );
        movedCaret = status === 2;
        return status;
      });
      if (!output.length) {
        return null;
      }
      if (movedCaret) {
        return { ...readEditorState(output), operations: undefined };
      }
      const range = new DataView(
        output.buffer,
        output.byteOffset + output.length - 8,
        8,
      );
      const first = range.getUint32(0, true);
      const count = range.getUint32(4, true);
      return {
        ...changed(output.subarray(0, -8)),
        /** Materialize this command's operations from the append-only log when sharing. */
        operations() {
          return Array.from({ length: count }, (_, offset) => {
            const operation = sharing.operation(first + offset);
            if (!operation) {
              throw new Error("Missing committed document operation");
            }
            return operation;
          });
        },
      };
    },
    selected(selection: DocumentSelection, { clipboard = false } = {}): string {
      return decoder.decode(
        convert(new Uint8Array(), () =>
          api.selected_markdown(...selection, Number(clipboard)),
        ),
      );
    },
  };
}
