import type { DraftCapture, Markdown } from "../../browser/src/index.js";
import { newId } from "./workspace.js";

type Capture = ((first: number) => Uint8Array) & Partial<DraftCapture>;

function read<Value>(request: IDBRequest<Value>): Promise<Value> {
  return new Promise((resolve, reject) => {
    request.addEventListener("success", () => resolve(request.result));
    request.addEventListener("error", () =>
      reject(request.error ?? new Error("Could not read draft")),
    );
  });
}

// EditorEngine::snapshot_since replaces the header and appends operation frames.
const headerSize = 28;
function operationCount(header: Uint8Array) {
  return new DataView(header.buffer, header.byteOffset, headerSize).getUint32(24, true);
}

// Checkpoints contain the operation count at offset 28. Replace old draft
// formats atomically and keep fewer than 256 incremental operations to replay.
const checkpointInterval = 256;
// Page keys sort before the document state and incremental frames.
const stateKey = 2 ** 32;
const suffixKey = 2 * stateKey;
const branchedVersion = 6;
function checkpointCount(snapshot: Uint8Array) {
  if (snapshot[3] !== 5 && snapshot[3] !== branchedVersion) {
    return 0;
  }
  return new DataView(snapshot.buffer, snapshot.byteOffset).getUint32(headerSize, true);
}

function appendOffset(snapshot: Uint8Array, prefix: unknown, paged: unknown) {
  if (!(prefix instanceof Uint8Array) || prefix.length !== 4) {
    return 0;
  }
  if (paged !== true || snapshot[3] !== 5) {
    return 0;
  }
  return operationCount(snapshot);
}

function writePages(
  target: IDBObjectStore,
  id: string,
  update: Uint8Array,
  {
    keepOperations,
    keepUndo,
    storeBlobs,
  }: {
    keepOperations: number;
    keepUndo: number;
    storeBlobs: boolean;
  },
) {
  const view = new DataView(update.buffer, update.byteOffset, update.byteLength);
  let offset = headerSize + 4;
  const take = (extra = 0) => {
    const start = offset;
    offset += 4 + view.getUint32(start, true) + extra;
    if (offset > update.length) {
      throw new Error("Incomplete draft page");
    }
    return update.slice(start, offset);
  };

  const count = checkpointCount(update);
  const first = keepOperations * checkpointInterval;
  if (first > count || operationCount(update) !== count) {
    throw new Error("Invalid operation page count");
  }
  target.put(update.slice(headerSize, offset), [id, 0]);
  // Keep complete operation pages and untouched undo groups in place.
  target.delete(IDBKeyRange.bound([id, first + 1], [id, stateKey], false, true));
  for (let start = first; start < count; start += checkpointInterval) {
    target.add(take(), [id, start + 1]);
  }
  // The state frame is followed by the undo cursor and group count.
  target.put(take(8), [id, stateKey]);
  const groups = view.getUint32(offset - 4, true);
  const pages = Math.ceil(groups / checkpointInterval);
  target.delete(
    IDBKeyRange.bound([id, stateKey + 1 + keepUndo], [id, Number.MAX_SAFE_INTEGER]),
  );
  for (let index = keepUndo; index < pages; index += 1) {
    const frame = take();
    // A short final page can stay inline. At most one such page is read
    // eagerly, and a small note needs no separate Blob storage.
    const key = [id, stateKey + 1 + index];
    if (storeBlobs && (index + 1) * checkpointInterval <= groups) {
      target.add(new Blob([frame]), key);
    } else {
      target.add(frame, key);
    }
  }
  if (keepUndo > pages || offset !== update.length) {
    throw new Error("Invalid undo page count");
  }
}

function checkpointUpdate(capture: Capture, previous: number) {
  if (!capture.checkpoint) {
    return { bytes: capture(0), operations: 0, undo: 0 };
  }
  const data = capture.checkpoint(previous);
  const pages = new DataView(data.buffer, data.byteOffset, 8);
  return {
    bytes: data.subarray(8),
    operations: pages.getUint32(0, true),
    undo: pages.getUint32(4, true),
  };
}

function join(parts: readonly Uint8Array[]) {
  let length = 0;
  for (const part of parts) {
    length += part.length;
  }
  const joined = new Uint8Array(length);
  let offset = 0;
  for (const part of parts) {
    joined.set(part, offset);
    offset += part.length;
  }
  return joined;
}

function bytes(value: unknown): Uint8Array {
  if (!(value instanceof Uint8Array)) {
    throw new Error("Missing or invalid draft data");
  }
  return value;
}

function checkedHeader(value: unknown) {
  const header = bytes(value);
  if (header.length !== headerSize) {
    throw new Error("Invalid draft header");
  }
  return header;
}

function loadChunk(value: unknown) {
  if (value instanceof Blob) {
    return async () => new Uint8Array(await value.arrayBuffer());
  }
  const data = bytes(value);
  return () => Promise.resolve(data);
}

async function assemble(header: unknown, chunks: unknown[]) {
  const parts = await Promise.all(chunks.map((part) => loadChunk(part)()));
  return join([checkedHeader(header), ...parts]);
}

function savedRevision(value: unknown = 0) {
  if (typeof value !== "number" || !Number.isSafeInteger(value) || value < 0) {
    throw new Error("Invalid saved draft revision");
  }
  return value;
}

const rangeFor = (id: string, start = 0, end = Number.MAX_SAFE_INTEGER) =>
  IDBKeyRange.bound([id, start], [id, end]);

type ReadPage = () => Promise<Uint8Array>;
type Destination = Pick<
  Markdown,
  "beginDraft" | "restoreDraft" | "captureDraft" | "mergeDraft"
>;

async function streamPages(
  store: IDBObjectStore,
  id: string,
  count: number,
  reader: ReturnType<Markdown["beginDraft"]>,
) {
  // Only the active index needs these operation columns. Feed one bounded
  // batch at a time and release the JS buffers before reading the next batch.
  const pageCount = Math.ceil(count / checkpointInterval);
  const batch = 16;
  for (let page = 0; page < Math.max(1, pageCount); page += batch) {
    const end = Math.min(pageCount, page + batch);
    let lastKey = end * checkpointInterval;
    if (end === pageCount) {
      lastKey = stateKey - 1;
    }
    const range = rangeFor(id, 1 + page * checkpointInterval, lastKey);
    const frames = await read<unknown[]>(store.getAll(range, end - page + 1));
    if (frames.length !== end - page) {
      throw new Error("Invalid operation page count");
    }
    for (const frame of frames) {
      reader.push(bytes(frame));
    }
  }
}

async function historyWindow(
  frames: unknown[],
  applied: number,
  groups: number,
  suffix: Uint8Array,
) {
  if (frames.length !== Math.ceil(groups / checkpointInterval)) {
    throw new Error("Missing undo history");
  }
  const slot = Math.floor(Math.max(0, applied - 1) / checkpointInterval);
  // Fewer than 256 unsaved operations can move the cursor by at most one page.
  const radius = Number(suffix.length > 0);
  const first = Math.max(0, slot - radius);
  const deferred = new Map<number, ReadPage>();
  const active = [];
  for (const [index, frame] of frames.entries()) {
    const load = loadChunk(frame);
    if (index < first || index > slot + radius) {
      // A Blob handle pins this generation across concurrent tab saves.
      deferred.set(index, load);
    } else {
      active.push(load());
    }
  }
  return { first, undo: join(await Promise.all(active)), deferred };
}

async function resumeDraft(
  store: IDBObjectStore,
  id: string,
  editor: Destination,
  header: Uint8Array,
) {
  const [prefix, layout] = await Promise.all([
    read<unknown>(store.get([id, 0])),
    read<unknown>(store.get([id, stateKey])),
  ]);
  const metadata = join([header, bytes(prefix), bytes(layout)]);
  const checkpoint = checkpointCount(metadata);
  const committed = operationCount(header);
  if (committed - checkpoint >= checkpointInterval) {
    throw new Error("Draft suffix exceeds the checkpoint interval");
  }
  const reader = editor.beginDraft(metadata);
  try {
    await streamPages(store, id, checkpoint, reader);
    const [frames, tail] = await Promise.all([
      read<unknown[]>(store.getAll(rangeFor(id, stateKey + 1, suffixKey - 1))),
      read<unknown[]>(store.getAll(rangeFor(id, suffixKey), checkpointInterval)),
    ]);
    const suffix = join(tail.map(bytes));
    const counts = new DataView(metadata.buffer, metadata.byteLength - 8);
    const window = await historyWindow(
      frames,
      counts.getUint32(0, true),
      counts.getUint32(4, true),
      suffix,
    );
    reader.finish(window.first, window.undo, suffix, window.deferred);
    return { committed, checkpoint };
  } catch (error) {
    reader.cancel();
    throw error;
  }
}

async function loadDraft(
  store: IDBObjectStore,
  id: string,
  key: (name: string) => string,
  editor?: Destination,
) {
  const [revision, legacy, header, paged] = await Promise.all([
    read<unknown>(store.get(key("revision"))),
    read<unknown>(store.get(key("snapshot"))),
    read<unknown>(store.get(key("header"))),
    read<unknown>(store.get(key("paged"))),
  ]);
  const saved = savedRevision(revision);
  const base = { revision: saved, independentSeed: false, found: true };
  if (header !== undefined && paged === true && editor) {
    const progress = await resumeDraft(store, id, editor, checkedHeader(header));
    return { ...base, ...progress, snapshot: undefined };
  }
  // Older layouts and the explicit standalone export are self-contained.
  const chunks = await read<unknown[]>(store.getAll(rangeFor(id)));
  const progress = { committed: 0, checkpoint: 0 };
  if (header !== undefined) {
    const snapshot = await assemble(header, chunks);
    editor?.restoreDraft(snapshot);
    progress.committed = appendOffset(snapshot, chunks[0], paged);
    progress.checkpoint = Math.min(progress.committed, checkpointCount(snapshot));
    return { ...base, ...progress, snapshot };
  }
  if (chunks.length > 0) {
    throw new Error("Missing draft header");
  }
  return loadLegacy(saved, legacy, editor);
}

function loadLegacy(saved: number, legacy: unknown, editor?: Destination) {
  let snapshot;
  if (legacy !== undefined) {
    snapshot = bytes(legacy);
    editor?.restoreDraft(snapshot);
  }
  return {
    committed: 0,
    checkpoint: 0,
    snapshot,
    revision: saved,
    found: legacy !== undefined,
    independentSeed: legacy !== undefined,
  };
}

type Conflict = { revision: number; snapshot: Uint8Array };
type Merge = (snapshot: Uint8Array) => Uint8Array;
class SeedConflict extends Error {}

// Keep the original keys for drafts created before the notebook.
function draftKey(id: string, name: string) {
  if (id === "original") {
    return name;
  }
  return `${id}:${name}`;
}

async function draftDatabase() {
  const opening = indexedDB.open("stratalith-editor", 1);
  opening.onupgradeneeded = () => opening.result.createObjectStore("draft");
  const database = await read(opening);
  database.onversionchange = () => database.close();
  return database;
}

let blobSupport: Promise<boolean> | undefined;

// Some browser profiles allow IndexedDB but abort transactions that contain
// a Blob. Probe once, without leaving a record or aborting an actual autosave.
function canStoreBlobs(database: IDBDatabase) {
  blobSupport ??= new Promise<boolean>((resolve) => {
    try {
      const tx = database.transaction("draft", "readwrite");
      tx.addEventListener("complete", () => resolve(true));
      tx.addEventListener("abort", () => resolve(false));
      const store = tx.objectStore("draft");
      const key = ["blob-check", newId()];
      store.add(new Blob(["ok"]), key);
      store.delete(key);
    } catch {
      resolve(false);
    }
  });
  return blobSupport;
}

export interface NamedVersion {
  id: string;
  name: string;
  created: number;
  content: Blob;
}

function isTimestamp(value: unknown) {
  return typeof value === "number" && Number.isFinite(new Date(value).getTime());
}

type StoredVersion = Omit<NamedVersion, "content"> & { content: Blob | ArrayBuffer };

function isStoredContent(value: unknown) {
  return value instanceof Blob || value instanceof ArrayBuffer;
}

function isStoredVersion(value: unknown): value is StoredVersion {
  return (
    !!value &&
    typeof value === "object" &&
    "id" in value &&
    typeof value.id === "string" &&
    "name" in value &&
    typeof value.name === "string" &&
    "created" in value &&
    isTimestamp(value.created) &&
    "content" in value &&
    isStoredContent(value.content)
  );
}

function readVersion(record: StoredVersion): NamedVersion {
  if (record.content instanceof Blob) {
    return { ...record, content: record.content };
  }
  return { ...record, content: new Blob([record.content]) };
}

// Named versions live outside the numeric ranges rewritten by checkpoint saves.
// Numbers sort before arrays in IndexedDB. Negative timestamps put newest first.
function versionRange(id: string) {
  return IDBKeyRange.bound([id, "version"], [id, "version", []], false, true);
}

function versionKey(id: string, version: NamedVersion) {
  return [id, "version", -version.created, version.id];
}

function namedVersions(
  database: IDBDatabase,
  id: string,
  matches: (value: unknown) => boolean,
  storeBlobs: boolean,
) {
  function write(update: (store: IDBObjectStore) => void) {
    return new Promise<void>((resolve, reject) => {
      const tx = database.transaction("draft", "readwrite");
      const store = tx.objectStore("draft");
      const check = store.get(draftKey(id, "revision"));
      let failure: Error | undefined;
      check.onsuccess = () => {
        try {
          if (check.result === undefined || !matches(check.result)) {
            throw new Error(
              "The saved note changed. Reload before editing named versions.",
            );
          }
          update(store);
        } catch (error) {
          if (error instanceof Error) {
            failure = error;
          } else {
            failure = new Error(String(error));
          }
          tx.abort();
        }
      };
      tx.oncomplete = () => resolve();
      tx.addEventListener("abort", () =>
        reject(failure ?? tx.error ?? new Error("Could not update named versions")),
      );
    });
  }
  return {
    async list() {
      const source = database.transaction("draft").objectStore("draft");
      const records = await read<unknown[]>(source.getAll(versionRange(id)));
      return records.filter(isStoredVersion).map(readVersion);
    },
    async add(label: string, tree: Uint8Array) {
      const name = label.trim();
      if (!name || name.length > 80) {
        throw new Error("Enter a version name of up to 80 characters.");
      }
      // Store the exact tree, independent of later merges that can reorder operations.
      const content = tree.slice();
      const version = {
        id: newId(),
        name,
        created: Date.now(),
        content: new Blob([content]),
      };
      let record: StoredVersion = version;
      if (!storeBlobs) {
        record = { ...version, content: content.buffer };
      }
      await write((target) => target.add(record, versionKey(id, version)));
      return version;
    },
    remove(version: NamedVersion) {
      return write((target) => target.delete(versionKey(id, version)));
    },
  };
}

export type NamedVersions = ReturnType<typeof namedVersions>;

/** Read only the current document, without seeding a note or publishing an edit. */
export async function draftReader() {
  const database = await draftDatabase();
  return {
    async readNote(id: string, editor: Markdown, known?: number) {
      const store = database.transaction("draft").objectStore("draft");
      const key = (name: string) => draftKey(id, name);
      if (
        known !== undefined &&
        known === savedRevision(await read<unknown>(store.get(key("revision"))))
      ) {
        return undefined;
      }
      const { found, revision } = await loadDraft(store, id, key, editor);
      if (!found) {
        return { revision, nodes: [] };
      }
      return { revision, nodes: editor.current().nodes };
    },
    close() {
      database.close();
    },
  };
}

export interface ArchivedDraft {
  snapshot?: Uint8Array;
  versions: Omit<NamedVersion, "id">[];
}

async function readForBackup(
  store: IDBObjectStore,
  id: string,
): Promise<ArchivedDraft> {
  const [{ snapshot }, versions] = await Promise.all([
    loadDraft(store, id, (name) => draftKey(id, name)),
    read<unknown[]>(store.getAll(versionRange(id))),
  ]);
  if (!versions.every(isStoredVersion)) {
    throw new Error("Could not read every saved version.");
  }
  return { snapshot, versions: versions.map(readVersion) };
}

export async function readDrafts(ids: string[]) {
  const database = await draftDatabase();
  try {
    // All snapshots and named versions come from the same read transaction.
    const store = database.transaction("draft").objectStore("draft");
    return await Promise.all(ids.map((id) => readForBackup(store, id)));
  } finally {
    database.close();
  }
}

export async function addDrafts(copies: Map<string, ArchivedDraft>) {
  const database = await draftDatabase();
  try {
    // Finish binary conversions before opening the atomic write transaction.
    const storeBlobs = await canStoreBlobs(database);
    const versions = await Promise.all(
      [...copies].flatMap(([id, copy]) =>
        copy.versions.map(async (item) => {
          const version = { ...item, id: newId() };
          const key = versionKey(id, version);
          if (storeBlobs) {
            return { key, version };
          }
          const content = await item.content.arrayBuffer();
          return { key, version: { ...version, content } };
        }),
      ),
    );
    await new Promise<void>((resolve, reject) => {
      const transaction = database.transaction("draft", "readwrite");
      const store = transaction.objectStore("draft");
      transaction.addEventListener("complete", () => resolve());
      transaction.addEventListener("abort", () =>
        reject(transaction.error ?? new Error("Could not save the backup.")),
      );
      try {
        for (const [id, copy] of copies) {
          if (copy.snapshot) {
            // A standalone snapshot is converted into paged storage on first open.
            store.add(copy.snapshot, draftKey(id, "snapshot"));
          }
        }
        for (const { key, version } of versions) {
          store.add(version, key);
        }
      } catch (error) {
        transaction.abort();
        if (error instanceof Error) {
          reject(error);
        } else {
          reject(new Error(String(error)));
        }
      }
    });
  } finally {
    database.close();
  }
}

export async function deleteDraft(id: string, removeFromCatalog?: () => void) {
  const database = await draftDatabase();
  try {
    await new Promise<void>((resolve, reject) => {
      const tx = database.transaction("draft", "readwrite");
      const store = tx.objectStore("draft");
      for (const name of ["header", "snapshot", "revision", "paged"]) {
        store.delete(draftKey(id, name));
      }
      store.delete(versionRange(id));
      // The range includes the checkpoint, incremental operations and undo pages.
      const chunks = store.delete(rangeFor(id));
      chunks.onsuccess = () => {
        try {
          removeFromCatalog?.();
        } catch (error) {
          tx.abort();
          if (error instanceof Error) {
            reject(error);
          } else {
            reject(new Error(String(error)));
          }
        }
      };
      tx.oncomplete = () => resolve();
      tx.addEventListener("abort", () =>
        reject(tx.error ?? new Error("Could not delete draft")),
      );
    });
  } finally {
    database.close();
  }
}

export async function openDraft(
  id: string,
  editor?: Destination,
  initialize?: () => void,
) {
  const database = await draftDatabase();
  try {
    return await attachDraft(database, id, editor, initialize);
  } catch (error) {
    database.close();
    throw error;
  }
}

async function attachDraft(
  database: IDBDatabase,
  id: string,
  editor?: Destination,
  initialize?: () => void,
) {
  const range = rangeFor(id);
  const key = (name: string) => draftKey(id, name);
  const storeBlobs = await canStoreBlobs(database);
  const close = () => database.close();
  const current = () => database.transaction("draft").objectStore("draft");
  let initial = await loadDraft(current(), id, key, editor);
  let { committed, checkpoint, revision, independentSeed } = initial;
  let branched = false;
  let pending: { capture: Capture; merge: Merge; result: Promise<void> } | undefined;

  function save(capture: Capture, merge: Merge) {
    // Read the live editor once for all edits that arrive before capture.
    // An edit after capture needs its own transaction, even before commit.
    if (pending?.capture === capture && pending.merge === merge) {
      return pending.result;
    }
    const release = () => {
      if (pending?.result === result) {
        pending = undefined;
      }
    };
    const prepareMerge = async () => {
      // Blob reads run outside the write transaction. Check the revision
      // again before committing, including when a third tab wrote meanwhile.
      const [other] = await Promise.all([
        loadDraft(current(), id, key),
        capture.loadHistory?.(),
      ]);
      return { revision: other.revision, snapshot: bytes(other.snapshot) };
    };
    function commit(conflict?: Conflict): Promise<void> {
      return new Promise((resolve, reject) => {
        // Start during the edit so a subsequent reload sees the write in order.
        const tx = database.transaction("draft", "readwrite");
        const target = tx.objectStore("draft");
        const saved = target.get(key("revision"));
        let failure: Error | undefined;
        let retry = false;
        let next = 0;
        let nextCheckpoint: number | undefined;
        let keptUndoPages = 0;
        let nextRevision = 0;
        let nextBranched = false;
        const write = (update: Uint8Array, first: number, operations = 0, undo = 0) => {
          release();
          next = operationCount(update);
          if (first === 0) {
            nextCheckpoint = checkpointCount(update);
            keptUndoPages = undo;
            if (update[3] === 5) {
              writePages(target, id, update, {
                keepOperations: operations,
                keepUndo: undo,
                storeBlobs,
              });
              target.put(true, key("paged"));
            } else {
              target.delete(key("paged"));
              target.delete(range);
              target.add(update.slice(headerSize), [id, 0]);
            }
          } else if (update.length > headerSize) {
            target.add(update.slice(headerSize), [id, suffixKey + first]);
          }
          const header = update.slice(0, headerSize);
          if (first > 0 && branched) {
            header[3] = branchedVersion;
          }
          nextBranched = header[3] === branchedVersion;
          target.put(header, key("header"));
          target.delete(key("snapshot"));
          target.put(nextRevision, key("revision"));
        };

        const mergeSaved = (latest: number) => {
          // Independently seeded samples would duplicate the entire note.
          if (independentSeed) {
            throw new SeedConflict(
              "Another tab changed the draft. Export your edits before reloading.",
            );
          }
          if (!conflict || conflict.revision !== latest) {
            retry = true;
            return;
          }
          write(merge(conflict.snapshot), 0);
        };
        saved.onsuccess = () => {
          try {
            const latest = savedRevision(saved.result);
            nextRevision = savedRevision(latest + 1);
            if (latest !== revision) {
              mergeSaved(latest);
            } else if (
              committed > 0 &&
              capture.count &&
              capture.count() - checkpoint < checkpointInterval
            ) {
              write(capture(committed), committed);
            } else if (branched) {
              mergeSaved(latest);
            } else {
              const {
                bytes: update,
                operations,
                undo,
              } = checkpointUpdate(capture, checkpoint);
              write(update, 0, operations, undo);
            }
          } catch (error) {
            if (error instanceof Error) {
              failure = error;
            } else {
              failure = new Error(String(error));
            }
            tx.abort();
          }
        };
        tx.oncomplete = () => {
          if (retry) {
            resolve(prepareMerge().then(commit));
            return;
          }
          independentSeed = false;
          committed = next;
          checkpoint = nextCheckpoint ?? checkpoint;
          revision = nextRevision;
          branched = nextBranched;
          if (nextCheckpoint !== undefined) {
            capture.saved?.(next, keptUndoPages);
          }
          resolve();
        };
        tx.addEventListener("abort", () =>
          reject(failure ?? tx.error ?? new Error("Draft write was aborted")),
        );
      });
    }
    const result = commit().finally(release);
    pending = { capture, merge, result };
    return result;
  }

  // Import a legacy document or seed the sample once before accepting input.
  // Two simultaneous opens must start from the same operation IDs. The
  // first committed seed wins and the other tab reopens it without edits.
  if (editor && (independentSeed || (!initial.found && initialize))) {
    if (!initial.found) {
      initialize?.();
    }
    independentSeed = true;
    try {
      await save(editor.captureDraft, editor.mergeDraft);
    } catch (error) {
      if (!(error instanceof SeedConflict)) {
        throw error;
      }
      initial = await loadDraft(current(), id, key, editor);
      ({ committed, checkpoint, revision, independentSeed } = initial);
    }
    initial = { ...initial, found: true, snapshot: undefined };
  }
  const matches = (value: unknown) => !branched && savedRevision(value) === revision;
  return {
    found: initial.found,
    snapshot: initial.snapshot,
    versions: namedVersions(database, id, matches, storeBlobs),
    async isCurrent() {
      const latest = await read<unknown>(current().get(key("revision")));
      return matches(latest);
    },
    // A merged snapshot may include edits that this tab has not rendered.
    revision() {
      if (!branched) {
        return revision;
      }
      return undefined;
    },
    save,
    close,
  };
}
