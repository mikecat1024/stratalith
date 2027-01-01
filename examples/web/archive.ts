import type { Note } from "./catalog.js";
import { type ArchivedDraft, readDrafts } from "./draft.js";

// UTF-8 format marker and one line of JSON describe the contiguous binary
// payloads that follow. The last 32 bytes detect corruption of either part.
const marker = "Stratalith/1\n";
const digestLength = 32;
const limit = 128 * 1024 * 1024;
const noteLimit = 10000;
export type BackupItem = Omit<Note, "id"> & ArchivedDraft;
export interface Backup {
  created: number;
  notes: BackupItem[];
}
function ensureSize(size: number) {
  if (size > limit) {
    throw new Error("This backup exceeds the 128 MB limit.");
  }
}

export async function createBackup(entries: Note[]): Promise<Blob> {
  if (!entries.length || entries.length > noteLimit) {
    throw new Error("A backup can contain up to 10,000 notes.");
  }
  const records = await readDrafts(entries.map((note) => note.id));
  const chunks: BlobPart[] = [];
  const notes = entries.map(({ title, copyLabel, pinned }, index) => {
    const { snapshot, versions } = records[index];
    if (snapshot) {
      chunks.push(snapshot.slice());
    } else if (title || versions.length) {
      throw new Error("A saved note is missing. Check your notes before backing up.");
    }
    return {
      title: Array.from(title).slice(0, 80).join(""),
      pinned,
      copyLabel: copyLabel && Array.from(copyLabel).slice(0, 160).join(""),
      size: snapshot?.length ?? 0,
      versions: versions.map(({ name, created, content }) => {
        chunks.push(content);
        return { name, created, size: content.size };
      }),
    };
  });
  const catalog = JSON.stringify({ created: Date.now(), notes });
  const contents = new Blob([marker, catalog, "\n", ...chunks]);
  ensureSize(contents.size + digestLength);
  const digest = await crypto.subtle.digest("SHA-256", await contents.arrayBuffer());
  return new Blob([contents, digest], { type: "application/octet-stream" });
}

function invalid(): never {
  throw new Error("This file is damaged or is not a supported Stratalith backup.");
}

function isRecord(value: unknown): value is Record<string, unknown> {
  return value !== null && typeof value === "object" && !Array.isArray(value);
}

function object(value: unknown) {
  if (!isRecord(value)) {
    invalid();
  }
  return value;
}

function timestamp(value: unknown): number {
  if (typeof value !== "number" || !Number.isFinite(new Date(value).getTime())) {
    invalid();
  }
  return value;
}

function label(value: unknown, maximum: number) {
  if (typeof value !== "string" || value.length > maximum) {
    invalid();
  }
  return value;
}

function unpack(meta: unknown, bytes: Uint8Array<ArrayBuffer>): Backup {
  const data = object(meta);
  if (
    !Array.isArray(data.notes) ||
    !data.notes.length ||
    data.notes.length > noteLimit
  ) {
    invalid();
  }
  let offset = 0;
  function take(size: unknown) {
    if (
      typeof size !== "number" ||
      !Number.isSafeInteger(size) ||
      size < 0 ||
      size > bytes.length - offset
    ) {
      invalid();
    }
    const item = bytes.slice(offset, offset + size);
    offset += size;
    return item;
  }
  function version(value: unknown) {
    const item = object(value);
    const name = label(item.name, 80);
    const content = new Blob([take(item.size)]);
    if (!name.trim() || !content.size) {
      invalid();
    }
    return { name, created: timestamp(item.created), content };
  }
  function entry(value: unknown) {
    const item = object(value);
    const title = label(item.title, 256);
    const snapshot = take(item.size);
    if (!Array.isArray(item.versions)) {
      invalid();
    }
    const note: BackupItem = { title, versions: item.versions.map(version) };
    if (item.copyLabel !== undefined) {
      note.copyLabel = label(item.copyLabel, 320);
    }
    if (item.pinned !== undefined) {
      if (typeof item.pinned !== "boolean") {
        invalid();
      }
      note.pinned = item.pinned;
    }
    if (snapshot.length) {
      note.snapshot = snapshot;
    } else if (title || note.versions.length) {
      invalid();
    }
    return note;
  }
  const notes = data.notes.map(entry);
  if (offset !== bytes.length) {
    invalid();
  }
  return { created: timestamp(data.created), notes };
}

export async function readBackup(file: Blob): Promise<Backup> {
  ensureSize(file.size);
  const start = marker.length;
  if (file.size <= start + digestLength) {
    invalid();
  }
  const all = new Uint8Array(await file.arrayBuffer());
  const contents = all.subarray(0, -digestLength);
  const end = contents.indexOf(10, start);
  const decoder = new TextDecoder("utf-8", { fatal: true });
  if (end < start || decoder.decode(contents.subarray(0, start)) !== marker) {
    invalid();
  }
  const digest = new Uint8Array(await crypto.subtle.digest("SHA-256", contents));
  if (digest.some((byte, index) => byte !== all[contents.length + index])) {
    invalid();
  }
  const meta: unknown = JSON.parse(decoder.decode(contents.subarray(start, end)));
  return unpack(meta, contents.subarray(end + 1));
}
