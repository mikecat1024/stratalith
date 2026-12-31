export const original = "original";

export function newId() {
  return Array.from(crypto.getRandomValues(new Uint8Array(16)), (byte) =>
    byte.toString(16).padStart(2, "0"),
  ).join("");
}

export function isNoteId(value: unknown): value is string {
  return (
    typeof value === "string" && (value === original || /^[0-9a-f]{32}$/.test(value))
  );
}

type Workspace =
  | { kind: "local"; catalogKey: "stratalith-notes:local" }
  | { kind: "demo"; catalogKey: string; relay: string };

export function workspaceFor(location: URL): Workspace {
  const address = location.searchParams.get("relay");
  if (!address) {
    return { kind: "local", catalogKey: "stratalith-notes:local" };
  }
  const relay = new URL(address, location).href;
  return { kind: "demo", catalogKey: `stratalith-notes:${relay}`, relay };
}

// The original local draft predates catalogs. Keep its IndexedDB history in place.
export function locateNote(workspace: Workspace, id: string) {
  if (!isNoteId(id)) {
    throw new Error("Invalid note ID");
  }
  if (workspace.kind === "local") {
    return { draftId: id };
  }

  const draftId = `${workspace.catalogKey}:${id}`;
  const pausedKey = `stratalith-paused:${draftId}`;
  let target = new TextEncoder().encode("stratalith-demo1");
  if (id !== original) {
    target = Uint8Array.from(id.match(/../g) ?? [], (byte) => parseInt(byte, 16));
  }
  return { draftId, sync: { pausedKey, relay: workspace.relay, target } };
}
