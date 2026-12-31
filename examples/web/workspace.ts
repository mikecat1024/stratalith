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

export const localWorkspace = {
  kind: "local",
  catalogKey: "stratalith-notes:local",
} as const;

type Workspace =
  | typeof localWorkspace
  | { kind: "demo"; catalogKey: string; relay: string };

function relayAddress(address: string, location: URL) {
  if (!address || /[\s#\\\p{Cc}\p{Cf}]/u.test(address)) {
    return undefined;
  }
  try {
    const url = new URL(address, location);
    if (
      ["ws:", "wss:", "http:", "https:"].includes(url.protocol) &&
      !url.username &&
      !url.password &&
      !(location.protocol === "https:" && ["http:", "ws:"].includes(url.protocol))
    ) {
      return url.href;
    }
  } catch {
    // A malformed demo link should still offer a way back to the local notebook.
  }
  return undefined;
}

export function workspaceFor(location: URL): Workspace | undefined {
  const addresses = location.searchParams.getAll("relay");
  if (!addresses.length) {
    return localWorkspace;
  }
  const relay = relayAddress(addresses[0], location);
  if (!relay || addresses.length !== 1) {
    return undefined;
  }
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
