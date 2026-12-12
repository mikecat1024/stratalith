function read<Value>(request: IDBRequest<Value>): Promise<Value> {
  return new Promise((resolve, reject) => {
    request.addEventListener("success", () => resolve(request.result));
    request.addEventListener("error", () =>
      reject(request.error ?? new Error("Could not read draft")),
    );
  });
}

export async function openDraft(id: string) {
  // Keep the original keys for drafts created before the notebook.
  const key = (name: string) => id === "original" ? name : `${id}:${name}`;
  const opening = indexedDB.open("stratalith-editor", 1);
  opening.onupgradeneeded = () => opening.result.createObjectStore("draft");
  const database = await read(opening);
  database.onversionchange = () => database.close();
  const store = database.transaction("draft").objectStore("draft");
  const [saved, snapshot] = await Promise.all([
    read<unknown>(store.get(key("revision"))),
    read<unknown>(store.get(key("snapshot"))),
  ]);
  if (
    saved !== undefined &&
    (typeof saved !== "number" || !Number.isSafeInteger(saved))
  ) {
    throw new Error("Invalid saved draft revision");
  }
  if (snapshot !== undefined && !(snapshot instanceof Uint8Array)) {
    throw new Error("Invalid saved draft");
  }
  let revision = saved ?? 0;
  return {
    snapshot,
    save(bytes: Uint8Array): Promise<void> {
      return new Promise((resolve, reject) => {
        // Open the transaction during the edit so a subsequent reload sees it in order.
        const tx = database.transaction("draft", "readwrite");
        const target = tx.objectStore("draft");
        const current = target.get(key("revision"));
        let conflict: Error | undefined;
        current.onsuccess = () => {
          if ((current.result ?? 0) !== revision) {
            conflict = new Error(
              "Another tab changed the draft. Export your edits before reloading.",
            );
            tx.abort();
            return;
          }
          target.put(bytes, key("snapshot"));
          target.put(revision + 1, key("revision"));
        };
        tx.oncomplete = () => {
          revision++;
          resolve();
        };
        tx.addEventListener("abort", () =>
          reject(conflict ?? tx.error ?? new Error("Draft write was aborted")),
        );
      });
    },
  };
}
