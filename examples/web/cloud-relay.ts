import type { attachEditor } from "../../browser/src/index.js";
import { decode, encode, seal, unseal } from "./vault.js";

export type CloudAccount = { id: string; key: CryptoKey };

export function connectCloud(
  account: CloudAccount,
  id: string,
  sharing: ReturnType<typeof attachEditor>["sharing"],
  title: () => string,
  status: (text: string) => void,
) {
  let stopped = false;
  let retry = 0;
  let timer = 0;
  let socket: WebSocket;
  let delay = 1000;
  const context = account.id + "/" + id;

  const connect = () => {
    status("Connecting to private sync…");
    const url = new URL("/api/notes/" + id, location.origin);
    url.searchParams.set("account", account.id);
    const current = new WebSocket(url);
    socket = current;
    const remote = new Set<string>();
    let cursor = 0;
    let replayed = false;
    let ready = false;
    let pending = false;
    let failed = false;
    let chain = Promise.resolve();
    const live = () =>
      !stopped && socket === current && current.readyState === WebSocket.OPEN;
    const fail = (error: unknown) => {
      if (!stopped && socket === current) {
        failed = true;
        status("Sync paused · " + String(error));
        current.close();
      }
    };
    // Rebuild the upload cursor from the durable operation log on each
    // connection. The relay replays encrypted batches before sending ready.
    const nextBatch = () => {
      const batch: string[] = [];
      let length = 0;
      for (;;) {
        const bytes = sharing.operation(cursor);
        if (!bytes) {
          break;
        }
        const operation = encode(bytes);
        if (!remote.has(operation)) {
          if (operation.length > 180000) {
            throw new Error("Edit too large for cloud sync");
          }
          if (length + operation.length > 180000) {
            break;
          }
          batch.push(operation);
          length += operation.length + 3;
        }
        cursor++;
      }
      return batch;
    };
    const flush = async () => {
      if (!live() || pending || !ready) {
        return;
      }
      const batch = nextBatch();
      if (!batch.length && (cursor || replayed)) {
        status("Synced · Encrypted");
        return;
      }

      pending = true;
      const label = await seal(account.key, context + "/title", title().slice(0, 180));
      const data = await seal(account.key, context + "/edits", JSON.stringify(batch));
      if (live()) {
        status("Syncing…");
        current.send(label + "." + data);
      }
    };
    const schedule = () => {
      window.clearTimeout(timer);
      timer = window.setTimeout(() => void flush().catch(fail), 600);
    };
    sharing.onLocalOperations(schedule);
    current.addEventListener("message", (event: MessageEvent<string>) => {
      chain = chain
        .then(async () => {
          if (!live()) {
            return;
          }
          if (event.data === "saved") {
            pending = false;
            delay = 1000;
            status("Synced · Encrypted");
            if (sharing.operation(cursor)) {
              schedule();
            }
            return;
          }
          if (event.data === "ready") {
            ready = true;
            await flush();
            return;
          }
          replayed = true;
          const data = await unseal(account.key, context + "/edits", event.data);
          const batch: unknown = JSON.parse(data);
          if (!Array.isArray(batch)) {
            throw new Error("Invalid edits");
          }
          for (const operation of batch) {
            if (!live()) {
              return;
            }
            if (typeof operation !== "string") {
              throw new Error("Invalid edit");
            }
            remote.add(operation);
            await sharing.applyRemote(decode(operation));
          }
        })
        .catch(fail);
    });
    current.addEventListener("close", (event) => {
      if (stopped || failed) {
        return;
      }
      window.clearTimeout(timer);
      if (event.code >= 4000) {
        status("Sync paused · " + event.reason);
        return;
      }
      status("Offline · Retrying sync");
      retry = window.setTimeout(connect, delay);
      delay = Math.min(delay * 2, 300000);
    });
  };
  connect();
  return () => {
    stopped = true;
    sharing.onLocalOperations();
    window.clearTimeout(timer);
    window.clearTimeout(retry);
    socket.close();
  };
}
