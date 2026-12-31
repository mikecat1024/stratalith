import { local, ui } from "./language.js";
import type { attachEditor } from "../../browser/src/index.js";

export function connectRelay(
  sharing: ReturnType<typeof attachEditor>["sharing"],
  address: string,
  target: Uint8Array,
  setStatus: (message: string) => void,
) {
  const url = new URL(address, location.href);
  if (url.protocol === "http:") {
    url.protocol = "ws:";
  } else if (url.protocol === "https:") {
    url.protocol = "wss:";
  }
  let socket: WebSocket;
  let stopped = false;
  let retry: number | undefined;
  let resume: number | undefined;
  let sent = 0;
  const writable = (): boolean => {
    if (stopped || socket.readyState !== WebSocket.OPEN) {
      return false;
    }
    // Leave the remaining upload in the archive. Yield after a burst even
    // on fast links so input and incoming frames can make progress.
    if (socket.bufferedAmount < 1024 * 1024 && sent < 16) {
      return true;
    }
    resume ??= window.setTimeout(() => {
      resume = undefined;
      sent = 0;
      peer.resumeUploads();
    }, 16);
    return false;
  };
  const peer = sharing.joinRelay(
    target,
    (frame) => {
      socket.send(frame);
      sent += 1;
    },
    writable,
  );
  const connect = () => {
    setStatus(ui("Connecting to shared document…"));
    const connection = new WebSocket(url);
    socket = connection;
    sent = 0;
    connection.binaryType = "arraybuffer";
    let failed = false;
    let incoming = Promise.resolve();
    connection.addEventListener("open", () => {
      if (!stopped) {
        connection.send(peer.subscribe());
      }
    });
    connection.addEventListener("message", (event: MessageEvent<unknown>) => {
      const bytes = event.data;
      // A composition can delay rendering. Keep replay and live edits in wire order.
      incoming = incoming
        .then(async () => {
          if (stopped || socket !== connection || failed) {
            return;
          }
          if (!(bytes instanceof ArrayBuffer)) {
            throw new Error("Expected a binary relay frame");
          }
          if (
            (await peer.receive(new Uint8Array(bytes))) &&
            !stopped &&
            socket === connection
          ) {
            setStatus(ui("Shared document · Connected"));
          }
        })
        .catch((error: unknown) => {
          if (stopped || socket !== connection) {
            return;
          }
          failed = true;
          setStatus(
            local(
              `Sync failed: ${String(error)}`,
              "同期できません。接続を確認してください。",
            ),
          );
          connection.close();
        });
    });
    connection.addEventListener("close", () => {
      if (!stopped && !failed) {
        setStatus(ui("Disconnected · Reconnecting…"));
        retry = window.setTimeout(connect, 1000);
      }
    });
  };
  try {
    connect();
  } catch (error) {
    peer.leave();
    throw error;
  }

  return () => {
    stopped = true;
    window.clearTimeout(retry);
    window.clearTimeout(resume);
    peer.leave();
    socket.close();
  };
}
