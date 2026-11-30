import type { attachEditor } from "../../packages/browser/src/editor.js";

export function connectRelay(
  sharing: ReturnType<typeof attachEditor>["sharing"],
  address: string,
  setStatus: (message: string) => void,
) {
  if (!sharing) {
    throw new Error("Use a sync-enabled Wasm build to join the shared document");
  }
  const url = new URL(address, location.href);
  if (url.protocol === "http:") {
    url.protocol = "ws:";
  } else if (url.protocol === "https:") {
    url.protocol = "wss:";
  }
  let socket: WebSocket;
  const writer = crypto.getRandomValues(new Uint8Array(16));
  const peer = sharing.joinRelay(
    new TextEncoder().encode("stratalith-demo1"),
    writer,
    (frame) => {
      if (socket.readyState === WebSocket.OPEN) {
        socket.send(frame);
      }
    },
  );
  const connect = () => {
    setStatus("Connecting to shared document…");
    const connection = new WebSocket(url);
    socket = connection;
    connection.binaryType = "arraybuffer";
    let failed = false;
    let incoming = Promise.resolve();
    connection.addEventListener("open", () => connection.send(peer.subscribe()));
    connection.addEventListener("message", (event: MessageEvent<unknown>) => {
      const bytes = event.data;
      // A composition can delay rendering. Keep replay and live edits in wire order.
      incoming = incoming
        .then(async () => {
          if (socket !== connection || failed) {
            return;
          }
          if (!(bytes instanceof ArrayBuffer)) {
            throw new Error("Expected a binary relay frame");
          }
          if (await peer.receive(new Uint8Array(bytes))) {
            setStatus("Shared document · Connected");
          }
        })
        .catch((error: unknown) => {
          failed = true;
          setStatus(`Sync failed: ${String(error)}`);
          connection.close();
        });
    });
    connection.addEventListener("close", () => {
      if (!failed) {
        setStatus("Disconnected · Reconnecting…");
        window.setTimeout(connect, 1000);
      }
    });
  };
  connect();
}
