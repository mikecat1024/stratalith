import { DurableObject } from "cloudflare:workers";

const maxBytes = 8 * 1024 * 1024;
const maxBatch = 256 * 1024;
const maxNotes = 64;

interface Subscription {
  expires: number;
  start: number;
  count: number;
}

// One SQLite-backed object per authenticated account. Only the worker can
// address an object. Never forward cookies or identity-provider headers here.
export class Account extends DurableObject {
  private readonly sql = this.ctx.storage.sql;

  constructor(ctx: DurableObjectState, env: Env) {
    super(ctx, env);
    this.sql.exec(
      "CREATE TABLE IF NOT EXISTS profile (id INTEGER PRIMARY KEY, name TEXT NOT NULL)",
    );
    this.sql.exec(
      "CREATE TABLE IF NOT EXISTS notes (id TEXT PRIMARY KEY, label TEXT NOT NULL)",
    );
    this.sql.exec(
      "CREATE TABLE IF NOT EXISTS batches (seq INTEGER PRIMARY KEY, note TEXT NOT NULL, ciphertext TEXT NOT NULL)",
    );
  }

  override fetch(request: Request) {
    const path = new URL(request.url).pathname;
    if (path === "/api/profile") {
      const name = request.headers.get("X-Profile");
      if (name) {
        if (!/^[\w-]{40,512}$/.test(name)) {
          return new Response(null, { status: 400 });
        }
        this.sql.exec("INSERT OR IGNORE INTO profile VALUES (1,?)", name);
      }
      const profile = this.sql
        .exec<{ name: string }>("SELECT name FROM profile")
        .toArray()
        .at(0);
      return Response.json(
        { name: profile?.name },
        { headers: { "Cache-Control": "no-store" } },
      );
    }
    if (path === "/api/notes") {
      return Response.json(this.sql.exec("SELECT id,label FROM notes").toArray(), {
        headers: { "Cache-Control": "no-store" },
      });
    }

    return this.subscribe(request, path);
  }
  private subscribe(request: Request, path: string) {
    const token = request.headers.get("X-Session");
    if (!token) {
      return new Response(null, { status: 403 });
    }
    const id = path.slice("/api/notes/".length);
    const expires = Number(request.headers.get("X-Expires"));
    if (
      !/^[0-9a-f]{32}$/.test(id) ||
      !(expires > Date.now()) ||
      request.headers.get("Upgrade") !== "websocket"
    ) {
      return new Response(null, { status: 400 });
    }
    if (this.ctx.getWebSockets().length >= 8) {
      return new Response(null, { status: 429 });
    }

    const [client, server] = Object.values(new WebSocketPair());
    this.ctx.acceptWebSocket(server, [id, token]);
    server.serializeAttachment({ expires, start: Date.now(), count: 0 });
    for (const row of this.sql.exec<{ ciphertext: string }>(
      "SELECT ciphertext FROM batches WHERE note=? ORDER BY seq",
      id,
    )) {
      server.send(row.ciphertext);
    }
    server.send("ready");
    return new Response(null, { status: 101, webSocket: client });
  }

  disconnect(token: string) {
    for (const socket of this.ctx.getWebSockets(token)) {
      socket.close(4001, "Signed out");
    }
  }

  override webSocketMessage(socket: WebSocket, message: string | ArrayBuffer) {
    const state = attachment(socket);
    const now = Date.now();
    if (now >= state.expires) {
      socket.close(4001, "Sign in again");
      return;
    }
    if (now - state.start >= 60000) {
      state.start = now;
      state.count = 0;
    }
    if (
      ++state.count > 120 ||
      typeof message !== "string" ||
      message.length > maxBatch
    ) {
      socket.close(4008, "Upload limit reached");
      return;
    }
    socket.serializeAttachment(state);

    const [id] = this.ctx.getTags(socket);
    this.append(socket, id, message, now);
  }
  private append(socket: WebSocket, id: string, message: string, now: number) {
    const [label, ciphertext, extra] = message.split(".", 3);
    if (
      extra !== undefined ||
      !label ||
      label.length > 2048 ||
      !ciphertext ||
      !/^[\w-]+\.[\w-]+$/.test(message)
    ) {
      socket.close(4002, "Invalid batch");
      return;
    }

    const existing = this.sql.exec("SELECT id FROM notes WHERE id=?", id).toArray();
    if (
      this.sql.databaseSize + message.length > maxBytes ||
      (!existing.length &&
        this.sql.exec("SELECT id FROM notes").toArray().length >= maxNotes)
    ) {
      socket.close(4009, "Account storage full");
      return;
    }
    this.ctx.storage.transactionSync(() => {
      this.sql.exec("INSERT INTO batches(note,ciphertext) VALUES(?,?)", id, ciphertext);
      this.sql.exec(
        "INSERT INTO notes VALUES(?,?) ON CONFLICT(id) DO UPDATE SET label=excluded.label",
        id,
        label,
      );
    });

    this.deliver(socket, id, ciphertext, now);
  }
  private deliver(socket: WebSocket, id: string, ciphertext: string, now: number) {
    for (const peer of this.ctx.getWebSockets(id)) {
      const subscription = attachment(peer);
      if (subscription.expires <= now) {
        peer.close(4001, "Sign in again");
      } else if (peer === socket) {
        peer.send("saved");
      } else {
        peer.send(ciphertext);
      }
    }
  }
}

function attachment(socket: WebSocket): Subscription {
  const value: unknown = socket.deserializeAttachment();
  if (
    !value ||
    typeof value !== "object" ||
    !("expires" in value) ||
    typeof value.expires !== "number" ||
    !("start" in value) ||
    typeof value.start !== "number" ||
    !("count" in value) ||
    typeof value.count !== "number"
  ) {
    throw new Error("Invalid session");
  }
  return { expires: value.expires, start: value.start, count: value.count };
}
