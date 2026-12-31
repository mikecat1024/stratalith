import { DurableObject } from "cloudflare:workers";

// Provider identifiers never address a document store. A second verified
// identity can be linked while the old session is still fresh.
export class Directory extends DurableObject {
  private readonly sql = this.ctx.storage.sql;
  constructor(ctx: DurableObjectState, env: Env) {
    super(ctx, env);
    this.sql.exec(
      "CREATE TABLE IF NOT EXISTS identities (fingerprint TEXT PRIMARY KEY, account TEXT NOT NULL)",
    );
    this.sql.exec(
      "CREATE TABLE IF NOT EXISTS sessions (token TEXT PRIMARY KEY,account TEXT NOT NULL,expires INTEGER NOT NULL)",
    );
    this.sql.exec("CREATE INDEX IF NOT EXISTS expiry ON sessions(expires)");
  }

  lookup(token: string) {
    return this.sql
      .exec<{ account: string; expires: number }>(
        "SELECT account,expires FROM sessions WHERE token=? AND expires>?",
        token,
        Date.now(),
      )
      .toArray()
      .at(0);
  }

  signIn(fingerprint: string, token: string, link?: string) {
    const linked = this.sql
      .exec<{ account: string }>(
        "SELECT account FROM identities WHERE fingerprint=?",
        fingerprint,
      )
      .toArray()
      .at(0);
    const now = Date.now();
    let account = linked?.account ?? crypto.randomUUID();
    if (
      !linked &&
      this.sql.exec<{ total: number }>("SELECT COUNT(*) AS total FROM identities").one()
        .total >= 256
    ) {
      return undefined;
    }
    if (link !== undefined) {
      const current = this.lookup(link);
      if (
        !current ||
        current.expires < now + 55 * 60000 ||
        (linked && linked.account !== current.account)
      ) {
        return undefined;
      }
      account = current.account;
    }

    this.ctx.storage.transactionSync(() => {
      this.sql.exec("DELETE FROM sessions WHERE expires<=?", now);
      if (!linked) {
        this.sql.exec("INSERT INTO identities VALUES(?,?)", fingerprint, account);
      }
      this.sql.exec(
        "INSERT INTO sessions VALUES(?,?,?)",
        token,
        account,
        now + 3600000,
      );
      if (link) {
        this.signOut(link);
      }
    });
    return account;
  }

  signOut(token: string) {
    this.sql.exec("DELETE FROM sessions WHERE token=?", token);
  }
}
