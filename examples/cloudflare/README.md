# Private sync on Cloudflare

This example syncs individual notes between browsers signed into one account.
The local editor and the public demo relay still work independently.

## Local test

Use the repository's Rust toolchain with the Wasm target, Node 24 or later,
Chrome and uv. The project pins the Cloudflare CLI (`cf`), Vite and the
Cloudflare Vite plugin. From the repository root run

```sh
cd examples/cloudflare
npm ci --ignore-scripts
npm run check
node test/oidc.ts
npm run build
npm run dev:test
```

In another terminal run `uv run examples/cloudflare/test/sync.py` from the
repository root. The test entry point issues sessions for arbitrary test IDs.
It runs only under `cf dev --mode test` with ephemeral storage. Stop the dev
server before switching modes.

Vite prepares the Wasm binary and HTML from the shared web example before
serving or bundling the app. Edit `../web/index.html` to change the template.
`npm run build` creates the local Cloudflare Build Output in
`.cloudflare/output/v1`. Keep the Worker name and both SQLite export names
stable when upgrading an installation.

## Google sign-in

For real sign-in, use `npm run dev` and open `http://localhost:8787`.
Register a Google web OAuth client with redirect URI
`http://localhost:8787/api/callback`. Set `GOOGLE_CLIENT_ID`,
`GOOGLE_CLIENT_SECRET` and `IDENTITY_SECRET` in an ignored `.dev.vars`.
Generate the last value with `openssl rand -hex 32` and keep a secure backup.
Changing it breaks the link between returning identities and existing accounts.

For a public installation, set `ORIGIN` in [cloudflare.config.ts](cloudflare.config.ts)
to the exact HTTPS origin without a trailing slash. Register the corresponding
callback and provision the three values as Worker secrets.
Keep test and production storage separate. Only `npm run deploy` publishes
the Worker and assets in the workflow above.
Check the account's Workers plan before publishing. The configuration cannot
enforce a Free subscription or a billing cap. The rate limiter allows 30 API
requests per minute per IP per Cloudflare location. It cannot prevent a
distributed client from exhausting the daily allowance. Consider a WAF rule
on the login endpoints. Do not log callback URLs, cookies or tokens.

## Using private sync

Open **Private sync**, sign in and return to **Private sync**. Save the
random sync key outside the browser before choosing a nickname. Enter the key
again after reloading. Select a local note to upload its entire edit history,
including deleted text, or open a cloud note to download it. Resume each
desired note after reloading. A disconnected tab retries with backoff.
Local drafts remain readable after sign-out. Use a separate browser profile
on shared computers. Deleting a local note leaves its cloud copy intact.

The browser encrypts nicknames, titles and operation batches with AES-256-GCM.
The server sees account and note IDs, sizes, connection times and traffic.
It cannot recover a lost sync key. Local drafts are stored in plaintext.
Use a trusted host because it serves the code that handles the key.

## Switching login providers

Google receives an OpenID Connect request for `openid` alone. The Worker
verifies the returned ID token and derives an HMAC of the issuer and subject.
The directory maps that identifier to a random account UUID. Only the UUID
selects the account's SQLite-backed Durable Object. The nonce, session and
sync key have independent lifetimes.

To change providers, keep both available during migration. Add the new
provider's verification alongside [google.ts](google.ts) with a distinct
callback, bind the selected provider to the login flow, and pass its verified
issuer and subject through the same directory. While signed in with the old
provider, link the new identity within five minutes. Verify access from a new
browser before retiring the old provider. The example supports linking a
second Google login. It rejects identities owned by another account.
There is no automatic recovery if the only provider disappears before linking.
Moving off Cloudflare also requires transferring the directory and note stores.

## Limits

The test configuration caps the directory at 256 identities including linked
logins. Each account gets up to 64 notes, eight WebSockets and a soft 8 MiB
SQLite limit. Each socket accepts 120 batches per minute and 256 KiB per
message. A single encoded edit over 180,000 characters pauses upload.
The Worker replays the whole encrypted history on reconnect. There is no
cloud deletion, compaction, team sharing or automatic key recovery yet.
This is a prototype for small private notebooks.
