# /// script
# requires-python = ">=3.11"
# dependencies = [
#     "playwright==1.64.1",
# ]
# ///

from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from threading import Thread

from playwright.sync_api import expect, sync_playwright


def main() -> None:
    assets = Path(__file__).resolve().parents[3] / "target" / "example-test"
    handler = partial(SimpleHTTPRequestHandler, directory=str(assets))
    with ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
        Thread(target=server.serve_forever, daemon=True).start()
        try:
            with sync_playwright() as playwright:
                browser = playwright.chromium.launch(channel="chrome")
                page = browser.new_page()
                page.goto(f"http://127.0.0.1:{server.server_port}/contracts.html")
                expect(page.locator("body")).to_have_text("PASS", timeout=30_000)
                browser.close()
        finally:
            server.shutdown()


if __name__ == "__main__":
    main()
