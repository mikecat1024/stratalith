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

from playwright.sync_api import Page, expect, sync_playwright


def check_markdown_download(page: Page, url: str) -> None:
    page.goto(url)
    heading = page.get_by_role("heading", level=1)
    expect(heading).to_have_text("Field notes")
    heading.evaluate("(node) => document.getSelection().selectAllChildren(node)")
    page.keyboard.insert_text("旅の記録")
    expect(heading).to_have_text("旅の記録")
    heading.evaluate("(node) => document.getSelection().selectAllChildren(node)")

    with page.expect_download() as event:
        page.get_by_role("button", name="Export Markdown").click()
    download = event.value
    contents = download.path().read_text(encoding="utf-8")

    assert download.suggested_filename == "document.md"
    assert contents.startswith("# 旅の記録\n\n> Take the scenic route.\n")
    assert "**one more stop**" in contents
    assert contents.endswith("- Pack a camera\n")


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
                with browser.new_context() as context:
                    check_markdown_download(
                        context.new_page(), f"http://127.0.0.1:{server.server_port}/"
                    )
                browser.close()
        finally:
            server.shutdown()


if __name__ == "__main__":
    main()
