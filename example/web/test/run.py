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


def check_autosave(page: Page, url: str) -> None:
    page.goto(url)
    heading = page.get_by_role("heading", level=1)
    heading.evaluate("(node) => document.getSelection().selectAllChildren(node)")
    page.keyboard.insert_text("自動保存")
    page.keyboard.press("Enter")
    page.keyboard.insert_text("取り消す")
    page.keyboard.press("Control+z")
    expect(page.get_by_text("Saved locally", exact=True)).to_be_visible()

    page.reload()

    expect(heading).to_have_text("自動保存")
    expect(page.locator("#editor > h1 + p")).to_have_text("")
    page.keyboard.insert_text("再開")
    expect(page.locator("#editor > h1 + p")).to_have_text("再開")


def check_notes(page: Page, url: str) -> None:
    page.goto(url)
    notes = page.get_by_role("navigation", name="Notes")
    expect(notes.get_by_role("button", name="Field notes")).to_be_visible()
    notes.get_by_role("button", name="New note").click()
    editor = page.locator("#editor")
    expect(notes.get_by_role("button", name="Untitled")).to_have_attribute(
        "aria-current", "page"
    )
    page.keyboard.type("# ")
    page.keyboard.insert_text("Meeting notes")
    page.keyboard.press("Enter")
    page.keyboard.insert_text("Follow up tomorrow.")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")

    notes.get_by_role("button", name="Field notes").click()
    expect(editor.locator("h1")).to_have_text("Field notes")
    page.reload()
    notes.get_by_role("button", name="Meeting notes").click()
    expect(editor.locator("h1")).to_have_text("Meeting notes")
    expect(editor.locator("p")).to_have_text("Follow up tomorrow.")
    editor.locator("h1").evaluate(
        "(node) => document.getSelection().selectAllChildren(node)"
    )
    page.keyboard.insert_text("Meeting follow-up")
    expect(notes.get_by_role("button", name="Meeting follow-up")).to_have_attribute(
        "aria-current", "page"
    )


def check_stale_tab_preserves_saved_edits(page: Page, url: str) -> None:
    page.goto(url)
    stale = page.context.new_page()
    stale.goto(url)
    select_heading = "(node) => document.getSelection().selectAllChildren(node)"
    stale.get_by_role("heading", level=1).evaluate(select_heading)
    page.get_by_role("heading", level=1).evaluate(select_heading)
    page.keyboard.insert_text("先に保存した編集")
    expect(page.get_by_text("Saved locally", exact=True)).to_be_visible()

    stale.keyboard.insert_text("別のタブの編集")

    expect(stale.locator("#draft-status")).to_contain_text(
        "Another tab changed the draft"
    )
    page.reload()
    expect(page.get_by_role("heading", level=1)).to_have_text("先に保存した編集")
    stale.close()


def check_caret_navigation(page: Page, url: str) -> None:
    page.context.grant_permissions(["clipboard-read", "clipboard-write"])
    page.goto(url)
    editor = page.locator("#editor")
    editor.locator("h1").wait_for()
    editor.focus()
    editor.evaluate("(node) => getSelection().selectAllChildren(node)")
    page.evaluate(
        "(text) => navigator.clipboard.writeText(text)",
        "# a **👍🏽b**\n\n- c\n  1. d\n\n> e\n\n```\nf\n```",
    )
    page.keyboard.press("Control+v")
    bold = editor.locator("strong")
    expect(bold).to_have_text("👍🏽b")
    bold.evaluate("(node) => getSelection().collapse(node.firstChild, 4)")

    page.keyboard.press("Shift+ArrowLeft")
    assert page.evaluate("getSelection().toString()") == "👍🏽"
    page.keyboard.press("ArrowRight")
    assert page.evaluate("getSelection().focusOffset") == 4

    parent = editor.locator("ul > li > p")
    parent.evaluate("(node) => getSelection().collapse(node.firstChild, 0)")
    for key, target in (
        ("ArrowDown", "d"),
        ("ArrowDown", "e"),
        ("ArrowDown", "f\n"),
        ("ArrowUp", "e"),
        ("ArrowUp", "d"),
    ):
        page.keyboard.press(key)
        assert page.evaluate("getSelection().focusNode.textContent") == target

    page.keyboard.press("Home")
    page.keyboard.press("Shift+End")
    assert page.evaluate("getSelection().toString()") == "d"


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
                for check in (
                    check_markdown_download,
                    check_autosave,
                    check_notes,
                    check_stale_tab_preserves_saved_edits,
                    check_caret_navigation,
                ):
                    with browser.new_context() as context:
                        check(
                            context.new_page(),
                            f"http://127.0.0.1:{server.server_port}/",
                        )
                browser.close()
        finally:
            server.shutdown()


if __name__ == "__main__":
    main()
