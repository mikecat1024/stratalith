# /// script
# requires-python = ">=3.11"
# dependencies = ["playwright==1.64.1"]
# ///

"""Exercise the shared document in two independent browser sessions."""

import subprocess
from contextlib import contextmanager
from functools import partial
from http.server import SimpleHTTPRequestHandler
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Thread

from assets import AssetServer
from playwright.sync_api import Page, expect, sync_playwright


@contextmanager
def running(command: list[str]):
    with subprocess.Popen(
        command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True
    ) as child:
        try:
            yield child
        finally:
            if child.poll() is None:
                child.terminate()


def check_remote_markdown(first: Page, second: Page) -> None:
    source = second.get_by_role("button", name="Markdown source")
    source.click()

    first.locator("#editor").press_sequentially("Web")

    expect(second.locator("#source")).to_have_text("# Web")
    expect(second.locator("#editor")).to_be_hidden()
    source.click()
    expect(second.locator("#editor")).to_have_text("Web")


def check_shared_version_restore(first: Page, second: Page, move_to_end: str) -> None:
    first.locator("#history-open").click()
    expect(first.locator("#history-copy")).to_be_hidden()
    first.locator("#history-save").click()
    first.locator("#version-name").fill("Local milestone")
    first.locator("#version-confirm").click()
    expect(first.locator("#history-select option:checked")).to_have_text(
        "Local milestone"
    )
    expect(first.locator("#history-summary")).to_have_text("0 changes")
    second.locator("#history-open").click()
    expect(second.locator("#history-select")).to_be_hidden()
    second.keyboard.press("Escape")

    second.locator("#editor").evaluate(move_to_end)
    second.keyboard.insert_text(" newer")

    expect(first.locator("#history-message")).to_contain_text("note changed")
    expect(first.locator("#history-restore")).to_be_disabled()
    first.keyboard.press("Escape")
    expect(first.locator("#editor")).to_have_text("Web + Web ✓ newer")
    first.locator("#history-open").click()
    first.locator("#history-select").select_option(label="Local milestone")
    expect(first.locator("#history-summary")).to_have_text("1 change")
    first.locator("#history-restore").click()
    expect(first.locator("#history-message")).to_contain_text("shared note")
    first.locator("#history-restore").click()
    expect(second.locator("#editor")).to_have_text("Web + Web ✓")
    first.keyboard.press("Control+z")
    expect(second.locator("#editor")).to_have_text("Web + Web ✓ newer")
    first.keyboard.press("Control+Shift+z")
    expect(second.locator("#editor")).to_have_text("Web + Web ✓")


def check_offline_reload(first: Page, second: Page, move_to_end: str) -> None:
    sender = first.locator("#editor")
    receiver = second.locator("#editor")
    first.get_by_role("button", name="Pause sync").click()
    sender.evaluate(move_to_end)
    first.keyboard.insert_text(" offline")
    expect(first.locator("#draft-status")).to_have_text("Saved locally")

    first.reload()

    expect(sender).to_have_text("Web + Web ✓ offline")
    expect(receiver).to_have_text("Web + Web ✓")

    first.get_by_role("button", name="Resume sync").click()

    expect(receiver).to_have_text("Web + Web ✓ offline")
    expect(first.locator("#draft-status")).to_have_text("Shared document · Connected")


def check_unavailable_relay(
    first: Page, second: Page, move_to_end: str, command: list[str]
) -> None:
    sender = first.locator("#editor")
    status = first.locator("#draft-status")
    expect(status).to_contain_text("Disconnected")
    sender.evaluate(move_to_end)
    first.keyboard.insert_text(" pending")
    expect(status).to_contain_text("Disconnected")

    first.reload()

    expect(sender).to_have_text("Web + Web ✓ offline pending")
    expect(second.locator("#editor")).to_have_text("Web + Web ✓ offline")

    with running(command) as restarted:
        assert restarted.stdout is not None
        assert restarted.stdout.readline().startswith("Listening on ws://")

        expect(status).to_have_text("Shared document · Connected")
        expect(second.locator("#editor")).to_have_text("Web + Web ✓ offline pending")
        check_paged_backfill(first, second, move_to_end)


def check_paged_backfill(first: Page, second: Page, move_to_end: str) -> None:
    sender = first.locator("#editor")
    receiver = second.locator("#editor")
    first.get_by_role("button", name="Pause sync").click()
    sender.evaluate(move_to_end)
    suffix = "abcd" * 130
    sender.press_sequentially(suffix)
    expected = "Web + Web ✓ offline pending" + suffix
    expect(first.locator("#draft-status")).to_have_text("Saved locally")
    first.reload()
    expect(sender).to_have_text(expected)
    expect(receiver).to_have_text("Web + Web ✓ offline pending")

    first.get_by_role("button", name="Resume sync").click()

    expect(receiver).to_have_text(expected, timeout=15000)
    browser = first.context.browser
    assert browser is not None
    with browser.new_page(locale="en-US") as fresh:
        fresh.goto(first.url)
        fresh.get_by_role("button", name="Join demo").click()
        expect(fresh.locator("#editor")).to_have_text(expected, timeout=15000)
        check_delete_shared_note(fresh, second, expected)


def check_delete_shared_note(page: Page, peer: Page, expected: str) -> None:
    page.locator(".note-row").hover()
    page.get_by_role("button", name="Delete note").click()
    dialog = page.get_by_role("dialog")
    expect(dialog).to_contain_text("The shared copy stays on the server.")

    dialog.get_by_role("button", name="Delete").click()

    expect(dialog).to_be_hidden()
    expect(page.locator("#editor")).to_be_focused()
    expect(page.locator("#editor")).to_have_text("")
    page.reload()
    expect(page.locator("#draft-status")).to_have_text("Shared document · Connected")
    expect(page.locator("#editor")).to_have_text("")
    peer.reload()
    expect(peer.locator("#draft-status")).to_have_text("Shared document · Connected")
    expect(peer.locator("#editor")).to_have_text(expected)


def main() -> None:
    handler = partial(SimpleHTTPRequestHandler, directory="target/example-sync")
    with (
        TemporaryDirectory() as directory,
        running(
            [
                "target/debug/deltalith-relay",
                "127.0.0.1:0",
                str(Path(directory) / "sync.sqlite3"),
            ]
        ) as relay,
        AssetServer(("127.0.0.1", 0), handler) as server,
    ):
        assert relay.stdout is not None
        banner = relay.stdout.readline()
        assert banner.startswith("Listening on ws://"), banner
        address = banner.split()[2].removeprefix("ws://")
        Thread(target=server.serve_forever, daemon=True).start()
        try:
            with sync_playwright() as playwright:
                browser = playwright.chromium.launch(channel="chrome")
                first = browser.new_page(locale="en-US")
                second = browser.new_page(locale="en-US")
                for page in (first, second):
                    page.goto(
                        f"http://127.0.0.1:{server.server_port}/?relay=ws://{address}"
                    )
                    expect(page.locator("#demo-host")).to_have_text(address)
                    page.get_by_role("button", name="Join demo").click()
                    expect(page.locator("#draft-status")).to_have_text(
                        "Shared document · Connected"
                    )
                move_to_end = """element => {
                    element.focus();
                    const selection = document.getSelection();
                    selection.selectAllChildren(element);
                    selection.collapseToEnd();
                }"""
                sender = first.locator("#editor")
                receiver = second.locator("#editor")
                check_remote_markdown(first, second)

                receiver.evaluate(move_to_end)
                second.keyboard.insert_text(" + Web")

                expect(sender).to_have_text("Web + Web")

                first.reload()

                expect(sender).to_have_text("Web + Web")
                expect(first.locator("#draft-status")).to_have_text(
                    "Shared document · Connected"
                )

                sender.evaluate(move_to_end)
                first.keyboard.insert_text(" ✓")

                expect(receiver).to_have_text("Web + Web ✓")

                check_shared_version_restore(first, second, move_to_end)
                check_offline_reload(first, second, move_to_end)
                relay.terminate()
                relay.wait(timeout=5)
                check_unavailable_relay(
                    first,
                    second,
                    move_to_end,
                    [
                        "target/debug/deltalith-relay",
                        address,
                        str(Path(directory) / "sync.sqlite3"),
                    ],
                )
                browser.close()
        finally:
            server.shutdown()


if __name__ == "__main__":
    main()
