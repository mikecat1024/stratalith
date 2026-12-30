# /// script
# requires-python = ">=3.11"
# dependencies = ["playwright==1.64.1"]
# ///

"""Exercise the shared document in two independent browser sessions."""

import subprocess
from contextlib import contextmanager
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Thread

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
    with browser.new_page() as fresh:
        fresh.goto(first.url)
        expect(fresh.locator("#editor")).to_have_text(expected, timeout=15000)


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
        ThreadingHTTPServer(("127.0.0.1", 0), handler) as server,
    ):
        assert relay.stdout is not None
        banner = relay.stdout.readline()
        assert banner.startswith("Listening on ws://"), banner
        address = banner.split()[2].removeprefix("ws://")
        Thread(target=server.serve_forever, daemon=True).start()
        try:
            with sync_playwright() as playwright:
                browser = playwright.chromium.launch(channel="chrome")
                first = browser.new_page()
                second = browser.new_page()
                for page in (first, second):
                    page.goto(
                        f"http://127.0.0.1:{server.server_port}/?relay=ws://{address}"
                    )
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

                sender.press_sequentially("Web")

                expect(receiver).to_have_text("Web")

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
