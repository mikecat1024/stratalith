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

from playwright.sync_api import expect, sync_playwright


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
                sender = first.locator("#editor")
                receiver = second.locator("#editor")

                sender.press_sequentially("Web")

                expect(receiver).to_have_text("Web")

                receiver.press("Control+End")
                second.keyboard.insert_text(" + Web")

                expect(sender).to_have_text("Web + Web")

                first.reload()

                expect(sender).to_have_text("Web + Web")
                expect(first.locator("#draft-status")).to_have_text(
                    "Shared document · Connected"
                )

                sender.press("Control+End")
                first.keyboard.insert_text(" ✓")

                expect(receiver).to_have_text("Web + Web ✓")
                browser.close()
        finally:
            server.shutdown()


if __name__ == "__main__":
    main()
