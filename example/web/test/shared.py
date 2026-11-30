# /// script
# requires-python = ">=3.11"
# dependencies = ["playwright==1.64.1"]
# ///

"""Exercise the shared document in Chrome and a native GPUI window."""

import json
import subprocess
from contextlib import contextmanager
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Thread

from playwright.sync_api import expect, sync_playwright


def gpui_test_binary() -> str:
    build = subprocess.run(
        [
            "cargo",
            "test",
            "--locked",
            "--manifest-path",
            "example/gpui/Cargo.toml",
            "--features",
            "sync",
            "--test",
            "editing",
            "--no-run",
            "--message-format=json",
        ],
        check=True,
        capture_output=True,
        text=True,
    )
    for line in build.stdout.splitlines():
        artifact = json.loads(line)
        if artifact.get("target", {}).get("name") == "editing" and artifact.get(
            "executable"
        ):
            return artifact["executable"]
    raise RuntimeError("Could not locate GPUI test executable")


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
    native = gpui_test_binary()
    handler = partial(SimpleHTTPRequestHandler, directory="target/example-sync")
    with (
        TemporaryDirectory() as directory,
        running(
            [
                "target/debug/examples/sync_relay",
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
            with (
                sync_playwright() as playwright,
                running([native, "--shared", address]) as gpui,
            ):
                browser = playwright.chromium.launch(channel="chrome")
                page = browser.new_page()
                page.goto(
                    f"http://127.0.0.1:{server.server_port}/?relay=ws://{address}"
                )
                expect(page.locator("#draft-status")).to_have_text(
                    "Shared document · Connected"
                )
                assert gpui.stdout is not None
                for line in gpui.stdout:
                    if line.strip() == "GPUI subscribed":
                        break
                else:
                    raise RuntimeError("GPUI exited before subscribing")

                page.locator("#editor").press_sequentially("Web")

                editor = page.locator("#editor")
                expect(editor).to_have_text("Web + GPUI")
                page.reload()
                expect(editor).to_have_text("Web + GPUI")
                editor.press("Control+End")
                page.keyboard.insert_text(" ✓")
                assert gpui.wait(timeout=20) == 0
                browser.close()
        finally:
            server.shutdown()


if __name__ == "__main__":
    main()
