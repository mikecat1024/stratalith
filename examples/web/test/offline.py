from collections.abc import Generator
from contextlib import contextmanager
from functools import partial
from http.server import SimpleHTTPRequestHandler
from pathlib import Path
from shutil import copytree
from tempfile import TemporaryDirectory
from threading import Thread

from assets import AssetServer
from playwright.sync_api import Browser, Page, expect


@contextmanager
def serve_bundle(assets: Path) -> Generator[str, None, None]:
    handler = partial(SimpleHTTPRequestHandler, directory=str(assets.parent))
    with AssetServer(("127.0.0.1", 0), handler) as server:
        Thread(target=server.serve_forever, daemon=True).start()
        try:
            yield f"http://127.0.0.1:{server.server_port}/{assets.name}/"
        finally:
            server.shutdown()


def check_offline_reopen(page: Page, url: str) -> None:
    page.goto(url)
    expect(page.locator("#offline")).to_have_attribute("data-state", "ready")
    page.locator("#new-note").click()
    expect(page.locator("#editor")).to_be_empty()
    page.keyboard.insert_text("旅の記録")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    context = page.context
    context.set_offline(True)
    page.close()
    reopened = context.new_page()

    response = reopened.goto(url)
    expect(reopened.locator("#editor")).to_have_text("旅の記録")
    reopened.keyboard.press("End")
    reopened.keyboard.insert_text(" その二")
    expect(reopened.locator("#draft-status")).to_have_text("Saved locally")
    reopened.reload()

    assert response is not None and response.from_service_worker
    expect(reopened.locator("#editor")).to_have_text("旅の記録 その二")
    expect(reopened.locator("#offline")).to_have_attribute("data-state", "ready")
    reopened.locator("#search").fill("scenic route")
    expect(reopened.locator("#notes mark")).to_have_text("scenic route")
    with reopened.expect_download() as export:
        reopened.locator("#save").click()
    assert export.value.path().read_text().strip() == "# 旅の記録 その二"


def check_storage_blocked(page: Page, url: str) -> None:
    page.add_init_script("delete Navigator.prototype.serviceWorker")
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")

    page.locator("#new-note").click()
    expect(page.locator("#editor")).to_be_empty()
    page.keyboard.insert_text("Editing still works")

    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    expect(page.locator("#offline")).to_have_attribute("data-state", "unavailable")
    expect(page.locator("#offline-retry")).to_be_hidden()


def check_incomplete_install(page: Page, url: str, assets: Path) -> None:
    icon = assets / "mark.svg"
    original = icon.read_bytes()
    icon.write_bytes(original + b"\n")
    page.goto(url)
    expect(page.locator("#offline")).to_have_attribute("data-state", "error")
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    page.locator("#device").click()
    icon.write_bytes(original)

    page.locator("#offline-retry").click()

    expect(page.locator("#offline")).to_have_attribute("data-state", "ready")
    expect(page.locator("#offline-retry")).to_be_hidden()


def check_bundle_scope(page: Page, url: str) -> None:
    page.goto(url)
    expect(page.locator("#offline")).to_have_attribute("data-state", "ready")
    page.wait_for_function("navigator.serviceWorker.controller !== null")

    requests = page.evaluate(
        """async () => {
            await fetch("./mark.svg?note=private");
            const keys = await caches.keys();
            const lists = await Promise.all(keys.map(async key =>
                (await (await caches.open(key)).keys()).map(req => req.url)));
            return lists.flat();
        }"""
    )

    assert url + "stratalith.wasm" in requests
    assert url + "mark.svg" in requests
    assert url + "contracts.html" not in requests
    assert url + "stratalith-commonmark.wasm" not in requests
    assert all(item.startswith(url) and "?" not in item for item in requests)


def check_update_preserves_editor(page: Page, url: str, assets: Path) -> None:
    page.goto(url)
    expect(page.locator("#offline")).to_have_attribute("data-state", "ready")
    page.wait_for_function("navigator.serviceWorker.controller !== null")
    page.evaluate("async () => { await caches.open('another-app'); }")
    editor = page.locator("#editor")
    page.locator("#new-note").click()
    expect(editor).to_be_empty()
    page.keyboard.insert_text("Current draft")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    worker = assets / "offline-worker.js"
    worker.write_text(
        worker.read_text().replace("const version = ", "const version = 'next-' + ", 1)
    )

    page.evaluate(
        "async () => { await (await navigator.serviceWorker.ready).update(); }"
    )
    expect(page.locator("#offline")).to_have_attribute("data-state", "update")
    page.keyboard.insert_text(" continues")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    context = page.context
    page.close()
    reopened = context.new_page()
    reopened.goto(url + "index.html")

    expect(reopened.locator("#editor")).to_have_text("Current draft continues")
    expect(reopened.locator("#offline")).to_have_attribute("data-state", "ready")
    entries = reopened.evaluate("caches.keys()")
    assert "another-app" in entries
    assert len(entries) == 2
    assert any("next-" in name for name in entries)


def check_offline(browser: Browser, assets: Path) -> None:
    with TemporaryDirectory() as directory:
        local = copytree(assets, Path(directory) / "notes")
        with serve_bundle(local) as url:
            for check in (
                check_offline_reopen,
                check_storage_blocked,
                check_bundle_scope,
                partial(check_incomplete_install, assets=local),
                partial(check_update_preserves_editor, assets=local),
            ):
                with browser.new_context(locale="en-US") as context:
                    check(context.new_page(), url)
