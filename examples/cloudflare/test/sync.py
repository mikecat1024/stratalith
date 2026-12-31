# /// script
# requires-python = ">=3.11"
# dependencies = [
#     "playwright==1.64.1",
# ]
# ///
"""Verify encrypted note sharing with the local Worker fixture."""

from uuid import uuid4

from playwright.sync_api import Browser, Page, expect, sync_playwright

ORIGIN = "http://localhost:8787"


def session_page(browser: Browser, user: str) -> Page:
    page = browser.new_page()
    page.request.get(f"{ORIGIN}/api/test?user={user}")
    return page


def check_sync(browser: Browser) -> None:
    user = uuid4().hex
    first = session_page(browser, user)
    first.goto(ORIGIN)
    title = first.locator("#editor h1").inner_text()
    first.locator("#cloud").click()
    key = first.get_by_placeholder("Your new sync key").input_value()
    first.get_by_placeholder("Nickname").fill("Writer")
    first.get_by_text("I saved my key", exact=False).click()
    first.get_by_text("Sync this note", exact=False).click()
    expect(first.locator("#draft-status")).to_contain_text("Synced")
    second = session_page(browser, user)
    second.goto(ORIGIN)
    second.locator("#cloud").click()
    second.get_by_placeholder("Sync key").fill(key)
    second.get_by_text("Unlock notes").click()
    second.locator("#cloud-body").get_by_text(title, exact=True).click()
    expect(second.locator("#draft-status")).to_contain_text("Synced")

    first.locator("#editor h1").click()
    first.keyboard.insert_text("example")

    expect(second.locator("#editor h1")).to_contain_text("example")
    check_resume(first, second)


def check_resume(first: Page, second: Page) -> None:
    first.locator("#cloud").click()
    first.get_by_text("Pause sync for this note").click()
    first.locator("#editor h1").click()
    first.keyboard.insert_text("offline")
    expect(first.locator("#draft-status")).to_have_attribute("data-state", "saved")
    expect(second.locator("#editor h1")).not_to_contain_text("offline")

    first.locator("#cloud").click()
    first.get_by_text("Resume sync for this note").click()

    expect(second.locator("#editor h1")).to_contain_text("offline")


def check_isolation(browser: Browser) -> None:
    first = session_page(browser, uuid4().hex)
    second = session_page(browser, uuid4().hex)
    account = first.request.get(f"{ORIGIN}/api/session").json()["account"]

    response = second.request.get(f"{ORIGIN}/api/notes?account={account}")

    assert response.status == 403


def check_link(browser: Browser) -> None:
    page = session_page(browser, uuid4().hex)
    account = page.request.get(f"{ORIGIN}/api/session").json()["account"]
    replacement = uuid4().hex

    result = page.request.get(f"{ORIGIN}/api/test?link&user={replacement}")
    other = session_page(browser, replacement)

    assert result.ok
    assert other.request.get(f"{ORIGIN}/api/session").json()["account"] == account


def check_link_conflict(browser: Browser) -> None:
    user = uuid4().hex
    session_page(browser, user)
    page = session_page(browser, uuid4().hex)

    result = page.request.get(f"{ORIGIN}/api/test?link&user={user}")

    assert result.status == 409


with sync_playwright() as playwright:
    chrome = playwright.chromium.launch(channel="chrome")
    check_sync(chrome)
    check_isolation(chrome)
    check_link(chrome)
    check_link_conflict(chrome)
    chrome.close()
