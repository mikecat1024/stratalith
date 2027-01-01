# /// script
# requires-python = ">=3.11"
# dependencies = [
#     "playwright==1.64.1",
# ]
# ///

import json
import os
import sys
from functools import partial
from http.server import SimpleHTTPRequestHandler
from pathlib import Path
from threading import Thread

from assets import AssetServer
from offline import check_offline
from playwright.sync_api import Page, Route, expect, sync_playwright


def check_japanese_editor(page: Page, url: str) -> None:
    page.goto(url)
    expect(page.locator("html")).to_have_attribute("lang", "ja")
    expect(page.locator("#editor h1")).to_have_text("海辺の散歩")
    expect(page.locator("#draft-status")).to_have_text("端末に保存済み")
    expect(page.locator("#cover")).to_be_hidden()

    page.get_by_role("button", name="新規ノート").click()
    expect(page.locator("#editor")).to_be_empty()
    expect(page.locator("#editor > h1")).to_be_empty()
    page.keyboard.insert_text("Notes")
    page.keyboard.press("Enter")
    page.keyboard.insert_text("Save version")

    expect(page.locator("#title")).to_have_text("Notes")
    expect(page.locator("#editor > p")).to_have_text("Save version")
    page.get_by_role("button", name="変更履歴").click()
    page.get_by_role("button", name="版を保存").click()
    page.get_by_role("textbox", name="版の名前").fill("Current note")
    page.locator("#version-confirm").click()
    expect(page.locator("#history-select option:checked")).to_have_text("Current note")
    expect(page.locator("#history-summary")).to_have_text("変更0件")


def check_language_switch(page: Page, url: str) -> None:
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    page.get_by_role("button", name="Writing preferences").click()

    page.locator("#show-cover").check()
    page.locator("#ui-language").select_option("ja")
    expect(page.locator("html")).to_have_attribute("lang", "ja")

    expect(page.locator("#editor h1")).to_have_text("Field notes")
    expect(page.locator("#cover")).to_be_visible()
    expect(page.get_by_role("button", name="Markdownで書き出す")).to_be_visible()
    page.get_by_role("button", name="表示設定").click()
    page.locator("#ui-language").select_option("en")
    expect(page.locator("html")).to_have_attribute("lang", "en")
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    expect(page.get_by_role("button", name="Export Markdown")).to_be_visible()


def check_japanese_mobile(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 320, "height": 568})
    page.add_init_script("Object.defineProperty(navigator, 'gpu', {value: undefined})")
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("海辺の散歩")

    page.locator("#ai-open").click()
    expect(page.locator("#ai-state")).to_have_text("この環境では補完を使えません")
    expect(page.locator("#ai-start")).to_be_disabled()
    page.keyboard.press("Escape")
    page.locator("#actions-open").click()
    page.locator("#history-open").click()

    expect(page.locator("#history-heading")).to_have_text("変更履歴")
    expect(page.locator("#history-copy")).to_be_in_viewport()
    assert page.locator("#history-dialog").evaluate(
        "node => node.scrollWidth === node.clientWidth"
    )
    page.keyboard.press("Escape")
    page.locator("#toggle").click()
    page.locator("#device").click()
    save = page.locator("#backup-save")
    expect(save).to_have_text("バックアップを保存")
    expect(save).to_be_in_viewport()
    assert save.evaluate("button => button.offsetHeight < 54")


def check_default_workspace(page: Page, url: str) -> None:
    page.emulate_media(color_scheme="light")
    page.goto(url)
    editor = page.locator("#editor")
    expect(editor.locator("h1")).to_have_text("Field notes")
    expect(page.locator("#cover")).to_be_hidden()
    expect(page.locator("html")).to_have_attribute("data-face", "sans")
    expect(editor).to_have_css("font-size", "16px")
    expect(editor).to_have_css("background-color", "rgb(255, 255, 255)")
    expect(editor).to_have_css("color", "rgb(32, 32, 32)")
    expect(page.locator("#sidebar")).to_have_css(
        "background-color", "rgb(248, 248, 248)"
    )

    page.emulate_media(color_scheme="dark")

    expect(editor).to_have_css("background-color", "rgb(25, 25, 25)")
    expect(editor).to_have_css("color", "rgb(238, 238, 238)")
    expect(page.locator("#sidebar")).to_have_css("background-color", "rgb(20, 20, 20)")


def check_writing_preferences(page: Page, url: str) -> None:
    page.goto(url)
    page.locator("#display-open").click()
    page.locator("#show-cover").check()
    page.keyboard.press("Escape")
    expect(page.locator("#cover")).to_be_visible()
    page.locator("#markdown").click()
    expect(page.locator("#cover")).to_be_hidden()
    original = page.locator("#source").inner_text()
    page.locator("#markdown").click()

    page.locator("#display-open").click()
    page.get_by_text("Dark", exact=True).click()
    page.get_by_text("Book", exact=True).click()
    page.get_by_text("Large", exact=True).click()
    page.locator("#wide-page").check()
    page.keyboard.press("Escape")
    expect(page.locator("#editor")).to_be_focused()
    page.reload()

    expect(page.locator("#editor h1")).to_have_text("Field notes")
    expect(page.locator("html")).to_have_attribute("data-scheme", "dark")
    expect(page.locator("#editor")).to_have_css("color-scheme", "dark")
    expect(page.locator("html")).to_have_attribute("data-face", "book")
    expect(page.locator("html")).to_have_attribute("data-scale", "large")
    expect(page.locator("html")).to_have_attribute("data-wide", "")
    expect(page.locator("#cover")).to_be_visible()
    page.locator("#new-note").click()
    expect(page.locator("#cover")).to_be_hidden()
    page.get_by_role("button", name="Field notes", exact=True).click()
    expect(page.locator("#cover")).to_be_visible()
    page.locator("#cover-hide").click()
    page.reload()
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    expect(page.locator("#cover")).to_be_hidden()
    page.locator("#markdown").click()
    expect(page.locator("#source")).to_have_text(original)


def check_long_note_heading(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 840, "height": 700})
    page.goto(url)
    heading = page.locator("#editor h1")
    heading.evaluate("(node) => document.getSelection().selectAllChildren(node)")

    page.keyboard.insert_text("波打ち際の散歩道" * 12)

    expect(page.locator("#title")).to_contain_text("波打ち際")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    assert page.locator("header").evaluate("header => header.offsetHeight < 80")


def check_reading_order(page: Page, url: str) -> None:
    page.goto(url)
    title = page.get_by_role("heading", level=1)
    expect(title).to_have_count(1)
    expect(title).to_have_text("Field notes")
    page.locator("#search").focus()
    page.keyboard.press("Tab")
    expect(page.locator("#new-note")).to_be_focused()
    page.keyboard.press("Shift+Tab")
    expect(page.locator("#search")).to_be_focused()
    page.keyboard.press("Tab")
    page.keyboard.press("Enter")
    expect(page.locator("#title")).to_have_text("Untitled")
    expect(title).to_be_empty()
    expect(page.locator("#editor")).to_have_accessible_description(
        "Untitled Ready to write"
    )

    page.keyboard.type("Coast")

    expect(page.locator("#editor h1")).to_have_text("Coast")
    expect(title).to_have_count(1)
    expect(page.locator("#title")).to_have_text("Coast")
    page.locator("#markdown").click()
    expect(title).to_have_text("Coast")
    expect(page.locator("#source")).to_have_accessible_description("Coast")
    page.locator("#markdown").click()
    expect(title).to_have_count(1)
    expect(page.locator("#editor")).to_be_focused()


def check_fixed_title(page: Page, url: str) -> None:
    open_blank_note(page, url)
    page.keyboard.insert_text("Notebook")
    page.keyboard.press("Enter")
    page.keyboard.insert_text("First paragraph")
    title = page.locator("#editor > h1")
    title.click()

    page.keyboard.press("Alt+Shift+ArrowDown")

    expect(page.locator("#editor > *")).to_have_text(["Notebook", "First paragraph"])
    expect(page.locator("#editor > h1:first-child")).to_have_text("Notebook")
    expect(page.get_by_role("button", name="Move block")).to_be_hidden()


def check_delete_title_block(page: Page, url: str) -> None:
    paste_document(page, url, "# Notebook\n\nFirst paragraph")
    page.locator("#editor h1").click()
    page.keyboard.press("Escape")

    page.keyboard.press("Delete")

    expect(page.locator("#editor > h1:first-child")).to_be_empty()
    expect(page.locator("#editor > p")).to_have_text("First paragraph")
    expect(page.locator("#title")).to_have_text("Untitled")


def check_blank_title(page: Page, url: str) -> None:
    open_blank_note(page, url)
    page.keyboard.press("Enter")

    page.keyboard.type("# Section")

    expect(page.locator("#editor > h1:first-child")).to_be_empty()
    expect(page.locator("#editor > h2")).to_have_text("Section")
    expect(page.locator("#title")).to_have_text("Untitled")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    page.reload()
    expect(page.locator("#editor h1")).to_have_count(1)
    expect(page.locator("#title")).to_have_text("Untitled")


def check_pasted_titles(page: Page, url: str) -> None:
    markdown = "# Title\n\n# Section\n\n> # Quoted\n\n```\n# Literal\n```"

    paste_document(page, url, markdown)

    expect(page.locator("#editor h1")).to_have_text("Title")
    expect(page.locator("#editor h2")).to_have_text(["Section", "Quoted"])
    expect(page.locator("#editor pre")).to_have_text("# Literal")
    expect(page.locator("#title")).to_have_text("Title")
    page.locator("#markdown").click()
    expect(page.locator("#source")).to_contain_text("## Section\n\n> ## Quoted")


def check_command_selection(page: Page, url: str) -> None:
    open_blank_note(page, url)
    page.keyboard.press("Enter")
    page.keyboard.type("/")
    query = page.get_by_role("combobox", name="Slash command")
    choices = page.get_by_role("listbox", name="Slash command")
    expect(query).to_be_focused()
    assert query.get_attribute("aria-controls") == choices.get_attribute("id")
    active = choices.get_by_role("option", selected=True)
    expect(choices.get_by_text("/h1")).to_have_count(0)
    expect(active).to_contain_text("/h2")
    assert query.get_attribute("aria-activedescendant") == active.get_attribute("id")

    page.keyboard.press("ArrowDown")

    expect(active).to_contain_text("/h3")
    assert query.get_attribute("aria-activedescendant") == active.get_attribute("id")
    query.fill("unknown-command")
    expect(choices.get_by_role("option")).to_be_disabled()
    assert query.get_attribute("aria-activedescendant") is None
    page.keyboard.press("Escape")
    expect(page.locator("#editor")).to_be_focused()


def check_writing_shortcuts(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 360, "height": 780})
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")

    page.keyboard.press("Control+Alt+n")
    expect(page.locator("#editor")).to_be_empty()
    expect(page.locator("#cover")).to_be_hidden()
    page.keyboard.press("Control+/")
    expect(page.locator("#guide-dialog")).to_be_visible()
    page.keyboard.press("Control+Alt+n")
    page.keyboard.press("Escape")
    page.keyboard.press("Control+k")

    expect(page.locator("#search")).to_be_focused()
    expect(page.locator(".note-row")).to_have_count(2)
    page.get_by_role("button", name="Field notes", exact=True).click()
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    expect(page.locator("#cover")).to_be_hidden()
    expect(page.locator("#sidebar")).to_be_hidden()


def check_demo_consent(page: Page, url: str) -> None:
    sockets: list[str] = []
    page.on("websocket", lambda socket: sockets.append(socket.url))
    page.goto(f"{url}?relay=/sync")
    prompt = page.get_by_role("dialog", name="Join the shared demo?")
    expect(prompt).to_contain_text("deleted text")
    expect(prompt.get_by_role("button", name="Open my notes")).to_be_focused()
    expect(page.locator("#editor[contenteditable=true]")).to_have_count(0)

    page.keyboard.press("Escape")

    expect(page.locator("#editor h1")).to_have_text("Field notes")
    expect(page.locator("#demo-notice")).to_be_hidden()
    assert page.url == f"{url}index.html"
    assert sockets == []


def check_invalid_demo(page: Page, url: str) -> None:
    sockets: list[str] = []
    page.on("websocket", lambda socket: sockets.append(socket.url))
    for invalid in (
        "ws://[",
        "javascript:void",
        "wss://name@host.test/",
        "/sync%23part",
        "/first&relay=/other",
    ):
        page.goto(f"{url}?relay={invalid}")
        expect(page.locator("#demo-heading")).to_have_text("Can’t open this demo")
        expect(page.locator("#demo-enter")).to_be_hidden()

        page.get_by_role("button", name="Open my notes").click()

        expect(page.locator("#editor h1")).to_have_text("Field notes")
        expect(page.locator("#demo-notice")).to_be_hidden()
        assert sockets == []


def check_demo_pause(page: Page, url: str) -> None:
    page.goto(f"{url}?relay=/sync")
    page.get_by_role("button", name="Join demo").click()
    expect(page.locator("#demo-notice")).to_contain_text("Shared demo")
    page.get_by_role("button", name="Pause sync").click()
    page.locator("#editor").click()
    page.keyboard.insert_text("Demo edits")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")

    page.reload()

    expect(page.get_by_role("button", name="Resume sync")).to_be_visible()
    expect(page.locator("#editor")).to_have_text("Demo edits")
    expect(page.locator("#demo-notice")).to_contain_text("Shared demo")
    page.goto(f"{url}?relay=/other")
    expect(page.locator("#demo-dialog")).to_be_visible()
    expect(page.locator("#editor[contenteditable=true]")).to_have_count(0)


def check_japanese_demo(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 320, "height": 480})
    page.goto(f"{url}?relay=/demo")
    button = page.get_by_role("button", name="デモに参加", exact=True)
    expect(button).to_be_visible()
    assert button.evaluate(
        """(button) => button.getBoundingClientRect().bottom <=
            button.closest("dialog").getBoundingClientRect().bottom"""
    )

    button.click()

    expect(page.locator("#demo-notice")).to_contain_text("共有デモ")
    expect(page.locator("#editor[contenteditable=true]")).to_be_empty()
    assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
    assert page.locator("header").evaluate("node => node.offsetHeight < 145")
    page.get_by_role("link", name="自分のノートを開く").click()
    expect(page.locator("#editor h1")).to_have_text("海辺の散歩")


def check_workspace_isolation(page: Page, url: str) -> None:
    page.goto(url)
    heading = page.get_by_role("heading", level=1)
    heading.evaluate("(node) => document.getSelection().selectAllChildren(node)")
    page.keyboard.insert_text("Private draft")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")

    page.goto(f"{url}?relay=/demo")
    page.get_by_role("button", name="Join demo").click()
    expect(page.locator("#editor[contenteditable=true]")).to_be_empty()
    page.locator("#editor").click()
    page.keyboard.insert_text("Demo draft")
    expect(page.locator("#editor")).to_have_text("Demo draft")
    page.get_by_role("link", name="Open my notes").click()

    expect(heading).to_have_text("Private draft")
    expect(page.locator("#sync")).to_be_hidden()
    expect(page.locator("#demo-notice")).to_be_hidden()


def check_without_webgpu(page: Page, url: str) -> None:
    page.add_init_script("Object.defineProperty(navigator, 'gpu', {value: undefined})")
    page.goto(url)

    page.locator("#ai-open").click()

    expect(page.locator("#ai-start")).to_be_disabled()
    expect(page.locator("#ai-detail")).to_contain_text("WebGPU")


def suggestion_device(
    page: Page, worker: str, *, cores: int = 8, memory: int = 8
) -> None:
    page.add_init_script(
        f"""
        Object.defineProperties(navigator, {{
            gpu: {{value: {{}}}},
            hardwareConcurrency: {{value: {cores}}},
            deviceMemory: {{value: {memory}}}
        }})
        """
    )
    page.route(
        "**/completion-worker.js",
        lambda route: route.fulfill(content_type="text/javascript", body=worker),
    )


def enable_suggestions(page: Page, url: str, worker: str, markdown: str = "") -> None:
    suggestion_device(page, worker)
    if markdown:
        paste_document(page, url, markdown)
    else:
        page.goto(url)
    page.locator("#ai-open").click()
    page.locator("#ai-start").click()


def check_suggestion_failure(page: Page, url: str) -> None:
    enable_suggestions(page, url, "postMessage({type:'failed'})")
    expect(page.locator("#ai-state")).to_have_text("Suggestions stopped")
    page.locator("#ai-close").click()

    page.locator("#new-note").click()
    expect(page.locator("#editor")).to_be_empty()
    page.keyboard.insert_text("引き続き編集")

    expect(page.locator("#editor")).to_have_text("引き続き編集")
    page.reload()
    expect(page.locator("#ai-open")).to_be_visible()
    expect(page.locator("#ai-state")).to_have_text("Off")


def check_manual_device_default(
    page: Page, url: str, *, cores: int, memory: int
) -> None:
    suggestion_device(page, "postMessage({type:'ready'})", cores=cores, memory=memory)
    page.goto(url)
    page.locator("#ai-open").click()
    expect(page.locator("#ai-manual")).to_be_checked()
    expect(page.locator("#ai-remember")).not_to_be_checked()
    expect(page.locator("#ai-detail")).to_contain_text("reduce GPU use")

    page.locator("#ai-start").click()
    expect(page.locator("#ai-state")).to_have_text("Manual")
    page.locator("#ai-manual").uncheck()
    expect(page.locator("#ai-state")).to_have_text("Ready")
    page.reload()

    expect(page.locator("#editor h1")).to_be_visible()
    expect(page.locator("#ai-state")).to_have_text("Off")
    expect(page.locator("#ai-manual")).to_be_checked()


def check_discard_suggestion_preference(page: Page, url: str) -> None:
    enable_suggestions(page, url, "postMessage({type:'ready'})")
    expect(page.locator("#ai-state")).to_have_text("Ready")

    page.locator("#ai-remember").uncheck()
    page.locator("#ai-close").click()
    expect(page.locator("#editor")).to_be_focused()
    expect(page.locator("#ai-state")).to_have_text("Ready")
    page.reload()

    expect(page.locator("#editor h1")).to_be_visible()
    expect(page.locator("#ai-state")).to_have_text("Off")


def check_interrupted_suggestion_download(page: Page, url: str) -> None:
    enable_suggestions(page, url, "postMessage({type:'progress',percent:12})")
    expect(page.locator("#ai-progress")).to_have_attribute("value", "12")

    page.locator("#ai-manual").check()
    page.reload()

    expect(page.locator("#editor h1")).to_be_visible()
    expect(page.locator("#ai-state")).to_have_text("Off")


def check_metered_suggestions(page: Page, url: str) -> None:
    enable_suggestions(page, url, "postMessage({type:'ready'})")
    expect(page.locator("#ai-state")).to_have_text("Ready")
    page.add_init_script(
        "Object.defineProperty(navigator, 'connection', {value: {saveData: true}})"
    )

    page.reload()
    page.locator("#ai-open").click()

    expect(page.locator("#ai-state")).to_have_text("Off")
    expect(page.locator("#ai-detail")).to_contain_text("Data saver")
    expect(page.locator("#ai-remember")).to_be_checked()
    expect(page.locator("#ai-start")).to_be_enabled()


def check_unavailable_adapter(page: Page, url: str) -> None:
    enable_suggestions(page, url, "postMessage({type:'unavailable'})")
    expect(page.locator("#ai-state")).to_have_text("Unavailable on this device")
    expect(page.locator("#ai-options")).to_be_hidden()

    page.reload()

    expect(page.locator("#editor h1")).to_be_visible()
    expect(page.locator("#ai-state")).to_have_text("Off")


def check_restore_suggestions(page: Page, url: str) -> None:
    enable_suggestions(page, url, "postMessage({type:'ready'})")
    expect(page.locator("#ai-state")).to_have_text("Ready")
    page.locator("#ai-manual").check()

    page.reload()

    expect(page.locator("#ai-state")).to_have_text("Manual")
    expect(page.locator("#ai-manual")).to_be_checked()


def check_restore_automatic_suggestions(page: Page, url: str) -> None:
    start_inline_completion(
        page,
        url,
        "self.onmessage = () => postMessage({type:'result', text:' world'});",
    )

    page.reload()
    expect(page.locator("#ai-state")).to_have_text("Ready")
    page.locator("#new-note").click()
    # The reopened draft can already be empty while the new note is loading.
    expect(page.locator("#editor")).to_be_focused()
    expect(page.locator("#editor")).to_be_empty()
    page.keyboard.insert_text("Hello")

    expect(page.locator("#ai-hint")).to_have_text(" world")


def check_suggestion_recovery(page: Page, url: str) -> None:
    start_inline_completion(
        page, url, "self.onmessage = () => postMessage({type:'failed'});"
    )
    page.route(
        "**/completion-worker.js",
        lambda route: route.fulfill(
            content_type="text/javascript",
            body="""
            self.onmessage = () => postMessage({type:'result', text:' again'});
            postMessage({type:'ready'});
            """,
        ),
    )

    with page.expect_event("worker"):
        page.keyboard.insert_text("Hello")
    expect(page.locator("#ai-state")).to_have_text("Ready")
    page.keyboard.press("Alt+/")

    expect(page.locator("#ai-hint")).to_have_text(" again")


def check_keep_automatic_suggestions(page: Page, url: str) -> None:
    start_inline_completion(
        page,
        url,
        """
        self.onmessage = () => setTimeout(
            () => postMessage({type:'result', text:' world'}), 1300
        );
        """,
    )

    page.keyboard.insert_text("Hello")
    expect(page.locator("#ai-hint")).to_be_visible()

    expect(page.locator("#ai-manual")).not_to_be_checked()
    expect(page.locator("#ai-state")).to_have_text("Ready")


def check_suggestions_stay_off(page: Page, url: str) -> None:
    enable_suggestions(page, url, "postMessage({type:'ready'})")
    expect(page.locator("#ai-state")).to_have_text("Ready")
    page.locator("#ai-start").click()

    page.reload()

    expect(page.locator("#editor h1")).to_be_visible()
    expect(page.locator("#ai-state")).to_have_text("Off")


def check_local_model_completion(page: Page, url: str) -> None:
    page.goto(url)
    page.locator("#ai-open").click()
    page.locator("#ai-start").click()
    expect(page.locator("#ai-open")).to_have_attribute(
        "data-mode", "ready", timeout=180_000
    )
    page.locator("#ai-manual").uncheck()
    page.locator("#ai-close").click()
    page.locator("#new-note").click()
    editor = page.locator("#editor")
    expect(editor).to_be_empty()
    editor.click()

    page.keyboard.insert_text("よろしく")
    hint = page.locator("#ai-hint")
    expect(hint).to_be_visible(timeout=8_000)
    suggestion = hint.inner_text()
    page.keyboard.press("Tab")

    expect(editor).to_have_text("よろしく" + suggestion)
    expect(hint).to_be_hidden()


def check_markdown_completion(
    page: Page, url: str, selector: str, prefix: str, prompt: str
) -> None:
    markdown = prompt.removesuffix(prefix) + "仮"
    enable_suggestions(
        page,
        url,
        f"const expected = {json.dumps(prompt)};\n"
        """
        self.onmessage = ({data}) => {
            if (data === expected) postMessage({type:'result', text:'候補'});
        };
        postMessage({type:'ready'});
        """,
        markdown,
    )
    expect(page.locator("#ai-state")).to_have_text("Ready")
    page.locator("#ai-close").click()
    block = page.locator("#editor " + selector).last
    block.click()
    block.evaluate("(node) => getSelection().selectAllChildren(node)")

    page.keyboard.insert_text(prefix)

    expect(page.locator("#ai-hint")).to_have_text("候補")


def check_empty_cell_completion(page: Page, url: str) -> None:
    enable_suggestions(
        page,
        url,
        """
        self.onmessage = () => postMessage({type:'result', text:'東京 | 余分な列 |'});
        postMessage({type:'ready'});
        """,
        "| 国 | 首都 |\n| --- | --- |\n| 日本 | |",
    )
    page.locator("#ai-manual").check()
    page.locator("#ai-close").click()
    cells = page.locator("#editor td")
    cells.last.click()

    page.keyboard.press("Alt+/")
    expect(page.locator("#ai-hint")).to_have_text("東京")
    page.keyboard.press("Tab")

    expect(cells).to_have_text(["日本", "東京"])
    expect(page.locator("#ai-hint")).to_be_hidden()


def start_inline_completion(page: Page, url: str, worker: str) -> None:
    enable_suggestions(page, url, worker + "\npostMessage({type:'ready'});")
    expect(page.locator("#ai-state")).to_have_text("Ready")
    page.locator("#ai-close").click()
    page.locator("#new-note").click()
    expect(page.locator("#editor")).to_be_empty()


def check_matching_typing(page: Page, url: str) -> None:
    start_inline_completion(
        page,
        url,
        """
        self.onmessage = () => {
            postMessage({type:'result', text:' world'});
            self.onmessage = null;
        };
        """,
    )
    page.keyboard.insert_text("Hello")
    hint = page.locator("#ai-hint")
    expect(hint).to_be_visible()

    page.keyboard.type(" wo")
    expect(hint).to_have_text("rld")
    page.keyboard.press("Tab")

    expect(page.locator("#editor")).to_have_text("Hello world")
    expect(hint).to_be_hidden()


def check_latest_completion(page: Page, url: str) -> None:
    start_inline_completion(
        page,
        url,
        """
        self.onmessage = ({data}) => {
            console.log("generating " + data);
            const text = data === "# first" ? " stale" : " latest";
            setTimeout(() => postMessage({type:'result', text}), 650);
        };
        """,
    )
    with page.expect_console_message(lambda msg: msg.text == "generating # first"):
        page.keyboard.insert_text("first")

    page.keyboard.insert_text(" second")

    expect(page.locator("#ai-hint")).to_have_text(" latest")
    expect(page.locator("#editor")).to_have_text("first second")


def check_scroll_during_completion(page: Page, url: str) -> None:
    start_inline_completion(
        page,
        url,
        "self.onmessage = () => postMessage({type:'result', text:' world'});",
    )
    hint = page.locator("#ai-hint")

    page.keyboard.insert_text("Hello")
    # A newly inserted line can scroll the caret into view before the debounce fires.
    page.evaluate("window.dispatchEvent(new Event('scroll'))")

    expect(hint).to_have_text(" world")
    page.evaluate("window.dispatchEvent(new Event('scroll'))")
    expect(hint).to_be_hidden()


def check_dismissed_completion(page: Page, url: str) -> None:
    start_inline_completion(
        page,
        url,
        "self.onmessage = () => postMessage({type:'result', text:' world'});",
    )
    page.keyboard.insert_text("Hello")
    hint = page.locator("#ai-hint")
    expect(hint).to_be_visible()

    page.keyboard.press("Escape")

    expect(hint).to_be_hidden()
    expect(page.locator("#editor")).to_have_text("Hello")


def check_narrow_cell_preview(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 390, "height": 720})
    enable_suggestions(
        page,
        url,
        """
        self.onmessage = () =>
            postMessage({type:'result', text:'末までに資料を準備する'});
        postMessage({type:'ready'});
        """,
        "| 項目 | 期限 | 担当 |\n| --- | ---: | --- |\n| 企画 | 今月 | 田中 |",
    )
    page.locator("#ai-manual").check()
    page.locator("#ai-close").click()
    cell = page.locator("#editor td").nth(1)
    cell.click()
    cell.locator("p").evaluate("(p) => getSelection().collapse(p.firstChild, 2)")

    page.keyboard.press("Alt+/")

    hint = page.locator("#ai-hint")
    expect(hint).to_be_visible()
    box = hint.bounding_box()
    bounds = cell.locator("p").bounding_box()
    assert box and bounds
    assert 0 <= box["x"] and box["x"] + box["width"] <= 390
    assert box["y"] >= bounds["y"] + bounds["height"] - 6
    hint.evaluate("(node) => node.style.pointerEvents = 'auto'")
    assert hint.evaluate(
        """node => {
            const rect = node.getBoundingClientRect();
            return document.elementFromPoint(
                rect.left + rect.width / 2, rect.top + rect.height / 2
            ) === node;
        }"""
    )


def check_manual_completion(page: Page, url: str) -> None:
    enable_suggestions(
        page,
        url,
        """
        self.onmessage = () => postMessage({type:'result', text:'お願いします。'});
        postMessage({type:'ready'});
        """,
    )
    page.locator("#ai-manual").check()
    page.locator("#ai-close").click()
    page.locator("#new-note").click()
    expect(page.locator("#editor")).to_be_empty()
    page.keyboard.insert_text("よろしく")
    page.keyboard.press("Alt+/")
    expect(page.locator("#ai-hint")).to_have_text("お願いします。")
    expect(page.locator("#editor")).to_have_text("よろしく")

    page.keyboard.press("Tab")

    expect(page.locator("#editor")).to_have_text("よろしくお願いします。")
    expect(page.locator("#ai-hint")).to_be_hidden()
    page.keyboard.press("Control+z")
    expect(page.locator("#editor")).to_have_text("よろしく")


def check_touch_suggestion(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 320, "height": 568})
    suggestion_device(
        page,
        """
        self.onmessage = () => postMessage({type:'result', text:'お願いします。'});
        postMessage({type:'ready'});
        """,
        memory=4,
    )
    page.goto(url)
    trigger = page.locator("#ai-request")
    hint = page.locator("#ai-hint")
    expect(trigger).to_be_hidden()
    page.locator("#ai-open").tap()
    page.locator("#ai-start").tap()
    expect(page.locator("#ai-state")).to_have_text("Manual")
    page.locator("#ai-close").tap()
    page.locator("#quick-note").tap()
    editor = page.locator("#editor")
    expect(editor).to_be_empty()
    page.keyboard.insert_text("よろしく")
    expect(hint).to_be_hidden()

    trigger.tap()
    expect(hint).to_be_in_viewport(ratio=1)
    assert hint.evaluate("node => node.offsetHeight >= 44")
    expect(editor).to_be_focused()
    hint.tap()

    expect(editor).to_have_text("よろしくお願いします。")
    expect(editor).to_be_focused()
    expect(hint).to_be_hidden()
    page.keyboard.press("Control+z")
    expect(editor).to_have_text("よろしく")
    page.locator("#ai-open").tap()
    page.locator("#ai-start").tap()
    expect(trigger).to_be_hidden()
    assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")


def check_suggestion_feedback(page: Page, url: str) -> None:
    enable_suggestions(
        page,
        url,
        """
        self.onmessage = () => postMessage({type:'result', text:''});
        postMessage({type:'ready'});
        """,
    )
    page.locator("#ai-manual").check()
    page.locator("#ai-close").click()
    page.locator("#new-note").click()
    expect(page.locator("#editor")).to_be_empty()
    trigger = page.get_by_role("button", name="Suggest", exact=True)
    feedback = page.locator("#ai-feedback")
    trigger.click()
    expect(feedback).to_contain_text("Place the cursor")
    page.keyboard.insert_text("Hello")

    trigger.click()

    expect(feedback).to_have_text("No suggestion here.")
    expect(page.locator("#ai-hint")).to_be_hidden()
    page.keyboard.insert_text(" world")
    expect(feedback).to_be_empty()
    expect(page.locator("#editor")).to_have_text("Hello world")


def check_suggestion_click_after_move(page: Page, url: str) -> None:
    start_inline_completion(
        page,
        url,
        "self.onmessage = () => postMessage({type:'result', text:' world'});",
    )
    page.keyboard.insert_text("Hello")
    hint = page.locator("#ai-hint")
    expect(hint).to_be_visible()

    hint.evaluate("""button => {
        getSelection().collapse(document.querySelector("#editor h1").firstChild, 2);
        button.click();
    }""")

    expect(hint).to_be_hidden()
    expect(page.locator("#editor")).to_have_text("Hello")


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

    assert download.suggested_filename == "旅の記録.md"
    assert contents.startswith("# 旅の記録\n\n> Take the scenic route.\n")
    assert "**one more stop**" in contents
    assert contents.endswith("- Pack a camera\n")


def check_import_markdown(page: Page, url: str) -> None:
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    text = "# 旅の支度\r\n\r\n- 地図\r\n- **切符**\r\n"
    with page.expect_file_chooser() as chooser:
        page.get_by_role("button", name="Import Markdown").click()

    chooser.value.set_files(
        {
            "name": "旅.MD",
            "mimeType": "text/markdown",
            "buffer": text.encode("utf-8-sig"),
        }
    )
    expect(page.locator("#title")).to_have_text("旅の支度")
    expect(page.locator("#editor strong")).to_have_text("切符")
    page.reload()

    expect(page.locator("#editor h1")).to_have_text("旅の支度")
    expect(page.locator("#cover")).to_be_hidden()
    with page.expect_download() as event:
        page.keyboard.press("Control+s")
    assert event.value.suggested_filename == "旅の支度.md"
    assert event.value.path().read_text(encoding="utf-8") == text.replace("\r\n", "\n")
    page.locator("#notes").get_by_text("Field notes").click()
    expect(page.locator("#editor h1")).to_have_text("Field notes")


def check_invalid_markdown(page: Page, url: str) -> None:
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    with page.expect_file_chooser() as chooser:
        page.keyboard.press("Control+o")

    chooser.value.set_files(
        {"name": "invalid.md", "mimeType": "text/markdown", "buffer": b"\x81\xfe"}
    )

    expect(page.locator("#import-error")).to_contain_text("UTF-8")
    expect(page.locator(".note-row")).to_have_count(1)
    expect(page.locator("#editor h1")).to_have_text("Field notes")


def drop_file(page: Page, text: str) -> None:
    page.locator("#editor").evaluate(
        """(editor, text) => {
        const dataTransfer = new DataTransfer();
        dataTransfer.items.add(new File([text], 'note.markdown'));
        for (const action of ['dragover','drop']) {
            const options = {dataTransfer, bubbles:true, cancelable:true};
            editor.dispatchEvent(new DragEvent(action, options));
        }
    }""",
        text,
    )


def check_drop_markdown(page: Page, url: str) -> None:
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")

    drop_file(page, "原稿 / その1\n\n第二段落")

    expect(page.locator("#title")).to_have_text("原稿 / その1")
    expect(page.locator("#editor > :is(h1, p)")).to_have_text(
        ["原稿 / その1", "第二段落"]
    )
    expect(page.locator("#file-drop")).to_be_hidden()
    with page.expect_download() as exported:
        page.locator("#save").click()
    assert exported.value.suggested_filename == "原稿 その1.md"


def check_format_selection(page: Page, url: str) -> None:
    page.goto(url)
    page.locator("#editor h1").wait_for()
    drop_file(page, "前🌊景色")
    expect(page.locator("#title")).to_have_text("前🌊景色")
    paragraph = page.locator("#editor h1")
    expect(paragraph).to_have_text("前🌊景色")
    paragraph.evaluate(
        "(p) => getSelection().setBaseAndExtent(p.firstChild, 4, p.firstChild, 1)"
    )

    page.keyboard.press("ControlOrMeta+b")

    expect(paragraph.locator("strong")).to_have_text("🌊景")
    assert page.evaluate("getSelection().toString()") == "🌊景"
    assert page.evaluate("getSelection().direction") == "backward"
    page.locator("#markdown").click()
    # The entity supplies the punctuation boundary before the emoji for CommonMark.
    expect(page.locator("#source")).to_have_text("# &#21069;**🌊景**色")
    page.reload()
    expect(paragraph.locator("strong")).to_have_text("🌊景")


def check_format_undo(page: Page, url: str) -> None:
    page.goto(url)
    page.locator("#editor h1").wait_for()
    drop_file(page, "A [link](https://example.com/) here")
    expect(page.locator("#title")).to_have_text("A link here")
    label = page.locator("#editor a")
    expect(label).to_have_text("link")
    label.evaluate("(node) => getSelection().selectAllChildren(node)")
    page.keyboard.press("ControlOrMeta+i")
    expect(label.locator("em")).to_have_text("link")
    page.keyboard.press("ControlOrMeta+e")
    expect(label.locator("em code")).to_have_text("link")

    page.keyboard.press("ControlOrMeta+z")

    expect(label.locator("em")).to_have_text("link")
    expect(label.locator("code")).to_have_count(0)
    expect(label).to_have_attribute("href", "https://example.com/")
    assert page.evaluate("getSelection().toString()") == "link"


def check_format_toolbar(page: Page, url: str) -> None:
    page.goto(url)
    heading = page.locator("#editor h1")
    heading.evaluate(
        "(h) => getSelection().setBaseAndExtent(h.firstChild, 0, h.firstChild, 5)"
    )
    toolbar = page.get_by_role("toolbar", name="Text formatting")
    bold = toolbar.get_by_role("button", name="Bold")
    expect(bold).to_have_attribute("aria-pressed", "false")

    bold.click()

    expect(bold).to_have_attribute("aria-pressed", "true")
    expect(heading.locator("strong")).to_have_text("Field")
    expect(page.locator("#editor")).to_be_focused()
    assert page.evaluate("getSelection().toString()") == "Field"
    page.keyboard.press("ArrowRight")
    expect(toolbar).to_be_hidden()


def check_touch_formatting(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 390, "height": 740})
    page.goto(url)
    heading = page.locator("#editor h1")
    heading.evaluate(
        "(h) => getSelection().setBaseAndExtent(h.firstChild, 0, h.firstChild, 5)"
    )

    page.locator("#format-bold").tap()

    expect(heading.locator("strong")).to_have_text("Field")
    expect(page.locator("#editor")).to_be_focused()
    assert page.evaluate("getSelection().toString()") == "Field"
    page.locator("#format-link").tap()
    expect(page.locator("#link-dialog")).to_be_visible()
    expect(page.locator("#link-label")).to_have_text("Field")


def check_format_keyboard_navigation(page: Page, url: str) -> None:
    page.goto(url)
    cell = page.locator("#editor td p").first
    cell.evaluate("(node) => getSelection().selectAllChildren(node)")
    toolbar = page.get_by_role("toolbar", name="Text formatting")
    expect(toolbar).to_be_visible()
    # WebKit clears the native selection before the editor receives blur.
    page.locator("#editor").evaluate(
        """editor => editor.addEventListener("blur",
            () => getSelection().removeAllRanges(), {capture:true, once:true})"""
    )
    page.keyboard.press("Alt+F10")
    page.keyboard.press("ArrowLeft")
    expect(toolbar.get_by_role("button", name="Inline code")).to_be_focused()

    page.keyboard.press("Enter")

    expect(cell.locator("code")).to_have_text("Coast")
    expect(page.locator("#editor")).to_be_focused()
    assert page.evaluate("getSelection().toString()") == "Coast"
    assert (
        page.locator("#editor").evaluate(
            """editor => {
            const clipboardData = new DataTransfer();
            editor.dispatchEvent(new ClipboardEvent("copy", {
                clipboardData, cancelable: true, bubbles: true
            }));
            return clipboardData.getData("text/plain");
        }"""
        )
        == "`Coast`"
    )


def check_add_web_link(page: Page, url: str) -> None:
    page.goto(url)
    heading = page.locator("#editor h1")
    heading.evaluate("(node) => getSelection().selectAllChildren(node)")
    page.locator("#format-link").click()
    address = page.get_by_role("textbox", name="Web address")
    expect(address).to_be_focused()
    expect(page.locator("#link-label")).to_have_text("Field notes")
    expect(page.locator("#link-remove")).to_be_hidden()
    expect(page.locator("#link-apply")).to_be_disabled()
    for invalid in ("data:,abc", "https://somewhere@elsewhere.org/", "https:///path"):
        address.fill(invalid)
        address.press("Enter")
        expect(address).to_have_attribute("aria-invalid", "true")
        expect(page.locator("#link-error")).to_be_visible()
        expect(heading.locator("a")).to_have_count(0)

    address.fill("https://example.org/a(b)?ref=1#walk")
    address.press("Enter")

    expect(heading.locator("a")).to_have_attribute(
        "href", "https://example.org/a(b)?ref=1#walk"
    )
    expect(page.locator("#editor")).to_be_focused()
    expect(page.locator("#format-link")).to_have_attribute("aria-pressed", "true")
    page.keyboard.press("ControlOrMeta+z")
    expect(heading.locator("a")).to_have_count(0)
    page.keyboard.press("ControlOrMeta+Shift+z")
    expect(heading.locator("a")).to_have_text("Field notes")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    page.reload()
    expect(heading.locator("a")).to_have_attribute(
        "href", "https://example.org/a(b)?ref=1#walk"
    )


def check_edit_web_link(page: Page, url: str) -> None:
    page.goto(url)
    page.locator("#editor h1").wait_for()
    drop_file(page, 'See [**shore** here](https://example.org/map "Guide").')
    label = page.locator("#editor a")
    label.locator("strong").click()
    host = page.locator("#link-open")
    expect(host).to_have_text("example.org")
    expect(host).to_have_attribute("href", "https://example.org/map")
    expect(host).to_have_attribute("target", "_blank")
    expect(host).to_have_attribute("rel", "noopener noreferrer")
    page.locator("#link-edit").click()
    address = page.locator("#link-url")
    expect(address).to_have_value("https://example.org/map")
    expect(page.locator("#link-label")).to_have_text("shore here")
    expect(page.locator("#link-apply")).to_be_disabled()

    address.fill("https://example.org/hike")
    page.locator("#link-apply").click()

    expect(label).to_have_attribute("href", "https://example.org/hike")
    expect(label).to_have_attribute("title", "Guide")
    expect(label.locator("strong")).to_have_text("shore")
    label.click()
    expect(host).to_have_attribute("href", "https://example.org/hike")
    page.keyboard.press("Escape")
    expect(host).to_be_hidden()


def check_remove_web_link(page: Page, url: str) -> None:
    page.goto(url)
    page.locator("#editor h1").wait_for()
    drop_file(page, "前[**海辺**の🌊](https://example.org/map)後")
    label = page.locator("#editor a strong")
    label.evaluate("(node) => getSelection().collapse(node.firstChild, 1)")
    page.keyboard.press("ControlOrMeta+k")
    expect(page.locator("#link-label")).to_have_text("海辺の🌊")

    page.locator("#link-remove").click()

    expect(page.locator("#editor")).to_be_focused()
    expect(page.locator("#editor a")).to_have_count(0)
    expect(page.locator("#editor strong")).to_have_text("海辺")
    expect(page.locator("#title")).to_have_text("前海辺の🌊後")
    page.keyboard.press("ControlOrMeta+z")
    expect(label).to_have_text("海辺")


def check_imported_link(page: Page, url: str) -> None:
    page.goto(url)
    page.locator("#editor h1").wait_for()
    drop_file(page, "[Book](javascript:void) [Chapter](./chapter.md)")
    unsafe = page.locator("#editor a").first
    expect(unsafe).to_have_text("Book")
    assert unsafe.get_attribute("href") is None
    unsafe.click()
    expect(page.locator("#link-local")).to_be_visible()
    assert page.locator("#link-open").get_attribute("href") is None
    page.locator("#link-edit").click()
    expect(page.locator("#link-url")).to_have_value("javascript:void")

    page.locator("#link-url").fill("https://example.org/book")
    page.locator("#link-apply").click()

    expect(unsafe).to_have_attribute("href", "https://example.org/book")
    page.locator("#editor a").last.click()
    expect(page.locator("#link-local")).to_be_visible()
    expect(page.locator("#link-open")).to_be_hidden()
    page.locator("#link-edit").click()
    expect(page.locator("#link-url")).to_have_value("./chapter.md")


def check_mixed_links(page: Page, url: str) -> None:
    page.goto(url)
    page.locator("#editor h1").wait_for()
    drop_file(page, "[First](https://example.org/) and [Second](https://example.net/)")
    expect(page.locator("#editor a")).to_have_count(2)

    page.locator("#editor h1").evaluate(
        "(node) => getSelection().selectAllChildren(node)"
    )

    expect(page.locator("#format-bar")).to_be_visible()
    expect(page.locator("#format-link")).to_be_disabled()
    page.keyboard.press("Alt+F10")
    page.keyboard.press("ArrowRight")
    page.keyboard.press("ArrowRight")
    expect(page.locator("#format-code")).to_be_focused()


def check_web_link_cancel(page: Page, url: str) -> None:
    page.goto(url)
    label = page.locator("#editor td p").first
    label.evaluate("(node) => getSelection().selectAllChildren(node)")
    page.keyboard.press("ControlOrMeta+k")
    expect(page.locator("#link-label")).to_have_text("Coast")
    page.locator("#link-url").fill("https://example.org/")

    page.keyboard.press("Escape")

    expect(page.locator("#editor")).to_be_focused()
    assert page.evaluate("getSelection().toString()") == "Coast"
    expect(label.locator("a")).to_have_count(0)
    page.keyboard.press("ArrowRight")
    page.keyboard.press("ControlOrMeta+k")
    expect(page.locator("#search")).to_be_focused()


def check_japanese_web_link(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 320, "height": 480})
    page.goto(url)
    heading = page.locator("#editor h1")
    heading.evaluate("(node) => getSelection().selectAllChildren(node)")
    page.locator("#format-link").click()
    address = page.get_by_role("textbox", name="リンク先のURL")
    address.fill("https://example.org/海辺")

    page.get_by_role("button", name="適用").click()
    heading.locator("a").click()

    expect(page.locator("#link-open")).to_have_text("example.org")
    assert page.locator("#link-preview").evaluate(
        """(bar) => {
            const box = bar.getBoundingClientRect();
            return box.left >= 0 && box.right <= innerWidth;
        }"""
    )
    page.get_by_role("button", name="リンクを編集").click()
    expect(page.locator("#link-label")).to_have_text("海辺の散歩")
    expect(address).to_have_value("https://example.org/海辺")
    page.get_by_role("button", name="リンクを解除").click()
    expect(heading.locator("a")).to_have_count(0)


def check_format_mixed_selection(page: Page, url: str) -> None:
    page.goto(url)
    text = page.locator("#editor > p").first
    text.evaluate("(node) => getSelection().selectAllChildren(node)")
    bold = page.locator("#format-bold")
    expect(bold).to_have_attribute("aria-pressed", "mixed")

    bold.click()

    expect(text.locator("strong")).to_have_text("Leave room for one more stop.")
    expect(bold).to_have_attribute("aria-pressed", "true")


def check_japanese_format_toolbar(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 320, "height": 480})
    page.goto(url)
    heading = page.locator("#editor h1")
    heading.evaluate("(node) => getSelection().selectAllChildren(node)")
    toolbar = page.get_by_role("toolbar", name="文字の装飾")
    expect(toolbar).to_be_visible()

    toolbar.get_by_role("button", name="斜体").click()

    expect(heading.locator("em")).to_have_text("海辺の散歩")
    expect(toolbar.get_by_role("button", name="斜体")).to_have_attribute(
        "aria-pressed", "true"
    )
    assert toolbar.evaluate(
        """(bar) => {
            const text = getSelection().getRangeAt(0).getBoundingClientRect();
            const box = bar.getBoundingClientRect();
            return box.left >= 0 && box.right <= innerWidth &&
                (box.bottom <= text.top || box.top >= text.bottom);
        }"""
    )


def check_demo_blocks_import(page: Page, url: str) -> None:
    page.goto(f"{url}?relay=/demo")
    page.get_by_role("button", name="Join demo").click()
    expect(page.locator("#editor[contenteditable=true]")).to_be_empty()

    drop_file(page, "# Private file")

    expect(page.locator("#import-note")).to_be_hidden()
    expect(page.locator("#editor")).to_be_empty()
    expect(page.locator(".note-row")).to_have_count(1)


def check_import_image_privacy(page: Page, url: str) -> None:
    page.route("https://example.test/**", lambda route: route.fulfill(status=204))
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    requests: list[str] = []
    page.on("request", lambda request: requests.append(request.url))
    image = "https://example.test/cove.jpg"

    drop_file(page, f"# 入り江\n\n![海辺]({image})")

    placeholder = page.locator("#editor [data-markdown-image] button")
    expect(placeholder).to_contain_text("Load image from example.test")
    expect(page.locator("#editor img")).to_have_count(0)
    assert image not in requests
    with page.expect_request(image) as event:
        placeholder.click()
    assert "referer" not in event.value.headers
    expect(placeholder).to_contain_text("Retry example.test")
    page.locator("#markdown").click()
    expect(page.locator("#source")).to_contain_text(f"![海辺](<{image}>)")


def fail_draft_writes(page: Page) -> None:
    page.evaluate(
        """() => {
            const put = IDBObjectStore.prototype.put;
            document.body.dataset.full = "yes";
            IDBObjectStore.prototype.put = function(value, key) {
                if (document.body.dataset.full && this.name === "draft"
                        && key === "revision") {
                    throw new DOMException("No space", "QuotaExceededError");
                }
                return put.call(this, value, key);
            };
        }"""
    )


def would_warn_on_exit(page: Page) -> bool:
    return page.evaluate(
        """() => !window.dispatchEvent(new Event("beforeunload", {cancelable: true}))"""
    )


def check_save_failure(page: Page, url: str) -> None:
    page.goto(url)
    heading = page.locator("#editor h1")
    heading.evaluate("(node) => getSelection().selectAllChildren(node)")
    assert not would_warn_on_exit(page)
    fail_draft_writes(page)
    page.keyboard.insert_text("First draft")
    warning = page.locator("#save-warning")
    expect(warning).to_contain_text("Storage is full")
    expect(page.locator("#draft-status")).to_have_text("Not saved")
    assert would_warn_on_exit(page)
    with page.expect_download() as event:
        warning.get_by_role("button", name="Download a copy").click()
    assert event.value.path().read_text(encoding="utf-8").startswith("# First draft")
    expect(warning).to_be_visible()
    page.evaluate("delete document.body.dataset.full")

    warning.get_by_role("button", name="Retry save").click()

    expect(warning).to_be_hidden()
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    expect(page.locator("#editor")).to_be_focused()
    expect(page.locator("#title")).to_have_text("First draft")
    assert not would_warn_on_exit(page)
    page.reload()
    expect(heading).to_have_text("First draft")
    page.keyboard.press("ControlOrMeta+z")
    expect(heading).to_have_text("Field notes")


def check_recover_unfinished_draft(page: Page, url: str) -> None:
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    fail_draft_writes(page)
    replace_document(page, "# Walk\n\nStart")
    page.keyboard.press("Enter")
    page.keyboard.press("Enter")
    page.keyboard.insert_text("Finish")
    expect(page.locator("#editor > p")).to_have_text(["Start", "", "Finish"])
    expect(page.locator("#save-problem")).to_contain_text("Storage is full")
    page.locator("#markdown").click()

    with page.expect_download() as event:
        page.locator("#recover-export").click()

    assert event.value.suggested_filename == "Walk.md"
    contents = event.value.path().read_text(encoding="utf-8")
    assert contents == "# Walk\n\nStart\n\n\n\nFinish\n"
    expect(page.locator("#source")).to_have_text(contents)
    expect(page.locator("#save-warning")).to_be_visible()
    assert would_warn_on_exit(page)
    page.get_by_role("button", name="Dismiss").click()
    page.evaluate("delete document.body.dataset.full")
    page.locator("#retry-save").click()
    expect(page.locator("#save-warning")).to_be_hidden()
    assert not would_warn_on_exit(page)
    page.reload()
    expect(page.locator("#editor > p")).to_have_text(["Start", "", "Finish"])


def check_unavailable_drafts(page: Page, url: str) -> None:
    page.goto(url)
    heading = page.locator("#editor h1")
    heading.evaluate("(node) => getSelection().selectAllChildren(node)")
    page.keyboard.insert_text("Keep this title")
    expect(page.locator("#title")).to_have_text("Keep this title")
    with page.context.new_page() as limited:
        limited.add_init_script(
            """Object.defineProperty(window, "indexedDB", {
                get() { throw new DOMException("Unavailable", "InvalidStateError"); }
            })"""
        )
        limited.goto(url)
        expect(limited.locator("#save-problem")).to_contain_text("Can’t access")
        expect(limited.locator("#retry-save")).to_be_hidden()
        assert not would_warn_on_exit(limited)

        limited.locator("#editor").click()
        limited.keyboard.insert_text("Temporary text")

        expect(limited.locator("#title")).to_have_text("Keep this title")
        assert would_warn_on_exit(limited)
        with limited.expect_download() as event:
            limited.locator("#recover-export").click()
        assert "Temporary text" in event.value.path().read_text(encoding="utf-8")
    page.reload()
    expect(heading).to_have_text("Keep this title")


def check_unsaved_switch(page: Page, url: str) -> None:
    page.goto(url)
    heading = page.locator("#editor h1")
    heading.evaluate("(node) => getSelection().selectAllChildren(node)")
    fail_draft_writes(page)
    page.keyboard.insert_text("At risk")
    expect(page.locator("#retry-save")).to_be_visible()
    page.locator("#new-note").click()
    expect(page.locator("#editor")).to_be_empty()
    page.keyboard.insert_text("Another note")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    expect(page.locator("#recover-export")).to_be_hidden()
    assert would_warn_on_exit(page)

    page.get_by_role("button", name="Open unsaved note").click()

    expect(heading).to_have_text("At risk")
    page.evaluate("delete document.body.dataset.full")
    page.locator("#retry-save").click()
    expect(page.locator("#save-warning")).to_be_hidden()
    assert not would_warn_on_exit(page)
    page.reload()
    expect(heading).to_have_text("At risk")


def check_close_unsaved(page: Page, url: str) -> None:
    page.goto(url)
    heading = page.locator("#editor h1")
    heading.click()
    heading.evaluate("(node) => getSelection().selectAllChildren(node)")
    fail_draft_writes(page)
    page.keyboard.insert_text("Keep this draft")
    expect(page.locator("#retry-save")).to_be_visible()
    page.locator("#new-note").click()
    expect(page.locator("#unsaved-open")).to_be_visible()

    with page.expect_event("dialog") as event:
        page.close(run_before_unload=True)
    assert event.value.type == "beforeunload"
    event.value.dismiss()

    page.locator("#unsaved-open").click()
    expect(heading).to_have_text("Keep this draft")
    page.evaluate("delete document.body.dataset.full")
    page.locator("#retry-save").click()
    expect(page.locator("#save-warning")).to_be_hidden()
    with page.expect_event("close"):
        page.close(run_before_unload=True)


def check_japanese_unsaved(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 320, "height": 480})
    page.goto(url)
    heading = page.locator("#editor h1")
    heading.evaluate("(node) => getSelection().selectAllChildren(node)")
    fail_draft_writes(page)
    page.keyboard.insert_text("大事な原稿")
    expect(page.locator("#save-problem")).to_contain_text("空き容量が足りません")
    expect(page.get_by_role("button", name="このノートを書き出す")).to_be_visible()
    assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
    page.evaluate("delete document.body.dataset.full")

    page.get_by_role("button", name="再保存").click()

    expect(page.locator("#draft-status")).to_have_text("端末に保存済み")
    expect(page.locator("#save-warning")).to_be_hidden()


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


def check_writing_keeps_caret_in_view(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 960, "height": 410})
    paragraphs = "\n\n".join(f"段落 {index}" for index in range(80))
    paste_document(page, url, f"# 日記\n\n{paragraphs}")
    line = page.locator("#editor > p").nth(40)
    line.evaluate("node => getSelection().collapse(node.firstChild, 5)")
    page.evaluate("window.scrollTo(0, 0)")
    expect(line).not_to_be_in_viewport()

    page.keyboard.insert_text("。")

    expect(line).to_have_text("段落 40。")
    expect(line).to_be_in_viewport()
    page.keyboard.press("Enter")
    blank = page.locator("#editor > p").nth(41)
    expect(blank).to_have_text("")
    expect(blank).to_be_in_viewport()
    page.evaluate("window.scrollTo(0, document.body.scrollHeight)")
    page.keyboard.insert_text("戻る")
    expect(blank).to_have_text("戻る")
    bounds = blank.bounding_box()
    header = page.locator("header").bounding_box()
    assert bounds and header
    assert header["height"] <= bounds["y"] < 410 - bounds["height"]


def check_source_visible_from_end_of_note(page: Page, url: str) -> None:
    paste_document(page, url, "A long note\n\n" * 80)
    page.evaluate("window.scrollTo(0, document.body.scrollHeight)")
    offset = page.evaluate("window.scrollY")
    toggle = page.get_by_role("button", name="Markdown source")
    button = toggle.bounding_box()
    assert button

    # Click the sticky header without Playwright scrolling the page first.
    page.mouse.click(button["x"] + 10, button["y"] + 10)

    expect(toggle).to_have_attribute("aria-pressed", "true")
    expect(page.locator("#editor")).to_be_hidden()
    expect(page.locator("#source")).to_be_in_viewport()
    expect(page.locator("#source")).to_contain_text("A long note")
    assert page.evaluate("window.scrollY") == 0
    toggle.click()
    expect(page.locator("#editor")).to_be_focused()
    expect(page.locator("#source")).to_be_hidden()
    assert page.evaluate("window.scrollY") == offset


def check_source_returns_to_selection(page: Page, url: str) -> None:
    page.goto(url)
    heading = page.locator("#editor h1")
    heading.evaluate("(node) => getSelection().collapse(node.firstChild, 5)")
    toggle = page.get_by_role("button", name="Markdown source")

    toggle.click()
    expect(page.locator("#source")).to_contain_text("# Field notes")
    toggle.click()
    page.keyboard.insert_text("work")

    expect(heading).to_have_text("Fieldwork notes")
    expect(toggle).to_have_attribute("aria-pressed", "false")


def open_blank_note(page: Page, url: str) -> None:
    page.goto(url)
    page.get_by_role("button", name="New note").click()
    expect(page.locator("#title")).to_have_text("Untitled")
    expect(page.locator("#editor")).to_be_focused()


def check_source_with_an_unfinished_paragraph(page: Page, url: str) -> None:
    open_blank_note(page, url)
    page.keyboard.insert_text("First")
    page.keyboard.press("Enter")
    page.keyboard.press("Enter")
    page.keyboard.insert_text("Last")
    toggle = page.get_by_role("button", name="Markdown source")

    toggle.click()

    assert page.locator("#source").text_content() == "# First\n\n\n\nLast\n"
    toggle.click()
    expect(page.locator("#editor > :is(h1, p)")).to_have_text(["First", "", "Last"])


def check_locate_empty_paragraph_from_source(page: Page, url: str) -> None:
    open_blank_note(page, url)
    page.keyboard.insert_text("First")
    page.keyboard.press("Enter")
    page.keyboard.press("Enter")
    page.keyboard.insert_text("Last")
    page.get_by_role("button", name="Markdown source").click()
    export = page.get_by_role("button", name="Export Markdown")

    export.click()
    page.get_by_role("button", name="Go to empty paragraph").click()

    expect(page.locator("#source")).to_be_hidden()
    expect(page.locator("#status")).to_be_hidden()
    expect(page.locator("#editor")).to_be_focused()
    page.keyboard.insert_text("Middle")
    expect(page.locator("#editor > :is(h1, p)")).to_have_text(
        ["First", "Middle", "Last"]
    )
    with page.expect_download() as event:
        export.click()
    assert (
        event.value.path().read_text(encoding="utf-8") == "# First\n\nMiddle\n\nLast\n"
    )


def check_export_blank_lines(page: Page, url: str) -> None:
    open_blank_note(page, url)
    page.keyboard.insert_text("First")
    page.keyboard.press("Enter")
    page.keyboard.press("Enter")
    page.keyboard.insert_text("Last")
    page.locator("#save").click()
    expect(page.locator("#status")).to_contain_text("blank lines")

    with page.expect_download() as event:
        page.get_by_role("button", name="Export as shown").click()

    assert event.value.suggested_filename == "First.md"
    assert event.value.path().read_text(encoding="utf-8") == "# First\n\n\n\nLast\n"
    expect(page.locator("#editor > :is(h1, p)")).to_have_text(["First", "", "Last"])
    expect(page.locator("#editor")).to_be_focused()
    expect(page.locator("#status")).to_be_hidden()
    page.keyboard.press("Control+s")
    expect(page.locator("#status")).to_be_visible()
    page.keyboard.insert_text(" updated")
    expect(page.locator("#status")).to_be_hidden()


def check_switch_notes_in_source(page: Page, url: str) -> None:
    page.goto(url)
    create = page.get_by_role("button", name="New note")
    create.click()
    expect(page.locator("#title")).to_have_text("Untitled")
    expect(page.locator("#editor")).to_be_focused()
    page.keyboard.insert_text("Notebook")
    page.get_by_role("button", name="Markdown source").click()
    expect(page.locator("#source")).to_have_text("# Notebook")

    page.get_by_role("button", name="Field notes").click()

    expect(page.locator("#source")).to_contain_text("# Field notes")
    expect(page.locator("#editor")).to_be_hidden()
    create.click()
    expect(page.locator("#editor")).to_be_focused()
    expect(page.locator("#source")).to_be_hidden()


def check_search_filters_note_titles(page: Page, url: str) -> None:
    page.goto(url)
    page.get_by_role("button", name="New note").click()
    notes = page.get_by_role("navigation", name="Notes")

    notes.get_by_role("searchbox").fill("FIELD")

    expect(notes.get_by_role("button", name="Field notes")).to_be_visible()
    expect(notes.get_by_role("button", name="Untitled")).to_be_hidden()


def check_search_jump(page: Page, url: str) -> None:
    open_blank_note(page, url)
    paragraphs = "木立の向こう。\n\n" * 75
    replace_document(page, f"# 旅行記\n\n{paragraphs}岬の**灯台**へ\n\n帰り道")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    page.locator("#new-note").click()
    expect(page.locator("#editor")).to_be_empty()
    page.reload()
    expect(page.locator("#editor[contenteditable=true]")).to_be_empty()

    page.keyboard.press("Control+k")
    page.locator("#search").fill("灯台")
    expect(page.locator("#notes mark")).to_have_text("灯台")
    expect(page.locator("#notes .excerpt")).to_have_text("岬の灯台へ")
    page.keyboard.press("ArrowDown")
    expect(page.get_by_role("button", name="旅行記")).to_be_focused()
    page.keyboard.press("Enter")

    expect(page.locator("#editor [data-found]")).to_be_in_viewport()
    expect(page.locator("#editor [data-found]")).to_have_text("岬の灯台へ")
    expect(page.locator("#editor")).to_be_focused()
    expect(page.locator("#search")).to_have_value("")
    page.keyboard.insert_text("午後は")
    expect(page.locator("#editor")).to_contain_text("午後は岬の灯台へ")


def check_search_latest_query(page: Page, url: str) -> None:
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    search = page.locator("#search")

    search.fill("missing")
    search.fill("ＳＣＥＮＩＣ")

    expect(page.locator("#notes mark")).to_have_text("scenic")
    expect(page.locator("#empty")).to_be_hidden()
    search.fill("missing")
    expect(page.locator("#empty")).to_be_visible()
    expect(page.locator("#notes mark")).to_have_count(0)
    search.fill("coast")
    page.keyboard.press("Enter")
    expect(page.locator("#editor [data-found]")).to_contain_text("Coast")


def check_search_escape(page: Page, url: str) -> None:
    open_blank_note(page, url)
    page.keyboard.insert_text("岬へ")
    page.keyboard.press("Control+k")
    page.locator("#search").fill("海")

    page.keyboard.press("Escape")
    expect(page.locator("#search")).to_have_value("")
    page.keyboard.press("Escape")

    expect(page.locator("#editor")).to_be_focused()
    page.keyboard.insert_text("向かう")
    expect(page.locator("#editor")).to_have_text("岬へ向かう")


def check_preferences_resume_selection(page: Page, url: str) -> None:
    page.goto(url)
    heading = page.locator("#editor h1")
    heading.evaluate("(node) => getSelection().collapse(node.firstChild, 5)")

    page.locator("#display-open").click()
    page.locator("[value=mono] + span").click()
    page.keyboard.press("Escape")
    expect(page.locator("#editor")).to_be_focused()
    page.keyboard.insert_text("work")

    expect(heading).to_have_text("Fieldwork notes")


def check_search_excludes_trash(page: Page, url: str) -> None:
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    trash_current(page)
    expect(page.locator("#editor")).to_be_empty()

    page.locator("#search").fill("scenic")

    expect(page.locator("#empty")).to_be_visible()
    expect(page.locator("#notes mark")).to_have_count(0)
    expect(page.locator("#note-count")).to_have_text("0 / 1")


def check_reopen_recent_note_after_another_tab(page: Page, url: str) -> None:
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    other = page.context.new_page()
    other.goto(url)
    expect(other.locator("#editor h1")).to_have_text("Field notes")
    page.locator("#new-note").click()
    expect(page.locator("#editor")).to_be_empty()
    replace_document(other, "# Field notes\n\n砂浜と貝がら")
    expect(other.locator("#draft-status")).to_have_text("Saved locally")
    other.close()

    page.locator("#search").fill("貝がら")
    page.keyboard.press("Enter")

    expect(page.locator("#editor > p")).to_have_text("砂浜と貝がら")


def check_reopen_evicted_note(page: Page, url: str) -> None:
    open_blank_note(page, url)
    page.keyboard.insert_text("青い屋根")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    for title in ("木立の道", "家に帰ろう", "木箱の中", "もう春だ"):
        page.locator("#new-note").click()
        expect(page.locator("#editor")).to_be_empty()
        page.keyboard.insert_text(title)
        expect(page.locator("#draft-status")).to_have_text("Saved locally")

    page.locator("#notes").get_by_text("青い屋根").click()

    expect(page.locator("#editor")).to_have_text("青い屋根")
    expect(page.locator(".editor-controls")).to_have_count(3)
    page.keyboard.insert_text("の家")
    expect(page.locator("#editor")).to_have_text("青い屋根の家")
    page.keyboard.press("Control+z")
    expect(page.locator("#editor")).to_have_text("青い屋根")


def check_mobile_note_selection_closes_sidebar(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 390, "height": 844})
    page.goto(url)
    page.get_by_role("button", name="Toggle sidebar").click()
    expect(page.get_by_role("searchbox")).to_be_focused()

    page.keyboard.press("Tab")
    expect(page.locator("#new-note")).to_be_focused()
    page.keyboard.press("Enter")

    expect(page.get_by_role("navigation", name="Notes")).to_be_hidden()
    expect(page.get_by_role("textbox", name="Visual editor")).to_be_focused()
    expect(page.locator("#title")).to_have_text("Untitled")


def check_quick_note(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 320, "height": 568})
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    expect(page.locator("#sidebar")).to_be_hidden()
    assert page.locator("header").evaluate("node => node.offsetHeight <= 64")

    page.get_by_role("button", name="New note").click()
    expect(page.locator("#editor")).to_be_focused()
    page.keyboard.insert_text("今日の発見")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    page.reload()

    expect(page.locator("#editor > h1")).to_have_text("今日の発見")
    expect(page.locator("#title")).to_have_text("今日の発見")
    expect(page.locator(".note-row")).to_have_count(2)
    assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")


def check_mobile_export(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 375, "height": 650})
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    actions = page.get_by_role("button", name="Note actions")
    actions.click()
    page.get_by_role("button", name="Writing preferences").click()
    expect(page.locator("#actions-dialog")).to_be_hidden()
    expect(page.locator("#display-dialog")).to_be_visible()
    page.keyboard.press("Escape")

    actions.click()
    with page.expect_download() as event:
        page.get_by_role("button", name="Export Markdown").click()

    expect(page.locator("#actions-dialog")).to_be_hidden()
    assert event.value.suggested_filename == "Field notes.md"
    assert event.value.path().read_text(encoding="utf-8").startswith("# Field notes")


def check_resizing_note_actions(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 320, "height": 480})
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    page.locator("#actions-open").click()
    page.locator("#markdown").click()
    expect(page.locator("#source")).to_be_visible()
    expect(page.locator("#quick-edit")).to_be_visible()
    expect(page.locator("#quick-note")).to_be_hidden()
    page.locator("#actions-open").click()
    expect(page.locator("#actions-dialog")).to_be_visible()

    page.set_viewport_size({"width": 980, "height": 650})

    expect(page.locator("#actions-dialog")).to_be_hidden()
    expect(page.locator("#actions-open")).to_be_hidden()
    expect(page.locator("header #markdown")).to_have_attribute("aria-pressed", "true")
    page.locator("#markdown").click()
    expect(page.locator("#editor")).to_be_focused()


def check_mobile_creation_failure(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 390, "height": 720})
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    page.evaluate("""() => {
        Storage.prototype.setItem = () => {
            throw new DOMException("Full", "QuotaExceededError");
        };
    }""")

    page.locator("#quick-note").click()

    expect(page.locator("#create-error")).to_be_in_viewport()
    expect(page.locator("#new-note")).to_be_focused()
    expect(page.locator(".note-row")).to_have_count(1)
    page.keyboard.press("Escape")
    expect(page.locator("#editor h1")).to_have_text("Field notes")


def check_pinned_note(page: Page, url: str) -> None:
    open_blank_note(page, url)
    page.keyboard.insert_text("Daily journal")
    names = page.locator(".note-name")
    expect(names).to_have_text(["Field notes", "Daily journal"])
    row = page.locator(".note-row").filter(has_text="Daily journal")
    row.hover()
    pin = row.get_by_role("button", name="Pin note")
    expect(pin).to_have_attribute("aria-pressed", "false")

    pin.click()

    expect(names).to_have_text(["Daily journal", "Field notes"])
    expect(pin).to_be_focused()
    expect(pin).to_have_attribute("aria-pressed", "true")
    expect(pin).to_have_attribute("title", "Unpin note")
    page.reload()
    expect(names).to_have_text(["Daily journal", "Field notes"])
    expect(pin).to_have_attribute("aria-pressed", "true")
    trash_current(page)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    page.locator("#undo-trash").click()
    expect(page.locator("#editor")).to_have_text("Daily journal")
    expect(names).to_have_text(["Daily journal", "Field notes"])
    pin.focus()
    page.keyboard.press("Enter")
    expect(names).to_have_text(["Field notes", "Daily journal"])
    expect(pin).to_have_attribute("aria-pressed", "false")
    expect(pin).to_be_focused()


def check_pin_in_two_tabs(page: Page, url: str) -> None:
    open_blank_note(page, url)
    page.keyboard.insert_text("Draft")
    expect(page.locator("#title")).to_have_text("Draft")
    with page.context.new_page() as other:
        other.goto(url)
        other.locator(".note-row").last.hover()
        other.locator(".pin-note").last.click()
        expect(page.locator(".note-name").first).to_have_text("Draft")

        page.locator("#editor h1").evaluate(
            "(node) => getSelection().collapse(node.firstChild, 5)"
        )
        page.keyboard.insert_text(" revised")

        expect(other.locator(".note-name").first).to_have_text("Draft revised")
        expect(other.locator(".pin-note").first).to_have_attribute(
            "aria-pressed", "true"
        )
        expect(page.locator("#title")).to_have_text("Draft revised")


def check_pin_after_import(page: Page, url: str) -> None:
    open_blank_note(page, url)
    page.keyboard.insert_text("Map")
    expect(page.locator("#title")).to_have_text("Map")
    page.locator(".note-row").last.hover()
    page.locator(".pin-note").last.click()
    file = download_backup(page)
    choose_backup(page, file)
    page.get_by_role("checkbox", name="Select all").check()

    page.locator("#backup-add").click()

    expect(page.locator(".note-name")).to_have_text(
        ["Map", "Map (restored 1)", "Field notes", "Field notes (restored 1)"]
    )
    expect(page.locator(".pin-note[aria-pressed=true]")).to_have_count(2)
    page.reload()
    expect(page.locator(".pin-note[aria-pressed=true]")).to_have_count(2)


def check_visible_active_note(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 1050, "height": 590})
    page.goto(url)
    page.locator("#editor h1").wait_for()
    for index in range(12):
        drop_file(page, f"# Note {index}\n\n" + "walk\n\n" * 30)
        expect(page.locator("#title")).to_have_text(f"Note {index}")
    active = page.locator("#notes [aria-current=page]")
    expect(active).to_be_in_viewport(ratio=1)
    page.evaluate("window.scrollTo(0, document.body.scrollHeight)")
    offset = page.evaluate("scrollY")

    page.reload()

    expect(page.locator("#title")).to_have_text("Note 11")
    expect(active).to_be_in_viewport(ratio=1)
    page.wait_for_function("(previous) => Math.abs(scrollY - previous) < 3", arg=offset)
    page.keyboard.press("ControlOrMeta+k")
    page.locator("#search").fill("Note 7")
    page.keyboard.press("Enter")
    expect(page.locator("#title")).to_have_text("Note 7")
    expect(active).to_be_in_viewport(ratio=1)
    page.locator("#new-note").click()
    expect(page.locator("#title")).to_have_text("Untitled")
    expect(active).to_be_in_viewport(ratio=1)


def check_pin_failure(page: Page, url: str) -> None:
    page.goto(url)
    page.locator("#editor h1").wait_for()
    page.evaluate("""() => {
        Storage.prototype.setItem = () => {
            throw new DOMException("Full", "QuotaExceededError");
        };
    }""")
    page.locator(".note-row").hover()

    page.locator(".pin-note").click()

    expect(page.locator("#pin-error")).to_be_visible()
    expect(page.locator(".pin-note")).to_have_attribute("aria-pressed", "false")
    expect(page.locator("#editor h1")).to_have_text("Field notes")


def check_notes(page: Page, url: str) -> None:
    page.goto(url)
    notes = page.get_by_role("navigation", name="Notes")
    expect(notes.get_by_role("button", name="Field notes")).to_be_visible()
    notes.get_by_role("button", name="New note").click()
    editor = page.locator("#editor")
    expect(notes.get_by_role("button", name="Untitled")).to_have_attribute(
        "aria-current", "page"
    )
    page.keyboard.insert_text("Meeting notes")
    page.keyboard.press("Enter")
    page.keyboard.insert_text("Follow up tomorrow.")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")

    notes.get_by_role("button", name="Field notes").click()

    expect(editor.locator("h1")).to_have_text("Field notes")
    expect(editor.locator("th")).to_have_text(["Stop", "Plan"])
    expect(editor.locator("aside [data-extension-inline]")).to_have_text("Tide times")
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


def check_resume_writing(page: Page, url: str) -> None:
    open_blank_note(page, url)
    paragraphs = "\n\n".join(f"段落 {number}。春の山を歩く。" for number in range(90))
    replace_document(page, f"# 散歩\n\n{paragraphs}")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    middle = page.locator("#editor > p").nth(50)
    middle.evaluate("""node => {
        node.scrollIntoView({ block: "center" });
        getSelection().collapse(node.firstChild, 6);
    }""")
    offset = page.evaluate("window.scrollY")
    assert offset > 0

    page.get_by_role("button", name="Field notes").click()
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    page.get_by_role("button", name="散歩").click()
    expect(middle).to_be_in_viewport()
    assert page.evaluate("window.scrollY") == offset
    page.reload()

    expect(page.locator("#editor h1")).to_have_text("散歩")
    expect(middle).to_be_in_viewport()
    assert page.evaluate("window.scrollY") == offset
    page.get_by_role("button", name="散歩").click()
    expect(page.locator("#editor")).to_be_focused()
    page.keyboard.insert_text("再開。")
    expect(middle).to_have_text("段落 50。再開。春の山を歩く。")


def check_resume_per_tab(page: Page, url: str) -> None:
    open_blank_note(page, url)
    page.keyboard.insert_text("Draft")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    other = page.context.new_page()
    other.goto(url)
    expect(other.locator("#editor")).to_have_text("Draft")
    other.get_by_role("button", name="Field notes").click()
    expect(other.locator("#editor h1")).to_have_text("Field notes")

    page.reload()
    other.reload()

    expect(page.locator("#editor")).to_have_text("Draft")
    expect(other.locator("#editor h1")).to_have_text("Field notes")
    other.close()


def check_resume_after_another_tab_edits(page: Page, url: str) -> None:
    open_blank_note(page, url)
    page.keyboard.insert_text("AB")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    page.keyboard.press("ArrowLeft")
    other = page.context.new_page()
    other.goto(url)
    expect(other.locator("#editor")).to_have_text("AB")
    other.locator("#editor h1").evaluate(
        "node => getSelection().collapse(node.firstChild, 2)"
    )
    other.keyboard.insert_text("C")
    expect(other.locator("#draft-status")).to_have_text("Saved locally")

    page.reload()
    expect(page.locator("#editor")).to_have_text("ABC")
    page.keyboard.insert_text("D")

    expect(page.locator("#editor")).to_have_text("ABCD")
    other.close()


def check_history_restores_one_paragraph(page: Page, url: str) -> None:
    open_blank_note(page, url)
    replace_document(page, "# 散歩\n\nいつもの道。\n\n曲がり角。\n\nまた歩く。")
    paragraphs = page.locator("#editor > p")
    select = "node => getSelection().selectAllChildren(node)"
    paragraphs.first.evaluate(select)
    page.keyboard.insert_text("川沿いの道。")
    paragraphs.last.evaluate(select)
    page.keyboard.insert_text("明日も歩く。")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    page.reload()
    expect(paragraphs.first).to_have_text("川沿いの道。")

    page.get_by_role("button", name="Version history").click()
    slider = page.get_by_role("slider", name="Revision")
    slider.press("ArrowLeft")
    expect(page.locator("#history-summary")).to_have_text("2 changes")
    expect(page.locator(".history-line.saved mark").first).to_have_text("いつも")
    page.locator(".history-apply").first.click()

    expect(page.locator("#history-dialog")).to_be_hidden()
    expect(paragraphs).to_have_text(["いつもの道。", "曲がり角。", "明日も歩く。"])
    expect(page.locator("#editor")).to_be_focused()
    page.keyboard.press("Control+z")
    expect(paragraphs).to_have_text(["川沿いの道。", "曲がり角。", "明日も歩く。"])
    page.keyboard.press("Control+Shift+z")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    page.reload()
    expect(paragraphs).to_have_text(["いつもの道。", "曲がり角。", "明日も歩く。"])


def check_history_brings_back_a_table(page: Page, url: str) -> None:
    open_blank_note(page, url)
    replace_document(page, "# Plan\n\n| Time |\n| --- |\n| Noon |\n\nEnd")
    replace_document(page, "# Plan\n\nEnd")
    page.locator("#markdown").click()
    page.locator("#history-open").click()
    expect(page.locator("#history-content td")).to_have_text("Noon")

    page.get_by_role("button", name="Bring back").click()

    expect(page.locator("#source")).to_be_hidden()
    expect(page.locator("#editor td")).to_have_text("Noon")
    expect(page.locator("#editor > p")).to_have_text("End")
    page.keyboard.press("Control+z")
    expect(page.locator("#editor table")).to_have_count(0)


def check_history_requires_confirmation(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 360, "height": 640})
    page.emulate_media(color_scheme="dark")
    page.goto(url)
    heading = page.locator("#editor h1")
    heading.evaluate("node => getSelection().selectAllChildren(node)")
    page.keyboard.insert_text("新しい表題")
    page.locator("#actions-open").click()
    page.locator("#history-open").click()
    page.get_by_role("button", name="Preview").click()
    expect(page.locator("#history-content h1")).to_have_text("Field notes")
    expect(page.locator("#history-content td")).to_have_count(4)
    page.get_by_role("button", name="Restore version").click()
    confirm = page.get_by_role("button", name="Confirm restore")
    expect(confirm).to_be_in_viewport()
    assert page.locator("#history-dialog").evaluate(
        "node => node.scrollWidth === node.clientWidth"
    )
    page.get_by_role("button", name="Cancel").click()
    page.keyboard.press("Escape")
    expect(heading).to_have_text("新しい表題")

    page.locator("#actions-open").click()
    page.locator("#history-open").click()
    page.get_by_role("button", name="Restore version").click()
    confirm.click()

    expect(heading).to_have_text("Field notes")
    expect(page.locator("#editor td")).to_have_count(4)
    page.keyboard.press("Control+z")
    expect(heading).to_have_text("新しい表題")


def check_named_version_after_reload(page: Page, url: str) -> None:
    open_blank_note(page, url)
    replace_document(page, "# 原稿\n\n初めの言葉。\n\n次の段落。")
    page.locator("#history-open").click()
    page.locator("#history-save").click()
    name = page.get_by_role("textbox", name="Version name")
    expect(name).to_be_focused()
    name.fill("  ")
    expect(page.locator("#version-confirm")).to_be_disabled()
    name.fill("  初稿  ")
    name.press("Enter")
    expect(page.locator("#history-select option:checked")).to_have_text("初稿")
    expect(page.locator("#history-summary")).to_have_text("0 changes")
    page.keyboard.press("Escape")
    replace_document(page, "# 原稿\n\n新しい言葉。\n\n次の段落。\n\n結び。")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    page.reload()

    page.locator("#history-open").click()
    page.get_by_role("combobox", name="Compare with").select_option(label="初稿")
    expect(page.locator("#history-summary")).to_have_text("2 changes")
    page.locator(".history-apply").first.click()

    paragraphs = page.locator("#editor > p")
    expect(paragraphs).to_have_text(["初めの言葉。", "次の段落。", "結び。"])
    page.keyboard.press("Control+z")
    expect(paragraphs.first).to_have_text("新しい言葉。")
    page.locator("#new-note").click()
    expect(page.locator("#editor")).to_be_empty()
    page.locator("#history-open").click()
    expect(page.locator("#history-select")).to_be_hidden()
    expect(page.locator("#history-save")).to_be_disabled()


def check_naming_and_removing_an_earlier_edit(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 320, "height": 640})
    page.goto(url)
    page.locator("#editor h1").evaluate(
        "node => getSelection().selectAllChildren(node)"
    )
    page.keyboard.insert_text("新しい表題")
    page.locator("#actions-open").click()
    page.locator("#history-open").click()
    page.locator("#history-save").click()
    page.locator("#version-source").select_option(value="earlier")
    page.locator("#version-name").fill("見出しを変える前" * 9)
    page.locator("#version-confirm").click()
    expect(page.locator("#history-remove")).to_be_visible()
    expect(page.locator("#history-remove")).to_be_enabled()
    page.locator("#history-preview").click()
    expect(page.locator("#history-content h1")).to_have_text("Field notes")
    assert page.locator("#history-dialog").evaluate(
        "node => node.scrollWidth === node.clientWidth"
    )

    page.locator("#history-remove").click()
    expect(page.locator("#version-cancel")).to_be_focused()
    page.keyboard.press("Escape")
    expect(page.locator("#history-remove")).to_be_visible()
    page.locator("#history-remove").click()
    page.locator("#version-confirm").click()

    expect(page.locator("#history-select")).to_be_hidden()
    expect(page.locator("#history-range")).to_be_focused()
    expect(page.locator("#history-content h1")).to_have_text("Field notes")
    page.reload()
    expect(page.locator("#editor h1")).to_have_text("新しい表題")
    page.locator("#actions-open").click()
    page.locator("#history-open").click()
    expect(page.locator("#history-select")).to_be_hidden()
    expect(page.locator(".history-line.saved")).to_contain_text("Field notes")


def check_copy_only_the_selected_version(page: Page, url: str) -> None:
    open_blank_note(page, url)
    replace_document(page, "# Travel\n\nDiscarded draft")
    replace_document(page, "# Travel\n\n| Place |\n| --- |\n| 京都 |\n\n**Night**")
    page.locator("#history-open").click()
    page.locator("#history-save").click()
    page.locator("#version-name").fill("With table")
    page.locator("#version-confirm").click()
    expect(page.locator("#history-summary")).to_have_text("0 changes")
    page.keyboard.press("Escape")
    replace_document(page, "# Travel\n\nOriginal ending")
    page.locator("#markdown").click()
    page.locator("#history-open").click()
    page.locator("#history-select").select_option(label="With table")
    expect(page.locator("#history-content td")).to_have_text("京都")

    page.get_by_role("button", name="Open as copy").click()

    expect(page.locator("#title")).to_have_text("Copy of Travel")
    expect(page.locator("#source")).to_be_hidden()
    expect(page.locator("#editor")).to_be_focused()
    expect(page.locator("#editor h1")).to_have_text("Travel")
    expect(page.locator("#editor td")).to_have_text("京都")
    expect(page.locator("#editor strong")).to_have_text("Night")
    page.reload()
    expect(page.locator("#title")).to_have_text("Copy of Travel")
    page.locator("#history-open").click()
    expect(page.locator("#history-range")).to_have_attribute("max", "1")
    expect(page.locator("#history-select")).to_be_hidden()
    page.locator("#history-older").click()
    expect(page.locator("#history-copy")).to_be_disabled()
    page.locator("#history-preview").click()
    expect(page.locator("#history-content")).not_to_contain_text("Discarded draft")
    page.keyboard.press("Escape")
    page.locator("#editor h1").evaluate(
        "node => getSelection().selectAllChildren(node)"
    )
    page.keyboard.insert_text("Kyoto at night")
    expect(page.locator("#title")).to_have_text("Kyoto at night")
    page.get_by_role("button", name="Travel", exact=True).click()
    expect(page.locator("#title")).to_have_text("Travel")
    expect(page.locator("#editor p")).to_have_text("Original ending")
    page.locator("#history-open").click()
    expect(page.locator("#history-select option")).to_have_count(2)


def check_copy_preserves_unfinished_paragraphs(page: Page, url: str) -> None:
    open_blank_note(page, url)
    page.keyboard.insert_text("First")
    page.keyboard.press("Enter")
    page.keyboard.press("Enter")
    page.keyboard.insert_text("Last")
    page.set_viewport_size({"width": 320, "height": 568})
    page.locator("#actions-open").click()
    page.locator("#history-open").click()
    page.locator("#history-newer").click()
    expect(page.locator("#history-copy")).to_be_in_viewport()
    assert page.locator("#history-dialog").evaluate(
        "node => node.scrollWidth === node.clientWidth"
    )

    page.locator("#history-copy").click()

    expect(page.locator("#title")).to_have_text("Copy of First")
    expect(page.locator("#editor > :is(h1, p)")).to_have_text(["First", "", "Last"])
    page.reload()
    expect(page.locator("#editor > :is(h1, p)")).to_have_text(["First", "", "Last"])
    page.locator("#actions-open").click()
    page.locator("#history-open").click()
    page.locator("#history-copy").click()
    expect(page.locator("#title")).to_have_text("Copy 2 of First")


def check_copy_failure_preserves_original(page: Page, url: str) -> None:
    page.goto(url)
    page.locator("#history-open").click()
    page.evaluate("""() => {
        const setItem = Storage.prototype.setItem;
        Storage.prototype.setItem = function(key, value) {
            if (key === "stratalith-notes:local") {
                throw new DOMException("Note storage full", "QuotaExceededError");
            }
            return setItem.call(this, key, value);
        };
    }""")

    page.locator("#history-copy").click()

    expect(page.locator("#status")).to_contain_text("Note storage full")
    expect(page.locator(".note-row")).to_have_count(1)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    page.reload()
    expect(page.locator(".note-row")).to_have_count(1)
    expect(page.locator("#editor h1")).to_have_text("Field notes")


def check_restore_one_paragraph_after_clear(page: Page, url: str) -> None:
    open_blank_note(page, url)
    paragraphs = [f"第{index}段落の記録" for index in range(1, 66)]
    replace_document(page, "\n\n".join(paragraphs))
    page.keyboard.press("Control+a")
    page.keyboard.press("Backspace")
    expect(page.locator("#editor")).to_be_empty()
    page.locator("#history-open").click()
    expect(page.locator("#history-summary")).to_have_text("65 changes")
    expect(page.locator(".history-change")).to_have_count(30)

    more = page.get_by_role("button", name="Show more changes")
    more.press("Enter")
    expect(page.locator("#change-30")).to_be_focused()
    more.press("Enter")
    expect(page.locator("#change-60")).to_be_focused()
    expect(more).to_have_count(0)
    page.locator(".history-change").last.get_by_role(
        "button", name="Bring back"
    ).click()

    expect(page.locator("#editor > :is(h1, p)")).to_have_text([paragraphs[-1]])
    page.keyboard.press("Control+z")
    expect(page.locator("#editor")).to_be_empty()
    page.keyboard.press("Control+z")
    expect(page.locator("#editor > :is(h1, p)")).to_have_text(paragraphs)


def check_remove_an_addition_from_the_first_edit(page: Page, url: str) -> None:
    open_blank_note(page, url)
    replace_document(page, "First\n\nSecond\n\nLast")
    page.locator("#history-open").click()
    page.locator("#history-older").click()
    expect(page.locator("#history-summary")).to_have_text("3 changes")

    page.get_by_role("button", name="Remove addition").nth(1).click()

    expect(page.locator("#editor > :is(h1, p)")).to_have_text(["First", "Last"])
    page.keyboard.press("Control+z")
    expect(page.locator("#editor > :is(h1, p)")).to_have_text(
        ["First", "Second", "Last"]
    )


def check_resume_after_review(page: Page, url: str) -> None:
    open_blank_note(page, url)
    replace_document(page, "\n\n".join(f"散歩道 {index}" for index in range(120)))
    paragraph = page.locator("#editor > p").nth(64)
    paragraph.evaluate("""node => {
        node.scrollIntoView({block: "center"});
        getSelection().collapse(node.firstChild, 2);
    }""")
    # Locator.click scrolls the sticky header into view before the first pointer event.
    button = page.locator("#history-open").bounding_box()
    assert button is not None
    offset = page.evaluate("window.scrollY")
    page.mouse.click(
        button["x"] + button["width"] / 2, button["y"] + button["height"] / 2
    )
    page.locator("#history-newer").click()
    page.locator("#history-preview").click()
    page.locator("#history-content p").last.scroll_into_view_if_needed()

    page.keyboard.press("Escape")

    expect(page.locator("#editor")).to_be_focused()
    assert page.evaluate("window.scrollY") == offset
    page.keyboard.insert_text("の帰り")
    expect(paragraph).to_have_text("散歩の帰り道 65")
    page.locator("#history-open").click()
    page.get_by_role("button", name="Close history").click()
    expect(page.locator("#editor")).to_be_focused()
    page.keyboard.insert_text("の")
    expect(paragraph).to_have_text("散歩の帰りの道 65")


def check_history_landscape_and_source(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 667, "height": 375})
    page.goto(url)
    page.locator("#editor h1").evaluate(
        "node => getSelection().collapse(node.firstChild, 5)"
    )
    page.locator("#actions-open").click()
    page.locator("#markdown").click()
    page.locator("#actions-open").click()
    page.locator("#history-open").click()
    page.locator("#history-preview").click()

    height = page.locator("#history-content").evaluate("node => node.clientHeight")
    page.keyboard.press("Escape")

    assert height >= 150
    expect(page.locator("#source")).to_be_visible()
    expect(page.locator("#editor")).to_be_hidden()
    page.locator("#quick-edit").click()
    page.keyboard.insert_text("work")
    expect(page.locator("#editor h1")).to_have_text("Fieldwork notes")


def check_history_rejects_a_stale_comparison(page: Page, url: str) -> None:
    open_blank_note(page, url)
    replace_document(page, "# Draft\n\nStart")
    page.keyboard.insert_text(" here")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    page.locator("#history-open").click()
    other = page.context.new_page()
    other.goto(url)
    expect(other.locator("#editor p")).to_have_text("Start here")
    other.keyboard.insert_text(" too")
    expect(other.locator("#draft-status")).to_have_text("Saved locally")

    page.locator(".history-apply").click()

    expect(page.locator("#history-message")).to_contain_text("Another tab")
    expect(page.locator("#history-restore")).to_be_disabled()
    page.reload()
    expect(page.locator("#editor p")).to_have_text("Start here too")
    other.close()


def check_cancel_delete(page: Page, url: str) -> None:
    page.goto(url)
    row = page.locator(".note-row").filter(has_text="Field notes")
    row.hover()
    button = row.get_by_role("button", name="Delete note")
    button.click()
    dialog = page.get_by_role("dialog", name="Delete “Field notes”?")
    expect(dialog.get_by_role("button", name="Cancel")).to_be_focused()

    page.keyboard.press("Escape")

    expect(dialog).to_be_hidden()
    expect(button).to_be_focused()
    button.click()
    dialog.get_by_role("button", name="Cancel").click()
    expect(dialog).to_be_hidden()
    expect(page.locator("#editor h1")).to_have_text("Field notes")


def check_delete_selected_note(page: Page, url: str) -> None:
    page.goto(url)
    page.get_by_role("button", name="New note").click()
    expect(page.locator("#title")).to_have_text("Untitled")
    page.keyboard.insert_text("Meeting")
    expect(page.locator("#title")).to_have_text("Meeting")
    page.get_by_role("button", name="Markdown source").click()
    row = page.locator(".note-row").filter(has_text="Meeting")
    row.hover()
    row.get_by_role("button", name="Delete note").click()

    page.get_by_role("dialog").get_by_role("button", name="Delete").click()

    expect(page.locator("#editor h1")).to_have_text("Field notes")
    expect(page.locator("#source")).to_be_hidden()
    expect(row).to_have_count(0)
    expect(page.locator(".editor-controls")).to_have_count(1)
    page.reload()
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    expect(page.locator(".note-row")).to_have_count(1)


def check_delete_inactive_note(page: Page, url: str) -> None:
    page.goto(url)
    page.get_by_role("button", name="New note").click()
    expect(page.locator("#title")).to_have_text("Untitled")
    page.keyboard.insert_text("Keep this text")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    row = page.locator(".note-row").filter(has_text="Field notes")
    row.hover()
    row.get_by_role("button", name="Delete note").click()

    page.get_by_role("dialog").get_by_role("button", name="Delete").click()

    expect(row).to_have_count(0)
    expect(page.locator("#editor")).to_have_text("Keep this text")
    page.reload()
    expect(page.locator("#editor")).to_have_text("Keep this text")
    expect(page.locator(".note-row")).to_have_count(1)


def trash_current(page: Page) -> None:
    row = page.locator(".note-row:has([aria-current])")
    row.hover()
    row.get_by_role("button", name="Delete note").click()
    page.locator("#confirm-delete").click()


def remove_unsaved_in_another_tab(page: Page, url: str) -> None:
    page.goto(url)
    heading = page.locator("#editor h1")
    heading.evaluate("(node) => getSelection().selectAllChildren(node)")
    with page.context.new_page() as peer:
        peer.goto(url)
        peer.locator("#editor h1").wait_for()
        fail_draft_writes(page)
        page.keyboard.insert_text("Keep this page")
        expect(page.locator("#retry-save")).to_be_visible()
        peer.locator(".note-row").hover()
        peer.locator(".delete-note").click()
        peer.locator("#confirm-delete").click()
        expect(peer.locator("#editor")).to_be_empty()
    expect(page.locator("#trash-count")).to_have_text("1")
    expect(page.locator("#editor")).to_be_empty()
    expect(page.locator("#unsaved-open")).to_be_visible()
    assert would_warn_on_exit(page)
    page.locator("#unsaved-open").click()


def check_removed_unfinished_draft(page: Page, url: str) -> None:
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    with page.context.new_page() as other:
        other.goto(url)
        expect(other.locator("#editor h1")).to_have_text("Field notes")
        fail_draft_writes(page)
        replace_document(page, "# 仮の原稿\n\n書き出し")
        page.keyboard.press("Enter")
        page.keyboard.press("Enter")
        page.keyboard.insert_text("続き")
        expect(page.locator("#retry-save")).to_be_enabled()
        trash_current(other)
        expect(other.locator("#editor")).to_be_empty()
    page.locator("#unsaved-open").click()

    with page.expect_download() as event:
        page.locator("#removed-download").click()

    assert event.value.suggested_filename == "仮の原稿.md"
    contents = event.value.path().read_text(encoding="utf-8")
    assert contents == "# 仮の原稿\n\n書き出し\n\n\n\n続き\n"
    expect(page.locator("#removed-message")).to_contain_text("Formatting may change")
    assert would_warn_on_exit(page)
    page.evaluate("delete document.body.dataset.full")
    page.locator("#removed-save").click()
    expect(page.locator("#editor > p")).to_have_text(["書き出し", "", "続き"])
    assert not would_warn_on_exit(page)


def check_removed_unsaved(page: Page, url: str) -> None:
    remove_unsaved_in_another_tab(page, url)
    expect(page.locator("#removed-preview")).to_contain_text("# Keep this page")
    with page.expect_download() as event:
        page.locator("#removed-download").click()
    assert event.value.suggested_filename == "Keep this page.md"
    assert "Keep this page" in event.value.path().read_text(encoding="utf-8")
    page.keyboard.press("Escape")
    assert would_warn_on_exit(page)
    page.locator("#unsaved-open").click()
    page.evaluate("delete document.body.dataset.full")

    page.get_by_role("button", name="Save as new note").click()

    expect(page.locator("#removed-dialog")).to_be_hidden()
    expect(page.locator("#editor h1")).to_have_text("Keep this page")
    expect(page.locator("#editor")).to_be_focused()
    expect(page.locator("#editor td p").first).to_have_text("Coast")
    expect(page.locator("#editor strong").first).to_have_text("one more stop")
    expect(page.locator("#save-warning")).to_be_hidden()
    assert not would_warn_on_exit(page)
    page.reload()
    expect(page.locator("#editor h1")).to_have_text("Keep this page")
    page.locator("#trash-open").click()
    expect(page.locator("#trash-list strong")).to_have_text("Field notes")


def check_discard_removed(page: Page, url: str) -> None:
    remove_unsaved_in_another_tab(page, url)
    page.locator("#removed-discard").click()
    expect(page.locator("#removed-cancel")).to_be_focused()
    page.locator("#removed-cancel").click()
    expect(page.locator("#removed-name")).to_have_text("Keep this page")
    assert would_warn_on_exit(page)

    page.locator("#removed-discard").click()
    page.locator("#removed-forget").click()

    expect(page.locator("#removed-dialog")).to_be_hidden()
    expect(page.locator("#save-warning")).to_be_hidden()
    assert not would_warn_on_exit(page)


def check_japanese_removed(page: Page, url: str) -> None:
    remove_unsaved_in_another_tab(page, url)
    page.set_viewport_size({"width": 320, "height": 600})
    expect(page.locator("#removed-heading")).to_have_text("未保存の原稿")
    assert page.locator("#removed-dialog").evaluate(
        "(dialog) => dialog.scrollWidth <= dialog.clientWidth"
    )

    page.get_by_role("button", name="別のノートに保存").click()

    expect(page.locator("#editor h1")).to_have_text("Keep this page")
    expect(page.locator("#save-warning")).to_be_hidden()


def check_trash_with_history(page: Page, url: str) -> None:
    open_blank_note(page, url)
    replace_document(page, "# 旅の記録\n\n旧版")
    page.locator("#history-open").click()
    page.locator("#history-save").click()
    page.locator("#version-name").fill("旅立ち")
    page.locator("#version-confirm").click()
    expect(page.locator("#history-select option:checked")).to_have_text("旅立ち")
    page.keyboard.press("Escape")
    replace_document(page, "# 旅の記録\n\n帰宅後")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")

    trash_current(page)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    page.reload()
    page.locator("#trash-open").click()
    expect(page.locator("#trash-list strong")).to_have_text("旅の記録")
    page.locator("#trash-list").get_by_role("button", name="Restore").click()

    expect(page.locator("#editor h1")).to_have_text("旅の記録")
    expect(page.locator("#editor p")).to_have_text("帰宅後")
    page.locator("#history-open").click()
    page.locator("#history-select").select_option(label="旅立ち")
    expect(page.locator("#history-content")).to_contain_text("旧版")


def check_undo_trash(page: Page, url: str) -> None:
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")

    trash_current(page)
    expect(page.locator("#editor")).to_be_empty()
    page.locator("#undo-trash").click()

    expect(page.locator("#editor h1")).to_have_text("Field notes")
    expect(page.locator("#trash-notice")).to_be_hidden()
    expect(page.locator("#trash-count")).to_be_empty()
    page.reload()
    expect(page.locator("#editor h1")).to_have_text("Field notes")


def check_other_tab_restores_note(page: Page, url: str) -> None:
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    trash_current(page)
    expect(page.locator("#editor")).to_be_empty()
    other = page.context.new_page()
    other.goto(url)
    expect(other.locator("#editor[contenteditable=true]")).to_be_empty()
    page.locator("#trash-open").click()
    page.locator("#trash-list .danger").click()
    expect(page.locator("#purge-dialog")).to_be_visible()

    other.locator("#trash-open").click()
    other.locator("#trash-list").get_by_role("button", name="Restore").click()

    expect(page.locator("#purge-dialog")).to_be_hidden()
    expect(page.locator("#trash-empty")).to_be_visible()
    expect(other.locator("#editor h1")).to_have_text("Field notes")
    other.close()


def download_backup(page: Page) -> Path:
    page.locator("#device").click()
    with page.expect_download() as event:
        page.locator("#backup-save").click()
    assert event.value.suggested_filename.endswith(".stratalith")
    page.locator("#storage-close").click()
    return event.value.path()


def choose_backup(page: Page, file: Path) -> None:
    page.locator("#device").click()
    with page.expect_file_chooser() as event:
        page.locator("#backup-pick").click()
    event.value.set_files(file)
    expect(page.locator("#backup-preview")).to_be_visible()


def check_backup_while_opening(page: Page, url: str) -> None:
    pending: list[Route] = []
    page.route("**/stratalith.wasm", lambda route: pending.append(route))
    with page.expect_request("**/stratalith.wasm"):
        page.goto(url, wait_until="commit")
    expect(page.locator(".note-row")).to_have_count(1)
    expect(page.locator("#status")).to_have_text("Loading…")
    expect(page.locator("#device")).to_be_disabled()
    expect(page.locator("#trash-open")).to_be_disabled()
    expect(page.locator("#import-note")).to_be_disabled()
    expect(page.locator("#notes")).to_have_js_property("inert", True)
    expect(page.locator("#guide-open")).to_be_enabled()

    pending[0].continue_()
    expect(page.locator("#editor h1")).to_have_text("Field notes")

    expect(page.locator("#notes")).to_have_js_property("inert", False)
    expect(page.locator("#trash-open")).to_be_enabled()
    expect(page.locator("#import-note")).to_be_enabled()
    expect(page.locator("#device")).to_be_enabled()
    assert download_backup(page).stat().st_size > 0


def check_backup_after_open_failure(page: Page, url: str) -> None:
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    replace_document(page, "# Late train\n\nThe last one leaves at eight.")
    expect(page.locator("#title")).to_have_text("Late train")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    page.route("**/stratalith.wasm", lambda route: route.abort())

    page.reload()

    expect(page.locator("#status")).to_contain_text("The editor couldn’t open")
    expect(page.locator("#device")).to_be_enabled()
    expect(page.locator("#import-note")).to_be_disabled()
    expect(page.locator("#editor")).not_to_have_attribute("contenteditable", "true")
    file = download_backup(page)
    page.unroute("**/stratalith.wasm")
    choose_backup(page, file)
    expect(page.locator("#backup-items li")).to_have_text(["Late train"])
    page.locator("#backup-add").click()
    expect(page.locator("#title")).to_have_text("Late train (restored 1)")
    expect(page.locator("#editor > p")).to_have_text("The last one leaves at eight.")


def check_japanese_retry_loading(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 320, "height": 568})
    page.route("**/stratalith.wasm", lambda route: route.abort(), times=1)
    page.goto(url)
    status = page.locator("#status")
    expect(status.get_by_role("heading", level=1)).to_have_text(
        "エディタを開けませんでした"
    )
    expect(page.locator("#quick-note")).to_be_disabled()
    expect(page.locator("#sidebar")).to_be_hidden()
    status.get_by_role("button", name="保存とバックアップ").click()
    expect(page.locator("#storage-dialog")).to_be_visible()
    page.locator("#storage-close").click()

    status.get_by_role("button", name="再読み込み").click()

    expect(page.locator("#editor h1")).to_have_text("海辺の散歩")
    expect(status).to_be_hidden()
    expect(page.locator("#quick-note")).to_be_enabled()


def check_restore_in_fresh_browser(page: Page, url: str) -> None:
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    trash_current(page)
    expect(page.locator("#editor[contenteditable=true]")).to_be_empty()
    replace_document(page, "# 旅の記録\n\n朝の港")
    page.locator("#history-open").click()
    page.locator("#history-save").click()
    page.locator("#version-name").fill("出発")
    page.locator("#version-confirm").click()
    expect(page.locator("#history-select option:checked")).to_have_text("出発")
    page.keyboard.press("Escape")
    replace_document(page, "# 旅の記録\n\n夜の港")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    file = download_backup(page)
    browser = page.context.browser
    assert browser

    with browser.new_context(locale="en-US") as context:
        other = context.new_page()
        other.goto(url)
        expect(other.locator("#editor h1")).to_have_text("Field notes")
        choose_backup(other, file)
        expect(other.locator("#backup-items li")).to_have_text(["旅の記録"])
        other.locator("#backup-add").click()
        expect(other.locator("#editor h1")).to_have_text("旅の記録")
        other.reload()

        expect(other.locator("#editor > p")).to_have_text("夜の港")
        expect(other.locator(".note-row")).to_have_count(2)
        other.locator("#history-open").click()
        other.locator("#history-select").select_option(label="出発")
        expect(other.locator("#history-content")).to_contain_text("朝の港")
        other.keyboard.press("Escape")
        expect(other.locator("#editor")).to_be_focused()
        other.keyboard.press("Control+z")
        expect(other.locator("#editor > p")).to_have_text("朝の港")
    expect(page.locator("#editor > p")).to_have_text("夜の港")


def reject_stored_blobs(page: Page) -> None:
    page.add_init_script(
        """(() => {
            const add = IDBObjectStore.prototype.add;
            IDBObjectStore.prototype.add = function(value, key) {
                if (value instanceof Blob || value?.content instanceof Blob) {
                    throw new DOMException("Blob not supported", "DataCloneError");
                }
                return add.call(this, value, key);
            };
        })()"""
    )


def backup_with_matching_titles(page: Page, url: str) -> Path:
    page.goto(url)
    expect(page.locator("#editor[contenteditable=true] h1")).to_be_visible()
    replace_document(page, "# 港の記録\n\n朝の景色")
    expect(page.locator("#title")).to_have_text("港の記録")
    page.locator("#new-note").click()
    expect(page.locator("#editor[contenteditable=true]")).to_be_empty()
    replace_document(page, "# 港の記録\n\n夕方の景色")
    page.locator("#history-open").click()
    page.locator("#history-save").click()
    page.locator("#version-name").fill("日没前")
    page.locator("#version-confirm").click()
    expect(page.locator("#history-select option:checked")).to_have_text("日没前")
    page.keyboard.press("Escape")
    replace_document(page, "# 港の記録\n\n夜の景色")
    page.locator("#new-note").click()
    expect(page.locator("#editor[contenteditable=true]")).to_be_empty()
    replace_document(page, "# ＭＡＰ\n\n岬の灯台")
    expect(page.locator("#title")).to_have_text("ＭＡＰ")
    expect(page.locator("#draft-status[data-state=saved]")).to_be_visible()
    return download_backup(page)


def check_restore_selected_note(page: Page, url: str) -> None:
    file = backup_with_matching_titles(page, url)
    choose_backup(page, file)
    expect(page.locator("#backup-add")).to_be_disabled()
    expect(page.locator("#backup-items input")).to_have_count(3)
    expect(page.locator("#backup-items")).not_to_contain_text("夕方の景色")
    choice = page.get_by_role("checkbox", name="港の記録 夜の景色")
    choice.focus()
    page.keyboard.press("Space")
    expect(page.locator("#backup-all")).to_have_js_property("indeterminate", True)
    expect(page.locator("#backup-selected")).to_have_text("1 selected")

    page.locator("#backup-add").click()
    expect(page.locator("#title")).to_have_text("港の記録 (restored 1)")
    page.reload()

    expect(page.locator(".note-row")).to_have_count(4)
    expect(page.locator("#editor > p")).to_have_text("夜の景色")
    page.locator("#history-open").click()
    page.locator("#history-select").select_option(label="日没前")
    expect(page.locator("#history-content")).to_contain_text("夕方の景色")


def check_filter_backup_notes(page: Page, url: str) -> None:
    file = backup_with_matching_titles(page, url)
    choose_backup(page, file)
    field = page.get_by_role("searchbox", name="Filter by title or excerpt")
    field.fill("map")
    page.get_by_role("checkbox", name="Select matches (1)").check()
    field.fill("北極")
    expect(page.locator("#backup-empty")).to_be_visible()
    expect(page.locator("#backup-all")).to_be_disabled()
    field.fill("朝の")
    page.locator("#backup-all").check()
    expect(page.locator("#backup-selected")).to_have_text(
        "2 selected (1 outside search)"
    )
    field.press("Escape")

    expect(field).to_have_value("")
    expect(page.locator("#backup-selected")).to_have_text("2 selected")
    expect(page.locator("#backup-items input:checked")).to_have_count(2)
    page.locator("#backup-add").click()

    expect(page.locator(".note-row")).to_have_count(5)
    expect(page.locator("#notes")).to_contain_text("ＭＡＰ (restored 1)")
    page.locator("#notes").get_by_text("港の記録 (restored 1)").click()
    expect(page.locator("#editor > p")).to_have_text("朝の景色")


def check_backup_beyond_first_page(page: Page, url: str) -> None:
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    entries = [
        {"id": f"{index:032x}", "title": "", "copyLabel": f"Trip {index}"}
        for index in range(1, 43)
    ]
    page.evaluate(
        'catalog => localStorage.setItem("stratalith-notes:local", catalog)',
        json.dumps({"notes": entries, "trash": []}),
    )
    page.reload()
    expect(page.locator(".note-row")).to_have_count(42)
    file = download_backup(page)
    choose_backup(page, file)
    page.get_by_role("checkbox", name="Select all").check()
    expect(page.locator("#backup-selected")).to_have_text("42 selected")

    page.get_by_role("button", name="Show more notes").click()

    more = page.get_by_role("checkbox", name="Trip 41")
    expect(more).to_be_focused()
    expect(more).to_be_checked()
    expect(page.locator("#backup-items input:checked")).to_have_count(42)
    expect(page.locator("#backup-more")).to_be_hidden()
    page.locator("#backup-filter").fill("Trip 42")
    page.locator("#backup-all").uncheck()
    page.locator("#backup-filter").fill("")
    expect(page.locator("#backup-add")).to_have_text("Add 41 notes")
    page.locator("#backup-add").click()
    expect(page.locator(".note-row")).to_have_count(83)
    expect(page.locator("#notes")).not_to_contain_text("Trip 42 (restored 1)")


def check_japanese_restore_choice(page: Page, url: str) -> None:
    file = backup_with_matching_titles(page, url)
    choose_backup(page, file)
    page.get_by_role("checkbox", name="すべて選択").check()
    expect(page.locator("#backup-selected")).to_have_text("計3件を選択")
    page.locator("#backup-filter").fill("港の記録")
    page.get_by_role("checkbox", name="検索結果2件を選択").uncheck()
    expect(page.locator("#backup-selected")).to_have_text("計1件を選択（検索外1件）")
    page.get_by_role("button", name="キャンセル").click()

    page.locator("#backup-file").set_input_files(file)
    expect(page.locator("#backup-preview")).to_be_visible()

    expect(page.locator("#backup-filter")).to_have_value("")
    expect(page.locator("#backup-add")).to_be_disabled()
    expect(page.locator("#backup-selected")).to_have_text("計0件を選択")
    page.set_viewport_size({"width": 320, "height": 568})
    page.get_by_text("朝の景色", exact=True).click()
    page.get_by_role("button", name="1件を追加").click()
    expect(page.locator("#title")).to_have_text("港の記録（復元 1）")
    expect(page.locator(".note-row")).to_have_count(4)


def check_backup_without_blob_storage(page: Page, url: str) -> None:
    reject_stored_blobs(page)
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    page.locator("#history-open").click()
    page.locator("#history-save").click()
    page.locator("#version-name").fill("Original")
    page.locator("#version-confirm").click()
    expect(page.locator("#history-select option:checked")).to_have_text("Original")
    page.keyboard.press("Escape")
    replace_document(page, "# New title")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    choose_backup(page, download_backup(page))

    page.locator("#backup-add").click()
    expect(page.locator("#notes .note-row")).to_have_count(2)
    page.reload()

    expect(page.locator("#editor h1")).to_have_text("New title")
    page.locator("#history-open").click()
    page.locator("#history-select").select_option(label="Original")
    expect(page.locator("#history-content")).to_contain_text("Field notes")


def check_backup_keeps_existing_notes(page: Page, url: str) -> None:
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    file = download_backup(page)
    replace_document(page, "# Field notes\n\nNewer text")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    choose_backup(page, file)
    page.locator("#backup-back").click()
    expect(page.locator("#backup-options")).to_be_visible()
    page.locator("#storage-close").click()
    expect(page.locator(".note-row")).to_have_count(1)

    choose_backup(page, file)
    page.locator("#backup-add").click()

    expect(page.locator("#title")).to_have_text("Field notes (restored 1)")
    expect(page.locator("#editor")).to_contain_text("Take the scenic route.")
    page.locator("#notes").get_by_text("Field notes", exact=True).click()
    expect(page.locator("#editor")).to_have_text("Field notesNewer text")


def check_backup_with_unfinished_notes(page: Page, url: str) -> None:
    open_blank_note(page, url)
    page.keyboard.insert_text("はじめに")
    page.keyboard.press("Enter")
    page.keyboard.press("Enter")
    page.keyboard.insert_text("おわりに")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    page.locator("#new-note").click()
    expect(page.locator("#editor")).to_be_empty()

    choose_backup(page, download_backup(page))
    page.get_by_role("checkbox", name="Select all").check()
    page.locator("#backup-add").click()
    expect(page.locator(".note-row")).to_have_count(6)
    page.locator("#notes").get_by_text("はじめに (restored 1)").click()

    expect(page.locator("#editor > :is(h1, p)")).to_have_text(
        ["はじめに", "", "おわりに"]
    )
    choose_backup(page, download_backup(page))
    expect(page.locator("#backup-items li")).to_have_count(6)


def check_corrupt_backup(page: Page, url: str) -> None:
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    file = bytearray(download_backup(page).read_bytes())
    file[-40] ^= 1
    page.locator("#device").click()

    page.locator("#backup-file").set_input_files(
        {
            "name": "draft.stratalith",
            "mimeType": "application/octet-stream",
            "buffer": bytes(file),
        }
    )

    expect(page.locator("#backup-status")).to_contain_text("Couldn’t read")
    expect(page.locator("#backup-add")).to_be_hidden()
    expect(page.locator(".note-row")).to_have_count(1)
    expect(page.locator("#editor h1")).to_have_text("Field notes")


def check_backup_catalog_full(page: Page, url: str) -> None:
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    file = download_backup(page)
    choose_backup(page, file)
    page.evaluate("""() => {
        Storage.prototype.setItem = () => {
            throw new DOMException("Full", "QuotaExceededError");
        };
    }""")
    count = """async () => {
        const db = await new Promise((ok,reject) => {
            const open = indexedDB.open('stratalith-editor');
            open.onsuccess = () => ok(open.result);
            open.onerror = () => reject(open.error);
        });
        const request = db.transaction('draft').objectStore('draft').count();
        db.close();
        return new Promise(ok => { request.onsuccess = () => ok(request.result); });
    }"""
    initial = page.evaluate(count)

    page.locator("#backup-add").click()

    expect(page.locator("#backup-status")).to_contain_text("Couldn’t restore")
    assert page.evaluate(count) == initial
    expect(page.locator(".note-row")).to_have_count(1)
    expect(page.locator("#editor h1")).to_have_text("Field notes")


def check_create_failure_preserves_original(page: Page, url: str) -> None:
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    page.evaluate("""() => {
        Storage.prototype.setItem = () => {
            throw new DOMException("Full", "QuotaExceededError");
        };
    }""")

    page.locator("#new-note").click()

    expect(page.locator("#create-error")).to_be_visible()
    expect(page.locator(".note-row")).to_have_count(1)
    expect(page.locator("#editor h1")).to_have_text("Field notes")


def check_delete_last_note(page: Page, url: str) -> None:
    page.goto(url)
    expect(page.locator("#editor h1")).to_have_text("Field notes")
    stale = page.context.new_page()
    stale.goto(url)
    expect(stale.locator("#editor h1")).to_have_text("Field notes")
    page.locator(".note-row").hover()
    page.get_by_role("button", name="Delete note").click()

    page.get_by_role("dialog").get_by_role("button", name="Delete").click()

    expect(page.locator("#title")).to_have_text("Untitled")
    expect(stale.locator("#title")).to_have_text("Untitled")
    expect(stale.locator("#editor")).to_have_text("")
    stale.close()
    expect(page.locator("#editor")).to_be_focused()
    page.locator("#trash-open").click()
    page.locator("#trash-list .danger").click()
    expect(page.locator("#purge-cancel")).to_be_focused()
    page.keyboard.press("Escape")
    expect(page.locator("#trash-list strong")).to_have_text("Field notes")
    page.locator("#trash-list .danger").click()
    page.locator("#purge-confirm").click()
    expect(page.locator("#trash-empty")).to_be_visible()
    page.locator("#trash-close").click()
    assert (
        page.evaluate(
            """() => new Promise((resolve, reject) => {
            const open = indexedDB.open("stratalith-editor");
            open.onerror = () => reject(open.error);
            open.onsuccess = () => {
                const db = open.result;
                const count = db.transaction("draft").objectStore("draft").count();
                count.onsuccess = () => resolve(count.result);
                db.close();
            };
        })"""
        )
        == 0
    )
    page.locator("#editor").focus()
    page.keyboard.insert_text("Fresh start")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    page.reload()
    expect(page.locator("#editor")).to_have_text("Fresh start")
    expect(page.locator(".note-row")).to_have_count(1)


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

    expect(stale.locator("#draft-status")).to_have_text("Saved locally")
    page.reload()
    heading = page.get_by_role("heading", level=1)
    expect(heading).to_have_count(1)
    expect(heading).to_contain_text("先に保存した編集")
    expect(heading).to_contain_text("別のタブの編集")
    expect(page.locator("#editor table")).to_have_count(1)
    page.keyboard.press("Control+z")
    expect(heading).to_have_text("先に保存した編集")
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
    page.keyboard.press("ControlOrMeta+v")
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

    page.keyboard.press("Meta+ArrowLeft" if sys.platform == "darwin" else "Home")
    page.keyboard.press(
        "Meta+Shift+ArrowRight" if sys.platform == "darwin" else "Shift+End"
    )
    assert page.evaluate("getSelection().toString()") == "d"


def paste_document(page: Page, url: str, markdown: str) -> None:
    page.goto(url)
    page.locator("#editor h1").wait_for()
    replace_document(page, markdown)


def replace_document(page: Page, markdown: str) -> None:
    page.locator("#editor").evaluate(
        """(editor, markdown) => {
            const clipboardData = new DataTransfer();
            clipboardData.setData("text/plain", markdown);
            getSelection().selectAllChildren(editor);
            editor.dispatchEvent(new ClipboardEvent("paste", {
                bubbles: true, cancelable: true, clipboardData,
            }));
        }""",
        markdown,
    )


def check_rtl_navigation(page: Page, url: str) -> None:
    paste_document(page, url, "# abc אבגד xyz")
    page.locator("#editor h1").evaluate("""(node) => {
        node.dir = "rtl";
        getSelection().collapse(node.firstChild, 6);
    }""")

    page.keyboard.press("ArrowLeft")

    assert page.evaluate("getSelection().focusOffset") == 7


def check_delete_empty_code_block(page: Page, url: str, key: str) -> None:
    paste_document(page, url, "```rs\ncode\n```")
    editor = page.locator("#editor")
    code = editor.locator("pre")
    code.evaluate("(node) => getSelection().selectAllChildren(node)")
    page.keyboard.press("Backspace")
    assert code.text_content() == ""
    code.click()

    page.keyboard.press(key)

    expect(code).to_have_count(0)
    expect(editor.locator("p")).to_be_visible()
    assert page.evaluate("getSelection().focusNode.nodeName") == "P"


def check_delete_blank_code_block(
    page: Page, url: str, key: str, offset: int, expected: str
) -> None:
    paste_document(page, url, ":::note\nasdf\n\n```rs\n\n```\n:::")
    editor = page.locator("#editor")
    code = editor.locator("aside pre")
    assert code.text_content() == "\n"
    code.evaluate(
        "(node, offset) => getSelection().collapse(node.firstChild, offset)", offset
    )

    page.keyboard.press(key)

    expect(code).to_have_count(1)
    assert code.text_content() == expected
    expect(code).to_have_attribute("data-language", "rs")
    expect(editor.locator("aside p")).to_have_text("asdf")
    assert code.evaluate("(node) => node.contains(getSelection().focusNode)")


def check_typed_blank_code(page: Page, url: str) -> None:
    paste_document(page, url, ":::note\nasdf\n\n```\n```\n:::")
    code = page.locator("#editor aside pre")
    code.click()
    page.keyboard.press("Enter")
    page.keyboard.press("Enter")
    page.keyboard.press("ArrowLeft")

    page.keyboard.press("Delete")
    page.keyboard.insert_text("日本語")

    assert code.text_content() == "\n日本語"
    expect(page.locator("#editor aside p")).to_have_text("asdf")


def check_preview_selection(page: Page, url: str, key: str) -> None:
    paste_document(page, url, ":::note\n```rs\n前後\n```\n:::")
    code = page.locator("#editor aside pre")
    code.evaluate("(node) => getSelection().collapse(node.firstChild, 3)")
    page.keyboard.press("ArrowDown")
    preview = page.locator("[data-paragraph-exit]")
    expect(preview).to_have_count(1)

    page.keyboard.press(key)

    expect(preview).to_have_count(0)
    assert code.text_content() == "前後\n"
    assert code.evaluate("(node) => node.contains(getSelection().anchorNode)")
    assert page.evaluate("!getSelection().isCollapsed") == (
        key in {"Shift+ArrowLeft", "Shift+ArrowUp"}
    )


def check_task_typing(page: Page, url: str) -> None:
    page.goto(url)
    page.get_by_role("button", name="New note").click()
    expect(page.get_by_role("button", name="Untitled")).to_have_attribute(
        "aria-current", "page"
    )
    editor = page.locator("#editor")
    tasks = editor.get_by_role("checkbox")

    page.keyboard.press("Enter")
    page.keyboard.type("[] ")
    page.keyboard.insert_text("親")
    page.keyboard.press("ControlOrMeta+Enter")
    page.keyboard.press("Enter")
    page.keyboard.press("Tab")
    page.keyboard.insert_text("子")
    page.keyboard.press("Enter")
    page.keyboard.insert_text("次の子")
    page.keyboard.press("Enter")
    page.keyboard.press("Shift+Tab")
    page.keyboard.insert_text("次の親")
    page.keyboard.press("Enter")
    page.keyboard.press("Enter")
    page.keyboard.insert_text("本文")

    expect(tasks).to_have_count(4)
    expect(tasks.first).to_be_checked()
    expect(tasks.nth(1)).not_to_be_checked()
    expect(editor.locator(":scope > ul > li > p")).to_have_text(["親", "次の親"])
    children = editor.locator("ul ul > li > p")
    expect(children).to_have_text(["子", "次の子"])
    expect(children.first).to_have_css("text-decoration-line", "none")
    expect(editor.locator("li > p").first).to_have_css(
        "text-decoration-line", "line-through"
    )
    expect(editor.locator(":scope > p")).to_have_text("本文")


def check_task_selection(page: Page, url: str) -> None:
    page.goto(url)
    page.get_by_role("button", name="New note").click()
    expect(page.get_by_role("button", name="Untitled")).to_have_attribute(
        "aria-current", "page"
    )
    editor = page.locator("#editor")
    page.keyboard.press("Enter")
    page.keyboard.type("[] task")
    label = editor.locator("li > p")
    checkbox = editor.get_by_role("checkbox")
    bounds = checkbox.bounding_box()
    assert bounds
    page.mouse.move(bounds["x"] + 6, bounds["y"] + 12)

    page.mouse.down()
    page.mouse.move(bounds["x"] + 18, bounds["y"] + 12, steps=4)
    during_press = page.evaluate("getSelection().isCollapsed")
    page.mouse.up()

    assert during_press
    assert page.evaluate("getSelection().isCollapsed")
    expect(checkbox).to_be_checked()
    expect(label).to_have_text("task")


def check_task_markers(page: Page, url: str) -> None:
    paste_document(
        page, url, "- plain\n- [ ] task\n  - nested\n- [x] done\n\n1. [ ] numbered"
    )
    editor = page.locator("#editor")
    items = editor.locator(":scope > ul > li")
    checkbox = items.nth(1).get_by_role("checkbox")

    checkbox.click(position={"x": 21, "y": 12})

    expect(checkbox).to_be_checked()
    expect(checkbox).to_have_css("width", "24px")
    expect(checkbox).to_have_css("height", "24px")
    expect(items.first).not_to_have_css("list-style-type", "none")
    expect(items.nth(1)).to_have_css("list-style-type", "none")
    expect(items.nth(2)).to_have_css("list-style-type", "none")
    expect(items.nth(1).locator("li")).not_to_have_css("list-style-type", "none")
    expect(editor.locator("ol > li")).to_have_css("list-style-type", "decimal")


def check_rejoin_list(page: Page, url: str) -> None:
    paste_document(page, url, "- 先\n- 前後\n  - 子\n- 末")
    editor = page.locator("#editor")
    item = editor.locator("p", has_text="前後")
    item.evaluate("(node) => getSelection().collapse(node.firstChild, 1)")
    before = editor.inner_html()
    page.keyboard.press("Enter")
    split = editor.inner_html()
    assert split != before

    page.keyboard.press("Backspace")

    assert editor.inner_html() == before
    assert page.evaluate("getSelection().focusOffset") == 1
    page.keyboard.press("ControlOrMeta+z")
    assert editor.inner_html() == split
    page.keyboard.press("ControlOrMeta+Shift+z")
    assert editor.inner_html() == before


def check_code_enter_keys(page: Page, url: str) -> None:
    paste_document(page, url, ":::note\n```rs\n前後\n```\n:::")
    code = page.locator("#editor aside pre")
    code.evaluate("(node) => getSelection().collapse(node.firstChild, 1)")

    page.keyboard.press("Shift+Enter")
    assert code.text_content() == "前\n後\n"
    assert code.evaluate("(node) => node.contains(getSelection().focusNode)")
    assert page.evaluate("getSelection().focusOffset") == 2
    page.keyboard.press("ControlOrMeta+Enter")
    page.keyboard.insert_text("次")

    assert code.text_content() == "前\n後\n"
    expect(code).to_have_attribute("data-language", "rs")
    expect(page.locator("#editor aside pre + p")).to_have_text("次")


def check_delete_saved_cell(page: Page, url: str, key: str) -> None:
    paste_document(page, url, "|  |\n| --- |")
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    page.reload()
    editor = page.locator("#editor")
    editor.locator("th p").click()

    page.keyboard.press(key)

    expect(editor.locator("table")).to_have_count(0)
    expect(editor.locator(":scope > p")).to_be_visible()

    page.keyboard.press("Control+z")

    expect(editor.locator("th")).to_have_count(1)


def check_table_controls(page: Page, url: str) -> None:
    paste_document(page, url, "Intro\n\n| a | b |\n| :--- | ---: |\n| one | two |")
    table = page.locator("#editor table")
    table.locator("td").first.hover()

    page.get_by_role("button", name="Append column").click()

    expect(table.locator("th")).to_have_text(["a", "b", ""])
    expect(table.locator("td")).to_have_text(["one", "two", ""])


def check_table_selection(page: Page, url: str) -> None:
    page.goto(url)
    table = page.locator("#editor table")
    page.locator("#editor > p").first.hover()
    block = page.get_by_role("button", name="Move block").bounding_box()
    table.locator("th").first.hover()
    grip = page.get_by_role("button", name="Move table")
    handle = grip.bounding_box()
    row = page.get_by_role("button", name="Row options").bounding_box()
    assert block and handle and row
    assert handle["x"] == block["x"]
    assert handle["x"] + handle["width"] <= row["x"]
    assert handle["y"] + handle["height"] / 2 == row["y"] + row["height"] / 2
    dimensions = "t => [t.clientWidth, t.clientHeight, t.scrollWidth, t.scrollHeight]"
    before = table.evaluate(dimensions)

    grip.click()

    expect(table).to_have_attribute("data-block-selected", "")
    assert before[:2] == before[2:]
    assert table.evaluate(dimensions) == before
    page.keyboard.press("Shift+ArrowDown")
    expect(page.locator("#editor > [data-block-selected]")).to_have_count(2)
    assert table.evaluate(dimensions) == before


def check_wide_table_selection(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 320, "height": 640})
    paste_document(
        page, url, "Intro\n\n| A | B | C | D | E |\n| --- | --- | --- | --- | --- |"
    )
    table = page.locator("#editor table")
    table.evaluate("t => t.scrollLeft = t.scrollWidth")
    table.locator("th").last.hover()
    grip = page.get_by_role("button", name="Move table")
    handle = grip.bounding_box()
    row = page.get_by_role("button", name="Row options").bounding_box()
    assert handle and row
    assert 0 <= handle["x"] <= row["x"] - handle["width"]
    metrics = "t => [t.scrollLeft, t.scrollWidth, t.scrollHeight, t.clientHeight]"
    before = table.evaluate(metrics)

    grip.click()

    expect(table).to_have_attribute("data-block-selected", "")
    assert before[0] > 0
    assert before[2] == before[3]
    assert table.evaluate(metrics) == before


def check_drag_table(page: Page, url: str) -> None:
    paste_document(page, url, "Intro\n\n| Head |\n| --- |\n| Body |\n\nAfter")
    editor = page.locator("#editor")
    editor.locator("td").hover()
    grip = page.get_by_role("button", name="Move table")

    grip.drag_to(editor.locator("> p").last, target_position={"x": 10, "y": 24})

    expect(editor.locator("> p + table td")).to_have_text("Body")
    page.keyboard.press("Control+z")
    expect(editor.locator("> table + p")).to_have_text("After")


def check_table_edges(page: Page, url: str) -> None:
    page.goto(url)
    table = page.locator("#editor table")
    table.locator("td").first.hover()
    add_row = page.get_by_role("button", name="Append row")
    add_column = page.get_by_role("button", name="Append column")
    box = table.bounding_box()
    row = add_row.bounding_box()
    column = add_column.bounding_box()
    assert box and row and column
    bottom = box["y"] + box["height"]
    right = box["x"] + box["width"]
    x = column["x"] + column["width"] / 2
    y = row["y"] + row["height"] / 2

    page.mouse.move(box["x"] + 8, bottom + 1, steps=8)
    page.mouse.move(right - 6, bottom + 1, steps=12)
    page.mouse.move(x, y, steps=6)
    expect(add_row).to_be_visible()
    page.mouse.move(x, box["y"] + 6, steps=10)
    page.mouse.click(x, box["y"] + 6)

    expect(table.locator("th")).to_have_count(3)
    expect(add_column).to_be_visible()
    page.mouse.click(x, box["y"] + 6)
    expect(table.locator("th")).to_have_count(4)
    page.mouse.move(box["x"] + 6, y, steps=8)
    page.mouse.click(box["x"] + 6, y)
    expect(table.locator("tr")).to_have_count(4)
    expect(add_row).to_be_visible()
    page.mouse.move(right + column["width"] + 10, box["y"] + 4, steps=8)
    expect(add_column).to_be_hidden()


def check_wide_table_edges(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 320, "height": 640})
    paste_document(
        page, url, "Intro\n\n| A | B | C | D | E |\n| --- | --- | --- | --- | --- |"
    )
    table = page.locator("#editor table")
    table.locator("th").first.hover()
    column = page.get_by_role("button", name="Append column")
    expect(column).to_be_in_viewport()

    column.click()
    column.click()

    expect(table.locator("th")).to_have_count(7)
    expect(table.locator("th").last).to_be_in_viewport()
    expect(column).to_be_in_viewport()
    assert page.evaluate("document.body.scrollWidth === innerWidth")
    page.keyboard.insert_text("予定")
    expect(table.locator("th").last).to_have_text("予定")
    expect(table.locator("th").last).to_be_in_viewport()
    page.keyboard.press("Tab")
    expect(table.locator("td").first).to_be_in_viewport()


def check_tall_table_edges(page: Page, url: str) -> None:
    paste_document(
        page, url, "Intro\n\n| a | b |\n| --- | --- |\n" + "| one | two |\n" * 48
    )
    page.evaluate("window.scrollTo(0, 0)")
    table = page.locator("#editor table")
    first = table.locator("th").first

    first.hover()

    row = page.get_by_role("button", name="Append row")
    column = page.get_by_role("button", name="Append column")
    expect(row).not_to_be_in_viewport()
    expect(column).to_be_in_viewport()
    table_box = table.bounding_box()
    column_box = column.bounding_box()
    assert table_box and column_box
    assert column_box["y"] == table_box["y"]
    assert column_box["x"] >= table_box["x"] + table_box["width"]


def check_row_menu(page: Page, url: str) -> None:
    paste_document(page, url, "Intro\n\n| a | b |\n| --- | --- |\n| one | two |")
    table = page.locator("#editor table")
    table.locator("td").first.hover()
    page.get_by_role("button", name="Row options").click()

    page.get_by_role("button", name="Insert row above").click()

    expect(table.locator("td")).to_have_text(["", "", "one", "two"])


def check_column_drag(page: Page, url: str) -> None:
    paste_document(page, url, "Intro\n\n| a | b |\n| :--- | ---: |\n| one | two |")
    table = page.locator("#editor table")
    table.locator("th").first.hover()
    grip = page.get_by_role("button", name="Column options")
    last = table.locator("th").last
    bounds = last.bounding_box()
    assert bounds

    grip.drag_to(last, target_position={"x": bounds["width"] * 0.75, "y": 10})

    expect(table.locator("th")).to_have_text(["b", "a"])
    expect(table.locator("td")).to_have_text(["two", "one"])
    expect(last).to_have_css("text-align", "left")


def check_drag_parent_moves_sublist(page: Page, url: str) -> None:
    page.goto(url)
    labels = page.locator("#editor > ul > li > p")
    labels.first.hover()
    grip = page.get_by_role("button", name="Move list item")

    grip.drag_to(labels.last, target_position={"x": 15, "y": 23})

    expect(labels).to_have_text(["Pack a camera", "Explore the coast"])
    expect(labels.last.locator("+ ul li")).to_have_text("Walk the headland")
    page.get_by_role("button", name="Markdown source").click()
    expect(page.locator("#source")).to_contain_text(
        "- Pack a camera\n- Explore the coast\n  - Walk the headland"
    )


def check_drag_item_between_paragraphs(page: Page, url: str) -> None:
    paste_document(
        page, url, "Intro\n\nBefore\n\nAfter\n\n- Parent\n  - Child\n- Other"
    )
    editor = page.locator("#editor")
    editor.locator("> ul > li > p").first.hover()
    grip = page.get_by_role("button", name="Move list item")

    grip.drag_to(editor.locator("> p").first, target_position={"x": 10, "y": 23})

    expect(editor.locator("> ul")).to_have_count(2)
    expect(editor.locator("> p + ul > li > p")).to_have_text(["Parent", "Other"])
    expect(editor.locator("> ul + p")).to_have_text("After")
    expect(editor.locator("> ul ul li")).to_have_text("Child")
    page.keyboard.press("Control+z")
    expect(editor.locator("> ul")).to_have_count(1)
    page.keyboard.press("Control+Shift+z")
    expect(editor.locator("> ul")).to_have_count(2)
    expect(page.get_by_text("Saved locally", exact=True)).to_be_visible()
    page.reload()
    page.get_by_role("button", name="Markdown source").click()
    assert (
        "Before\n\n- Parent\n  - Child\n\nAfter\n\n- Other"
        in page.locator("#source").inner_text()
    )


def check_drag_last_item_after_leaving_list(page: Page, url: str) -> None:
    open_blank_note(page, url)
    page.keyboard.insert_text("Before")
    page.keyboard.press("Enter")
    page.keyboard.insert_text("After")
    page.keyboard.press("Enter")
    page.keyboard.type("- ")
    page.keyboard.insert_text("移動")
    page.keyboard.press("Enter")
    page.keyboard.press("Enter")
    editor = page.locator("#editor")
    editor.locator("li p").hover()
    grip = page.get_by_role("button", name="Move list item")

    grip.drag_to(editor.locator("> p").first, target_position={"x": 8, "y": 4})

    expect(editor.locator("> ul + p")).to_have_text("After")
    expect(editor.locator("> p:last-child")).to_have_text("")
    with page.expect_download() as event:
        page.get_by_role("button", name="Export Markdown").click()
    assert (
        event.value.path().read_text(encoding="utf-8")
        == "# Before\n\n- 移動\n\nAfter\n\n\n"
    )


def check_drag_item_scrolls_to_last_paragraph(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 1024, "height": 520})
    paste_document(
        page, url, "Intro\n\n- First\n- Second\n\n" + "Line\n\n" * 26 + "Last"
    )
    page.evaluate("window.scrollTo(0, 0)")
    editor = page.locator("#editor")
    editor.locator("li p").first.hover()
    grip = page.get_by_role("button", name="Move list item")
    last = editor.locator("> p").last
    expect(last).not_to_be_in_viewport()

    grip.hover()
    page.mouse.down()
    page.mouse.move(540, 514)
    expect(last).to_be_in_viewport(ratio=1)
    expect(page.locator('[data-axis="block"]')).to_be_visible()
    page.mouse.up()

    expect(editor.locator("> ul").first.locator("li")).to_have_text("Second")
    expect(editor.locator("> p:last-of-type + ul li")).to_have_text("First")
    expect(page.locator("[data-axis]")).to_have_count(0)


def check_drag_nested_task_past_table(page: Page, url: str) -> None:
    paste_document(
        page, url, "Intro\n\n- Plan\n  - [x] Done\n\n| Head |\n| --- |\n\nEnd"
    )
    editor = page.locator("#editor")
    editor.locator("li li p").hover()
    grip = page.get_by_role("button", name="Move list item")

    grip.drag_to(editor.locator("th"), target_position={"x": 10, "y": 32})

    expect(editor.locator("li li")).to_have_count(0)
    expect(editor.locator("> table + ul li")).to_have_text("Done")
    expect(editor.locator("> table + ul").get_by_role("checkbox")).to_be_checked()
    page.get_by_role("button", name="Markdown source").click()
    assert "\n\n- [x] Done\n\nEnd" in page.locator("#source").inner_text()


def check_drag_numbered_list_past_heading(page: Page, url: str) -> None:
    paste_document(page, url, "Intro\n\n7. Seven\n\n## Next\n\nEnd")
    editor = page.locator("#editor")
    editor.locator("ol li p").hover()
    grip = page.get_by_role("button", name="Move list item")

    grip.drag_to(editor.locator("h2"), target_position={"x": 20, "y": 30})

    expect(editor.locator("> ol")).to_have_count(1)
    expect(editor.locator("> h2 + ol li")).to_have_text("Seven")
    page.get_by_role("button", name="Markdown source").click()
    assert "## Next\n\n7. Seven\n\nEnd" in page.locator("#source").inner_text()


def drag_item_sideways(page: Page, distance: int) -> None:
    grip = page.get_by_role("button", name="Move list item")
    handle = grip.bounding_box()
    assert handle
    x = handle["x"] + handle["width"] / 2
    y = handle["y"] + handle["height"] / 2
    page.mouse.move(x, y)
    page.mouse.down()
    page.mouse.move(x + distance, y, steps=6)
    expect(page.locator('[data-axis="item"]')).to_be_visible()
    page.mouse.up()


def check_drag_loose_item_and_export(page: Page, url: str) -> None:
    paste_document(page, url, "Intro\n\n- First\n\n- Second")
    page.locator("#editor li p").last.hover()

    drag_item_sideways(page, 28)

    expect(page.locator("#editor li li p")).to_have_text("Second")
    page.get_by_role("button", name="Markdown source").click()
    source = page.locator("#source").inner_text()
    assert "- First\n\n  - Second" in source
    with page.expect_download() as event:
        page.get_by_role("button", name="Export Markdown").click()
    assert event.value.path().read_text(encoding="utf-8") == source


def check_drag_item_with_two_paragraphs(page: Page, url: str) -> None:
    paste_document(page, url, "Intro\n\n- First\n\n  More\n- Second\n\nBreak\n\n- Last")
    editor = page.locator("#editor")
    editor.locator("li p").first.hover()
    grip = page.get_by_role("button", name="Move list item")

    grip.drag_to(editor.locator("li p").last, target_position={"x": 12, "y": 4})

    expect(editor.locator("> ul").first.locator("li")).to_have_text("Second")
    expect(editor.locator("> ul").last.locator("li p")).to_have_text(
        ["First", "More", "Last"]
    )
    page.get_by_role("button", name="Markdown source").click()
    assert (
        "- Second\n\nBreak\n\n- First\n\n  More\n\n- Last"
        in page.locator("#source").inner_text()
    )


def check_drag_last_item_out_of_callout(page: Page, url: str) -> None:
    paste_document(page, url, "Intro\n\n:::note\n- Move\n:::\n\nAfter")
    editor = page.locator("#editor")
    editor.locator("aside li p").hover()
    grip = page.get_by_role("button", name="Move list item")

    grip.drag_to(editor.locator("> p").last, target_position={"x": 10, "y": 23})

    expect(editor.locator("aside > p")).to_have_text("")
    expect(editor.locator("> p + ul li")).to_have_text("Move")
    with page.expect_download() as event:
        page.get_by_role("button", name="Export Markdown").click()
    assert ":::note\n\n:::\n\nAfter\n\n- Move" in event.value.path().read_text(
        encoding="utf-8"
    )
    editor.locator("aside > p").click()
    page.keyboard.insert_text("New")
    expect(editor.locator("aside > p")).to_have_text("New")


def check_drag_indent_subtree(page: Page, url: str) -> None:
    paste_document(page, url, "Intro\n\n- First\n- Second\n  - Child\n- Third")
    labels = page.locator("#editor > ul > li > p")
    labels.nth(1).hover()

    drag_item_sideways(page, 28)

    expect(labels).to_have_text(["First", "Third"])
    expect(page.locator("#editor ul ul > li > p")).to_have_text(["Second", "Child"])
    expect(page.locator("#editor ul ul ul > li > p")).to_have_text("Child")
    page.keyboard.press("Control+z")
    expect(labels).to_have_text(["First", "Second", "Third"])
    page.keyboard.press("Control+Shift+z")
    expect(labels).to_have_text(["First", "Third"])
    page.locator("#editor ul ul > li > p").first.hover()
    drag_item_sideways(page, -28)
    expect(labels).to_have_text(["First", "Second", "Third"])
    expect(labels.nth(1).locator("+ ul li")).to_have_text("Child")


def check_drag_indent_appends_to_nested_list(page: Page, url: str) -> None:
    page.goto(url)
    page.locator("#editor > ul > li > p").last.hover()

    drag_item_sideways(page, 32)

    expect(page.locator("#editor ul ul")).to_have_count(1)
    expect(page.locator("#editor ul ul li")).to_have_text(
        ["Walk the headland", "Pack a camera"]
    )
    page.get_by_role("button", name="Markdown source").click()
    assert (
        "- Explore the coast\n  - Walk the headland\n  - Pack a camera"
        in page.locator("#source").inner_text()
    )


def check_drag_nested_item_to_parent_list(page: Page, url: str) -> None:
    page.goto(url)
    labels = page.locator("#editor > ul > li > p")
    page.locator("#editor li li p").hover()
    grip = page.get_by_role("button", name="Move list item")

    grip.drag_to(labels.last, target_position={"x": 15, "y": 23})

    expect(labels).to_have_text(
        ["Explore the coast", "Pack a camera", "Walk the headland"]
    )
    expect(page.locator("#editor li ul")).to_have_count(0)


def check_vertical_drag_keeps_nested_task_depth(page: Page, url: str) -> None:
    paste_document(page, url, "Intro\n\n- Parent\n  - [x] First\n  - [ ] Second")
    tasks = page.locator("#editor ul ul > li > p")
    tasks.first.hover()
    grip = page.get_by_role("button", name="Move list item")
    handle = grip.bounding_box()
    last = tasks.last.bounding_box()
    assert handle and last
    gutter = handle["x"] + handle["width"] / 2

    grip.hover()
    page.mouse.down()
    page.mouse.move(gutter, last["y"] + last["height"] * 0.8, steps=6)
    page.mouse.up()

    expect(tasks).to_have_text(["Second", "First"])
    expect(tasks.last.get_by_role("checkbox")).to_be_checked()
    expect(page.locator("#editor > ul > li")).to_have_count(1)


def check_ordered_item_move_history(page: Page, url: str) -> None:
    paste_document(page, url, "Intro\n\n1. First\n2. Second\n3. Third")
    labels = page.locator("#editor ol > li > p")
    labels.nth(1).hover()
    page.get_by_role("button", name="Move list item").click()
    page.get_by_role("button", name="Move up").click()

    page.keyboard.press("Control+z")
    restored = labels.all_text_contents()
    page.keyboard.press("Control+Shift+z")

    assert restored == ["First", "Second", "Third"]
    expect(labels).to_have_text(["Second", "First", "Third"])


def check_move_blocks(page: Page, url: str) -> None:
    paste_document(page, url, "# Title\n\nFirst\n\nSecond\n\nThird")
    editor = page.locator("#editor")
    editor.locator("> p").first.click()
    page.keyboard.press("Escape")
    page.keyboard.press("Shift+ArrowDown")
    editor.locator("> p").first.hover()

    page.get_by_role("button", name="Move block").drag_to(
        editor.locator("> p").last, target_position={"x": 10, "y": 24}
    )

    expect(editor.locator("> p")).to_have_text(["Third", "First", "Second"])
    expect(editor.locator("[data-block-selected]")).to_have_text(["First", "Second"])


def check_move_history(page: Page, url: str) -> None:
    paste_document(page, url, "# Title\n\nFirst\n\nSecond\n\nThird")
    editor = page.locator("#editor")
    editor.locator("> p").first.click()
    page.keyboard.press("Alt+Shift+ArrowDown")

    page.keyboard.press("Control+z")
    restored = editor.locator("> p").all_text_contents()
    page.keyboard.press("Control+Shift+z")

    assert restored == ["First", "Second", "Third"]
    expect(editor.locator("> p")).to_have_text(["Second", "First", "Third"])


def check_code_language(page: Page, url: str) -> None:
    paste_document(page, url, "```rs\ncode\n```")
    code = page.locator("#editor pre")
    code.hover()
    field = page.get_by_label("Code language")
    field.fill("typescript")

    field.press("Enter")

    expect(code).to_have_attribute("data-language", "typescript")
    expect(code).to_have_text("code")


def check_drag_heading_text(page: Page, url: str) -> None:
    word = "First"
    paste_document(page, url, f"{word} paragraph")
    heading = page.locator("#editor > h1")
    left, right, y = heading.evaluate(
        """(heading, word) => {
            const range = document.createRange();
            range.setStart(heading.firstChild, 0);
            range.setEnd(heading.firstChild, word.length);
            const { left, right, top, height } = range.getBoundingClientRect();
            return [left, right, top + height / 2];
        }""",
        word,
    )

    page.mouse.move(left + 1, y)
    page.mouse.down()
    page.mouse.move(right, y, steps=5)
    page.mouse.up()
    selection = page.evaluate("getSelection().toString()")

    expect(page.locator("#editor > [data-block-selected]")).to_have_count(0)
    assert selection == word


def check_drag_blocks(page: Page, url: str) -> None:
    paste_document(page, url, "First paragraph\n\n| a | b |\n| --- | --- |\n\nLast")
    editor = page.locator("#editor")
    selected = editor.locator("> [data-block-selected]")
    first = editor.locator("> h1").first.bounding_box()
    table = editor.locator("table").bounding_box()
    last = editor.locator("> p").last.bounding_box()
    assert first and table and last
    left = first["x"] - 12
    right = first["x"] + first["width"] + 12
    top = first["y"] + 12
    middle = table["y"] + 12

    page.mouse.move(left, top)
    page.mouse.down()
    page.mouse.move(left, middle, steps=6)
    expect(selected).to_have_count(2)
    page.mouse.move(left, top, steps=6)
    page.mouse.up()

    expect(selected).to_have_text(["First paragraph"])

    page.mouse.move(left, middle)
    page.mouse.down()
    page.mouse.move(left + 45, middle, steps=5)
    page.mouse.up()

    expect(editor.locator("table[data-block-selected]")).to_have_count(1)
    expect(selected).to_have_count(1)

    page.mouse.move(right, last["y"] + 12)
    page.mouse.down()
    page.mouse.move(right, middle, steps=6)
    page.mouse.up()

    expect(selected).to_have_count(2)
    expect(selected.last).to_have_text("Last")
    page.keyboard.press("Delete")
    expect(editor).to_have_text("First paragraph")
    page.keyboard.press("Control+z")
    expect(editor.locator("table")).to_have_count(1)


def check_select_all_table(page: Page, url: str) -> None:
    paste_document(page, url, "| a | b |\n| --- | --- |")
    editor = page.locator("#editor")
    editor.locator("th").last.click()

    page.keyboard.press("Control+a")
    page.keyboard.press("Backspace")
    page.keyboard.insert_text("New document")

    expect(editor.locator("table")).to_have_count(0)
    expect(editor).to_have_text("New document")


def check_typed_quote(page: Page, url: str) -> None:
    open_blank_note(page, url)
    page.keyboard.press("Enter")
    quote = page.locator("#editor > blockquote > p")

    page.keyboard.type("> ")

    expect(quote).to_be_visible()
    page.keyboard.insert_text("こんにちは")
    expect(quote).to_have_text("こんにちは")
    page.get_by_role("button", name="Markdown source").click()
    assert page.locator("#source").text_content() == "# \n\n> こんにちは\n"
    page.get_by_role("button", name="Markdown source").click()
    page.keyboard.press("Enter")
    with page.expect_download() as event:
        page.get_by_role("button", name="Export Markdown").click()
    assert (
        event.value.path().read_text(encoding="utf-8").rstrip() == "# \n\n> こんにちは"
    )
    page.locator("#editor > p").click()
    page.keyboard.type("3 > 2")
    expect(page.locator("#editor > p")).to_have_text("3 > 2")
    expect(quote).to_have_text("こんにちは")


def check_composed_quote(page: Page, url: str) -> None:
    open_blank_note(page, url)
    page.keyboard.press("Enter")
    editor = page.locator("#editor")

    editor.evaluate("""el => {
        el.dispatchEvent(new CompositionEvent("compositionstart", {bubbles: true}));
        el.dispatchEvent(new CompositionEvent("compositionend", {
            bubbles: true, data: "> こんにちは",
        }));
    }""")

    expect(editor.locator("> blockquote p")).to_have_text("こんにちは")
    page.keyboard.press("Control+z")
    expect(editor.locator("> p")).to_have_text("> こんにちは")
    page.keyboard.press("Control+Shift+z")
    page.keyboard.insert_text("！")
    expect(editor.locator("> blockquote p")).to_have_text("こんにちは！")


def check_quote_in_code_stays_literal(page: Page, url: str) -> None:
    open_blank_note(page, url)
    page.keyboard.press("Enter")
    page.keyboard.type("```")

    page.keyboard.insert_text("> こんにちは")

    expect(page.locator("#editor > pre")).to_have_text("> こんにちは")
    expect(page.locator("#editor blockquote")).to_have_count(0)
    page.get_by_role("button", name="Markdown source").click()
    expected = "# \n\n```\n> こんにちは\n```\n"
    assert page.locator("#source").text_content() == expected
    with page.expect_download() as event:
        page.get_by_role("button", name="Export Markdown").click()
    assert event.value.path().read_text(encoding="utf-8") == expected


def check_typed_callout(page: Page, url: str) -> None:
    page.goto(url)
    editor = page.locator("#editor")
    editor.locator("h1").click()
    page.keyboard.press("Control+a")
    page.keyboard.press("Backspace")
    page.keyboard.press("Enter")

    page.keyboard.insert_text(":::warning")
    page.keyboard.press("Enter")
    page.keyboard.insert_text("Caution")

    expect(editor.locator("aside[data-callout=warning] p")).to_have_text("Caution")


def check_saved_exit(page: Page, url: str, key: str) -> None:
    paste_document(
        page,
        url,
        "# こんにちは\n\n:::warning\n```\n中にも色々入れられるのいいね\n```\n:::",
    )
    editor = page.locator("#editor")
    code = editor.locator("aside pre")
    code.click()
    page.keyboard.press("ControlOrMeta+Enter")
    blank = editor.locator("aside pre + p")
    expect(blank).to_be_visible()
    expect(page.locator("#draft-status")).to_have_text("Saved locally")
    page.reload()
    blank.click()
    before = code.text_content()

    page.keyboard.press(key)

    expect(blank).to_have_count(0)
    assert code.text_content() == before
    assert code.evaluate("(node) => node.contains(getSelection().focusNode)")


def check_erase_exit_text(page: Page, url: str) -> None:
    paste_document(page, url, ":::warning\n```\ncode\n```\n:::")
    code = page.locator("#editor aside pre")
    code.evaluate("(node) => getSelection().collapse(node.firstChild, 4)")
    page.keyboard.press("ArrowDown")
    assert code.evaluate("(node) => node.contains(getSelection().focusNode)")
    assert (
        code.evaluate("""(node) => {
        const prefix = getSelection().getRangeAt(0).cloneRange();
        prefix.setStart(node, 0);
        return prefix.toString();
    }""")
        == "code\n"
    )
    page.keyboard.press("ArrowDown")
    page.keyboard.insert_text("文")
    blank = page.locator("#editor aside pre + p")
    expect(blank).to_have_text("文")

    page.keyboard.press("Backspace")
    page.keyboard.press("Backspace")

    expect(blank).to_have_count(0)
    expect(code).to_have_text("code")


def check_leave_callout(page: Page, url: str) -> None:
    paste_document(page, url, ":::note\nInside\n:::")
    editor = page.locator("#editor")
    editor.locator("aside p").evaluate("(p) => getSelection().collapse(p, 1)")

    page.keyboard.press("Enter")
    page.keyboard.press("Enter")
    page.keyboard.insert_text("Outside")

    expect(editor.locator("aside")).to_have_text("Inside")
    expect(editor.locator(":scope > p")).to_have_text("Outside")


def check_left_across_cells(page: Page, url: str) -> None:
    paste_document(page, url, "| a | b |\n| --- | --- |\n| first | second |")
    page.locator("#editor td p").last.evaluate(
        "(node) => getSelection().collapse(node.firstChild, 0)"
    )

    page.keyboard.press("ArrowLeft")

    assert page.evaluate("getSelection().focusNode.textContent") == "first"
    assert page.evaluate("getSelection().focusOffset") == 0


def check_back_tab_across_rows(page: Page, url: str) -> None:
    paste_document(page, url, "| a | b |\n| --- | --- |\n| x | y |")
    editor = page.locator("#editor")
    editor.locator("td").first.click()

    page.keyboard.press("Shift+Tab")

    assert page.evaluate("getSelection().focusNode.textContent") == "b"


def check_inline_atom(page: Page, url: str) -> None:
    paste_document(page, url, "See [[記事]] and $x$.")
    editor = page.locator("#editor")
    wiki = editor.locator("[data-extension-inline='example.wiki']")
    expect(wiki).to_have_text("記事")
    expect(editor.locator("var")).to_have_text("x")
    wiki.evaluate("(node) => getSelection().collapse(node.parentNode, 2)")

    page.keyboard.press("Backspace")

    expect(wiki).to_have_count(0)
    expect(editor).to_have_text("See  and x.")

    page.keyboard.press("Control+z")

    expect(wiki).to_have_text("記事")


def check_note_link(page: Page, url: str) -> None:
    page.goto(url)
    title = page.locator("#editor h1")
    link = page.locator("#editor").get_by_role("link", name="Tide times")
    expect(title).to_have_text("Field notes")
    title.click()
    title.evaluate("(node) => getSelection().collapse(node.firstChild, 5)")
    link.click()
    expect(page.locator("#linked-title")).to_have_text("Tide times")
    page.locator("#linked-create").click()
    expect(title).to_have_text("Tide times")
    expect(page.locator("#editor")).to_be_focused()
    page.keyboard.insert_text("High tide")
    expect(page.locator("#editor p")).to_have_text("High tide")

    page.get_by_role("button", name="Back to Field notes").click()
    expect(title).to_have_text("Field notes")
    expect(page.locator("#linked-back")).to_be_hidden()
    page.keyboard.insert_text(" trip")
    expect(title).to_have_text("Field trip notes")
    link.focus()
    page.keyboard.press("Enter")

    expect(title).to_have_text("Tide times")
    expect(page.locator("#editor p")).to_have_text("High tide")
    page.keyboard.insert_text(" at 6")
    expect(page.locator("#editor p")).to_have_text("High tide at 6")
    expect(page.locator("#notes .note-row")).to_have_count(2)
    page.locator("#markdown").click()
    page.get_by_role("button", name="Back to Field trip notes").click()
    expect(title).to_have_text("Field trip notes")
    page.reload()
    link.click()
    expect(title).to_have_text("Tide times")
    expect(page.locator("#editor p")).to_have_text("High tide at 6")


def check_literal_link_title(page: Page, url: str) -> None:
    page.goto(url)
    expect(page.locator("#editor h1")).to_be_visible()
    name = "**Draft** & ![cover](https://example.org/) #"
    drop_file(page, f"# Guide\n\nSee [[{name}]]")
    page.locator("#editor [role=link]").click()

    page.locator("#linked-create").click()

    expect(page.locator("#editor h1")).to_have_text(name)
    expect(page.locator("#editor h1 :is(strong, a, img, button)")).to_have_count(0)
    expect(page.locator("#editor > p")).to_be_empty()
    expect(page.locator("#draft-status")).to_have_text("Saved locally")


def check_ambiguous_note_link(page: Page, url: str) -> None:
    page.goto(url)
    expect(page.locator("#editor h1")).to_be_visible()
    drop_file(page, "# Tide times\n\nFirst forecast")
    expect(page.locator("#editor h1")).to_have_text("Tide times")
    expect(page.locator("#editor p")).to_have_text("First forecast")
    drop_file(page, "# ＴＩＤＥ　ＴＩＭＥＳ\n\nSecond forecast")
    expect(page.locator("#editor h1")).to_have_text("ＴＩＤＥ　ＴＩＭＥＳ")
    expect(page.locator("#editor p")).to_have_text("Second forecast")
    page.get_by_role("button", name="Field notes").click()

    page.locator("#editor [role=link]").click()
    choices = page.locator("#linked-choices button")
    expect(choices).to_have_count(2)
    choices.last.click()

    expect(page.locator("#editor h1")).to_have_text("ＴＩＤＥ　ＴＩＭＥＳ")
    expect(page.locator("#editor p")).to_have_text("Second forecast")
    expect(page.locator("#notes .note-row")).to_have_count(3)


def check_link_in_trash(page: Page, url: str) -> None:
    page.goto(url)
    link = page.locator("#editor [role=link]")
    link.click()
    page.locator("#linked-create").click()
    expect(page.locator("#editor h1")).to_have_text("Tide times")
    trash_current(page)

    link.click()
    page.locator("#linked-trash").click()

    expect(page.locator("#trash-list strong")).to_have_text("Tide times")
    page.locator("#trash-list").get_by_role("button", name="Restore").click()
    expect(page.locator("#editor h1")).to_have_text("Tide times")
    expect(page.locator("#notes .note-row")).to_have_count(2)


def check_note_link_in_two_tabs(page: Page, url: str) -> None:
    page.goto(url)
    page.locator("#editor [role=link]").click()
    expect(page.locator("#linked-create")).to_be_visible()
    other = page.context.new_page()
    other.goto(url)
    other.locator("#editor [role=link]").click()

    other.locator("#linked-create").click()
    expect(other.locator("#editor h1")).to_have_text("Tide times")
    expect(page.locator("#linked-create")).to_be_hidden()
    expect(page.locator("#linked-choices button")).to_have_count(1)
    trash_current(other)

    expect(page.locator("#linked-trash")).to_be_visible()
    expect(page.locator("#linked-choices button")).to_have_count(0)
    expect(page.locator("#notes .note-row")).to_have_count(1)
    other.close()


def check_japanese_note_link(page: Page, url: str) -> None:
    page.set_viewport_size({"width": 320, "height": 640})
    page.goto(url)
    link = page.locator("#editor").get_by_role("link", name="潮見表")
    link.click()
    page.keyboard.press("Escape")
    expect(page.locator("#notes .note-row")).to_have_count(1)

    link.click()
    page.get_by_role("button", name="ノートを作成", exact=True).click()

    expect(page.locator("#editor h1")).to_have_text("潮見表")
    back = page.get_by_role("button", name="「海辺の散歩」に戻る")
    expect(back).to_be_visible()
    assert page.evaluate("document.documentElement.scrollWidth <= innerWidth")
    back.click()
    expect(page.locator("#editor h1")).to_have_text("海辺の散歩")


def check_inline_shortcut(page: Page, url: str) -> None:
    page.goto(url)
    editor = page.locator("#editor")
    editor.locator("h1").click()
    page.keyboard.press("Control+a")
    page.keyboard.press("Backspace")

    page.keyboard.type("See [[Page]]")

    expect(editor.locator("[data-extension-inline]")).to_have_text("Page")


def check_diagram_preview(page: Page, url: str) -> None:
    paste_document(page, url, "```mermaid\nflowchart TD\nA --> B\n```")
    editor = page.locator("#editor")

    preview = editor.locator("figure figcaption")

    expect(preview).to_have_text("A → B")
    expect(editor.locator("figure pre")).to_have_text("flowchart TD\nA --> B")


def check_atomic_block(page: Page, url: str) -> None:
    paste_document(page, url, ":::pagebreak")
    editor = page.locator("#editor")
    atom = editor.locator("hr")
    expect(atom).to_have_count(1)

    page.keyboard.press("Backspace")

    expect(atom).to_have_count(0)
    expect(editor.locator("p")).to_have_count(1)


def main() -> None:
    assets = Path(__file__).resolve().parents[3] / "target" / "example-test"
    handler = partial(SimpleHTTPRequestHandler, directory=str(assets))
    with AssetServer(("127.0.0.1", 0), handler) as server:
        Thread(target=server.serve_forever, daemon=True).start()
        try:
            with sync_playwright() as playwright:
                # Opt in because the WebGPU test downloads about 900 MB.
                test_model = os.getenv("STRATALITH_TEST_MODEL") == "1"
                browser = playwright.chromium.launch(
                    channel="chrome", headless=not test_model
                )
                if test_model:
                    check_local_model_completion(
                        browser.new_page(locale="en-US"),
                        f"http://127.0.0.1:{server.server_port}/",
                    )
                page = browser.new_page(locale="en-US")
                page.goto(f"http://127.0.0.1:{server.server_port}/contracts.html")
                expect(page.locator("body")).to_have_text("PASS", timeout=30_000)
                with browser.new_context(locale="en-US") as context:
                    without_blobs = context.new_page()
                    reject_stored_blobs(without_blobs)
                    without_blobs.goto(
                        f"http://127.0.0.1:{server.server_port}/contracts.html"
                    )
                    expect(without_blobs.locator("body")).to_have_text(
                        "PASS", timeout=30_000
                    )
                check_offline(browser, assets)
                for touch in (check_touch_suggestion, check_touch_formatting):
                    with browser.new_context(
                        locale="en-US", has_touch=True, service_workers="block"
                    ) as context:
                        touch(
                            context.new_page(),
                            f"http://127.0.0.1:{server.server_port}/",
                        )
                for localized in (
                    check_japanese_editor,
                    check_japanese_mobile,
                    check_japanese_format_toolbar,
                    check_japanese_note_link,
                    check_japanese_web_link,
                    check_japanese_demo,
                    check_japanese_unsaved,
                    check_japanese_removed,
                    check_japanese_restore_choice,
                    check_japanese_retry_loading,
                ):
                    with browser.new_context(
                        locale="ja-JP", service_workers="block"
                    ) as context:
                        localized(
                            context.new_page(),
                            f"http://127.0.0.1:{server.server_port}/",
                        )
                for check in (
                    check_rtl_navigation,
                    check_markdown_download,
                    check_import_markdown,
                    check_invalid_markdown,
                    check_drop_markdown,
                    check_format_selection,
                    check_format_undo,
                    check_format_toolbar,
                    check_format_keyboard_navigation,
                    check_format_mixed_selection,
                    check_add_web_link,
                    check_edit_web_link,
                    check_remove_web_link,
                    check_imported_link,
                    check_mixed_links,
                    check_web_link_cancel,
                    check_demo_blocks_import,
                    check_import_image_privacy,
                    check_default_workspace,
                    check_writing_preferences,
                    check_language_switch,
                    check_long_note_heading,
                    check_writing_shortcuts,
                    check_reading_order,
                    check_fixed_title,
                    check_delete_title_block,
                    check_blank_title,
                    check_pasted_titles,
                    check_command_selection,
                    check_workspace_isolation,
                    check_demo_consent,
                    check_invalid_demo,
                    check_demo_pause,
                    check_without_webgpu,
                    check_suggestion_failure,
                    partial(check_manual_device_default, cores=4, memory=8),
                    partial(check_manual_device_default, cores=8, memory=4),
                    check_discard_suggestion_preference,
                    check_interrupted_suggestion_download,
                    check_metered_suggestions,
                    check_unavailable_adapter,
                    check_restore_suggestions,
                    check_restore_automatic_suggestions,
                    check_suggestion_recovery,
                    check_keep_automatic_suggestions,
                    check_suggestions_stay_off,
                    check_manual_completion,
                    check_suggestion_feedback,
                    check_suggestion_click_after_move,
                    check_matching_typing,
                    check_latest_completion,
                    check_scroll_during_completion,
                    check_dismissed_completion,
                    check_narrow_cell_preview,
                    check_empty_cell_completion,
                    partial(
                        check_markdown_completion,
                        selector="td p",
                        prefix="東",
                        prompt=(
                            "| 国 | 首都 |\n| --- | --- |\n"
                            "| 英国 | ロンドン |\n| 日本 | 東"
                        ),
                    ),
                    partial(
                        check_markdown_completion,
                        selector="h2",
                        prefix="手順",
                        prompt="## 手順",
                    ),
                    partial(
                        check_markdown_completion,
                        selector="li p",
                        prefix="設計",
                        prompt="- 企画\n- 設計",
                    ),
                    check_autosave,
                    check_save_failure,
                    check_recover_unfinished_draft,
                    check_unavailable_drafts,
                    check_unsaved_switch,
                    check_close_unsaved,
                    check_notes,
                    check_pinned_note,
                    check_pin_in_two_tabs,
                    check_pin_after_import,
                    check_visible_active_note,
                    check_pin_failure,
                    check_resume_writing,
                    check_resume_per_tab,
                    check_resume_after_another_tab_edits,
                    check_history_restores_one_paragraph,
                    check_history_brings_back_a_table,
                    check_history_requires_confirmation,
                    check_named_version_after_reload,
                    check_naming_and_removing_an_earlier_edit,
                    check_copy_only_the_selected_version,
                    check_copy_preserves_unfinished_paragraphs,
                    check_copy_failure_preserves_original,
                    check_restore_one_paragraph_after_clear,
                    check_remove_an_addition_from_the_first_edit,
                    check_resume_after_review,
                    check_history_landscape_and_source,
                    check_history_rejects_a_stale_comparison,
                    check_cancel_delete,
                    check_delete_selected_note,
                    check_delete_inactive_note,
                    check_delete_last_note,
                    check_trash_with_history,
                    check_removed_unsaved,
                    check_removed_unfinished_draft,
                    check_discard_removed,
                    check_undo_trash,
                    check_other_tab_restores_note,
                    check_create_failure_preserves_original,
                    check_backup_while_opening,
                    check_backup_after_open_failure,
                    check_restore_in_fresh_browser,
                    check_restore_selected_note,
                    check_filter_backup_notes,
                    check_backup_beyond_first_page,
                    check_backup_without_blob_storage,
                    check_backup_keeps_existing_notes,
                    check_corrupt_backup,
                    check_backup_with_unfinished_notes,
                    check_backup_catalog_full,
                    check_source_visible_from_end_of_note,
                    check_source_returns_to_selection,
                    check_source_with_an_unfinished_paragraph,
                    check_locate_empty_paragraph_from_source,
                    check_export_blank_lines,
                    check_switch_notes_in_source,
                    check_search_filters_note_titles,
                    check_search_jump,
                    check_search_latest_query,
                    check_search_excludes_trash,
                    check_search_escape,
                    check_preferences_resume_selection,
                    check_reopen_recent_note_after_another_tab,
                    check_reopen_evicted_note,
                    check_mobile_note_selection_closes_sidebar,
                    check_quick_note,
                    check_mobile_export,
                    check_resizing_note_actions,
                    check_mobile_creation_failure,
                    check_stale_tab_preserves_saved_edits,
                    check_select_all_table,
                    check_table_controls,
                    check_table_selection,
                    check_wide_table_selection,
                    check_drag_table,
                    check_table_edges,
                    check_wide_table_edges,
                    check_tall_table_edges,
                    check_row_menu,
                    check_column_drag,
                    check_drag_parent_moves_sublist,
                    check_drag_item_between_paragraphs,
                    check_drag_last_item_after_leaving_list,
                    check_drag_item_scrolls_to_last_paragraph,
                    check_drag_nested_task_past_table,
                    check_drag_numbered_list_past_heading,
                    check_drag_loose_item_and_export,
                    check_drag_item_with_two_paragraphs,
                    check_drag_last_item_out_of_callout,
                    check_drag_indent_subtree,
                    check_drag_indent_appends_to_nested_list,
                    check_drag_nested_item_to_parent_list,
                    check_vertical_drag_keeps_nested_task_depth,
                    check_ordered_item_move_history,
                    check_move_blocks,
                    check_move_history,
                    check_code_language,
                    check_drag_heading_text,
                    check_drag_blocks,
                    check_atomic_block,
                    check_inline_atom,
                    check_note_link,
                    check_literal_link_title,
                    check_ambiguous_note_link,
                    check_link_in_trash,
                    check_note_link_in_two_tabs,
                    check_inline_shortcut,
                    check_typed_quote,
                    check_composed_quote,
                    check_quote_in_code_stays_literal,
                    check_diagram_preview,
                    check_typed_callout,
                    check_leave_callout,
                    partial(check_saved_exit, key="Backspace"),
                    partial(check_saved_exit, key="Delete"),
                    check_erase_exit_text,
                    check_left_across_cells,
                    check_back_tab_across_rows,
                    partial(check_delete_saved_cell, key="Backspace"),
                    partial(check_delete_saved_cell, key="Delete"),
                    check_caret_navigation,
                    check_writing_keeps_caret_in_view,
                    partial(check_delete_empty_code_block, key="Backspace"),
                    partial(check_delete_empty_code_block, key="Delete"),
                    partial(
                        check_delete_blank_code_block,
                        key="Backspace",
                        offset=1,
                        expected="",
                    ),
                    partial(
                        check_delete_blank_code_block,
                        key="Delete",
                        offset=0,
                        expected="",
                    ),
                    partial(
                        check_delete_blank_code_block,
                        key="Backspace",
                        offset=0,
                        expected="\n",
                    ),
                    partial(
                        check_delete_blank_code_block,
                        key="Delete",
                        offset=1,
                        expected="\n",
                    ),
                    check_typed_blank_code,
                    check_code_enter_keys,
                    check_rejoin_list,
                    check_task_markers,
                    check_task_selection,
                    check_task_typing,
                    partial(check_preview_selection, key="Shift+ArrowLeft"),
                    partial(check_preview_selection, key="Shift+ArrowUp"),
                    partial(check_preview_selection, key="Shift+ArrowRight"),
                    partial(check_preview_selection, key="Shift+ArrowDown"),
                ):
                    with browser.new_context(
                        locale="en-US", service_workers="block"
                    ) as context:
                        check(
                            context.new_page(),
                            f"http://127.0.0.1:{server.server_port}/",
                        )
                browser.close()
        finally:
            server.shutdown()


if __name__ == "__main__":
    main()
