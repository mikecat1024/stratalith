# /// script
# requires-python = ">=3.11"
# dependencies = [
#     "playwright==1.64.1",
# ]
# ///

import sys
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
    editor = page.locator("#editor")
    editor.locator("h1").wait_for()
    editor.evaluate(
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

    grip.drag_to(last, target_position={"x": 40, "y": 10})

    expect(table.locator("th")).to_have_text(["b", "a"])
    expect(table.locator("td")).to_have_text(["two", "one"])
    expect(last).to_have_css("text-align", "left")


def check_move_blocks(page: Page, url: str) -> None:
    paste_document(page, url, "First\n\nSecond\n\nThird")
    editor = page.locator("#editor")
    editor.locator("h1").click()
    page.keyboard.press("Escape")
    page.keyboard.press("Shift+ArrowDown")
    editor.locator("h1").hover()

    page.get_by_role("button", name="Move block").drag_to(
        editor.locator("> p").last, target_position={"x": 10, "y": 24}
    )

    expect(editor.locator("> *")).to_have_text(["Third", "First", "Second"])
    expect(editor.locator("[data-block-selected]")).to_have_text(["First", "Second"])


def check_move_history(page: Page, url: str) -> None:
    paste_document(page, url, "First\n\nSecond\n\nThird")
    editor = page.locator("#editor")
    editor.locator("h1").click()
    page.keyboard.press("Alt+Shift+ArrowDown")

    page.keyboard.press("Control+z")
    restored = editor.locator("> *").all_text_contents()
    page.keyboard.press("Control+Shift+z")

    assert restored == ["First", "Second", "Third"]
    expect(editor.locator("> *")).to_have_text(["Second", "First", "Third"])


def check_code_language(page: Page, url: str) -> None:
    paste_document(page, url, "```rs\ncode\n```")
    code = page.locator("#editor pre")
    code.hover()
    field = page.get_by_label("Code language")
    field.fill("typescript")

    field.press("Enter")

    expect(code).to_have_attribute("data-language", "typescript")
    expect(code).to_have_text("code")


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

    page.mouse.move(first["x"] + 1, top)
    page.mouse.down()
    page.mouse.move(first["x"] + 85, top, steps=5)
    page.mouse.up()

    expect(selected).to_have_count(0)
    assert page.evaluate("getSelection().toString()").strip().startswith("First")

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


def check_typed_callout(page: Page, url: str) -> None:
    page.goto(url)
    editor = page.locator("#editor")
    editor.locator("h1").click()
    page.keyboard.press("Control+a")
    page.keyboard.press("Backspace")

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
    with ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
        Thread(target=server.serve_forever, daemon=True).start()
        try:
            with sync_playwright() as playwright:
                browser = playwright.chromium.launch(channel="chrome")
                page = browser.new_page()
                page.goto(f"http://127.0.0.1:{server.server_port}/contracts.html")
                expect(page.locator("body")).to_have_text("PASS", timeout=30_000)
                for check in (
                    check_rtl_navigation,
                    check_markdown_download,
                    check_autosave,
                    check_notes,
                    check_stale_tab_preserves_saved_edits,
                    check_select_all_table,
                    check_table_controls,
                    check_row_menu,
                    check_column_drag,
                    check_move_blocks,
                    check_move_history,
                    check_code_language,
                    check_drag_blocks,
                    check_atomic_block,
                    check_inline_atom,
                    check_inline_shortcut,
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
