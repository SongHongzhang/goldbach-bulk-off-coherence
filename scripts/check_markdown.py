"""Preview these public notes through GitHub Markdown. Requires authenticated gh."""
from html import unescape
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
REPO = "SongHongzhang/goldbach-bulk-off-coherence"
TICK = chr(96)
FENCE = TICK * 3
SOURCE = re.compile(FENCE + r"math\n(.*?)\n" + FENCE + r"|\$([^$\n]+)\$", re.S)
RENDERED = re.compile(r"<math-renderer\b[^>]*>(.*?)</math-renderer>", re.S)


def clean(s):
    return re.sub(r"\s+", " ", s.strip().strip(TICK)).strip()


def check(path):
    md = path.read_text(encoding="utf-8")
    expected = [clean(a or b) for a, b in SOURCE.findall(md)]
    assert SOURCE.sub("", md).count("$") == 0, "unbalanced dollars"
    assert md.count(FENCE) % 2 == 0, "unbalanced fences"
    assert r"\operatorname" not in md, "macro rejected by GitHub"
    for display, _ in SOURCE.findall(md):
        # GitHub can turn a numbered display into a narrow vertical column.
        assert not re.search(r"\\tag\b", display), r"use \qquad (1) instead of \tag{1}"
        assert not re.search(r"<[A-Za-z]", display), "possible HTML tag in display math"
    links = re.findall(r"\]\(([^)]+)\)", md)
    for link in links:
        if link.startswith(("https://", "#")):
            continue
        assert (path.parent / link.split("#")[0]).is_file(), link
    # GitHub limits the preview request to 400 KiB, including JSON escapes.
    # Keep the complete diagram and all fenced blocks within their sections.
    def preview(text):
        body = {"text": text, "mode": "gfm", "context": REPO}
        payload = json.dumps(body, ensure_ascii=False).encode("utf-8")
        if len(payload) > 400 * 1024 and path.name == "proof-plan.md":
            left, heading, right = text.partition("\n## 重大路线变更\n")
            if left and heading and left.count(FENCE) % 2 == 0:
                return preview(left + "\n") + "\n" + preview(heading.lstrip() + right)
        return subprocess.run(["gh", "api", "markdown", "--input", "-"],
                              input=payload, stdout=subprocess.PIPE, check=True).stdout.decode()

    html = preview(md)
    raw = RENDERED.findall(html)
    actual = [clean(unescape(unescape(x.strip().strip("$")))) for x in raw]
    if expected != actual:
        for i, x in enumerate(expected):
            if i >= len(actual) or x != actual[i]:
                print("First mismatch:", i, x, actual[i:i+1])
                break
        raise ValueError(f"GitHub rendered {len(actual)} of {len(expected)} formulas or changed their content")
    assert "$" not in RENDERED.sub("", html), "literal math left in prose"
    assert html.count("<table") == len(re.findall(r"^\| *---", md, re.M))
    assert html.count("<a href=") == len(links), "link count mismatch"
    print(path.name, len(actual), "formulas,", len(links), "links,",
          html.count("<table"), "tables")
    return actual


if __name__ == "__main__":
    paths = [ROOT / "README.md", ROOT / "plans" / "proof-plan.md",
             *sorted((ROOT / "notes").glob("*.md"))]
    unknown = set(sys.argv[1:]) - {p.name for p in paths}
    if unknown:
        sys.exit(f"Unknown file names: {unknown}")
    for path in paths:
        if len(sys.argv) == 1 or path.name in sys.argv[1:]:
            check(path)
