"""Run from obligations-lean to compare the paragraph map and the contents."""
import re
from pathlib import Path

audit = Path("Audit/SystematicAudit.md")
catalog = Path("CONTENTS.md")
contents = {}
for line in catalog.read_text().splitlines():
    heading = re.match(r"^## Глава (\d+)\.", line)
    if heading:
        chapter = int(heading[1])
    if re.match(r"^\| \d+ \|", line):
        _, number, title, _, page, *_ = map(str.strip, line.split("|"))
        key = chapter, int(number)
        assert key not in contents, key
        contents[key] = title, int(page)

seen = set()
for line in audit.read_text().split("## Карта 105 параграфов")[-1].splitlines():
    m = re.match(r"^\| (\d+) § (\d+) \|", line)
    if not m:
        continue
    key = c, n = int(m[1]), int(m[2])
    assert key not in seen, key
    seen.add(key)
    _, _, topic, page, check, *_ = map(str.strip, line.split("|"))
    assert contents[key] == (topic.split("]")[0][1:], int(page)), key
    for name in re.findall(r"\]\(([^)#]+)", line):
        assert (audit.parent / name).is_file(), (key, name)
    doc, pos = re.search(r"\]\(([^)#]+)#L(\d+)\)", check).groups()
    target = (audit.parent / doc).read_text().splitlines()[int(pos)-1]
    label = f"{c}.{n}" if c in (1, 2) else str(n)
    assert re.match(r"^\| " + re.escape(label) + r"\b", target), (key, target)
assert seen == contents.keys() and len(seen) == 105
print("Сверены 105 параграфов, модули, заголовки, начальные страницы и ссылки на проверенные положения")

# Expanded reports are allowed to cover a contiguous group of paragraphs.
positions = {}
for row in audit.read_text().split("## Карта 105 параграфов")[-1].splitlines():
    match = re.match(r"^\| (\d+) § (\d+) \|", row)
    if not match:
        continue
    key = tuple(map(int, match.groups()))
    link = re.fullmatch(r"\[Разбор\]\((Book\w+\.md)\)", row.split("|")[-2].strip())
    assert link, key
    path = audit.parent / link[1]
    report = path.read_text()
    if path.name == "BookText.md":
        assert key == (1, 1) and "## Глава 1 § 1" in report
    else:
        title = re.match(r"^# Глава (\d+),? §§? (\d+)(?:–(\d+))?\b", report)
        assert title, path
        chapter, first, last = title.groups()
        assert key[0] == int(chapter) and int(first) <= key[1] <= int(last or first), (key, path)
    targets = re.findall(r"\]\(([^)#]+)", report)
    assert any(t.endswith(".lean") for t in targets), (key, path)
    for target in targets:
        if "://" not in target:
            assert (path.parent / target).is_file(), (key, path, target)
    positions[key] = path
assert positions.keys() == seen
print(f"Расширенные проверки связаны с {len(positions)} параграфами, отчётов {len(set(positions.values()))}")
