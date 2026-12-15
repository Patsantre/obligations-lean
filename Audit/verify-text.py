"""Verify the edition and locate section boundaries in pdftotext -layout output."""
import hashlib
from pathlib import Path
import re
import subprocess
import sys

pdf = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(
    "../obligations-lean-materials/sources/С. В. Сарбаш — Элементарная догматика обязательств.pdf"
)
if hashlib.sha256(pdf.read_bytes()).hexdigest() != "ba13aaa121d1d94995f274eacaf450879576ba9f32d1d33f10606277dad8610d":
    raise ValueError("Нужна проверенная редакция книги 2016 года")
pages = subprocess.check_output(["pdftotext", "-layout", str(pdf), "-"]).decode().split("\f")
lines = {(i, j): line for i, page in enumerate(pages, 1)
         for j, line in enumerate(page.splitlines(), 1)}
chapters = {int(m[1]): key for key, line in lines.items()
            if (m := re.fullmatch(r"\s*Глава (\d+)\.?\s*", line))}
chapters[7] = (336, 1)
if sorted(chapters) != list(range(1, 8)) or "Учебное издание" not in pages[335][:80]:
    raise ValueError("Границы глав изменились")


def normalize(s):
    return re.sub("[^а-яa-z0-9]", "", s.lower().replace("ё", "е"))


starts = {}
for row in Path("CONTENTS.md").read_text().splitlines():
    if m := re.match(r"^## Глава (\d+)\.", row):
        chapter = int(m[1])
    if not re.match(r"^\| \d+ \|", row):
        continue
    _, number, title, _, page, *_ = map(str.strip, row.split("|"))
    key = chapter, int(number)
    body = pages[int(page)-1].splitlines()
    # Line 1 is reserved for the running header on odd pages.
    [line] = [i for i, s in enumerate(body) if i and re.match(rf"^\s*§\s*{number}\.", s)]
    if not normalize("".join(body[line:line+7])).startswith(number + normalize(title)):
        raise ValueError((key, title))
    starts[key] = int(page), line + 1
if len(starts) != 105:
    raise ValueError(len(starts))

print("section\tfirst\tlast\tnumbered_starts\tnested\tdecimal")
for (c, n), start in starts.items():
    stop = starts.get((c, n+1), chapters[c+1])
    if not chapters[c] <= start < stop <= chapters[c+1]:
        raise ValueError((c, n))
    span = [(key, line) for key, line in lines.items() if start <= key < stop and line.strip() and key[1] > 1]
    marks = [(int(m[1]), f"{i}:{j}") for (i, j), line in span
             if (m := re.match(r"^\s*(\d+)\. +[А-ЯЁ]", line))]
    # Two enumerations inside the first numbered discussion, pp. 69–71 and 106.
    inner = {(2, 10): 6, (2, 24): 4}.get((c, n), 0)
    nested = marks[1:inner+1]
    if [a for a, _ in nested] != list(range(1, inner+1)):
        raise ValueError((c, n, nested))
    marks = marks[:1] + marks[inner+1:]
    if [a for a, _ in marks] != list(range(1, len(marks)+1)):
        raise ValueError((c, n, marks))
    decimal = [f"{i}:{j}" for (i, j), line in span if re.match(r"^\s*\d+\.\d+\. ", line)]
    if decimal != (["107:23"] if (c, n) == (2, 24) else []):
        raise ValueError((c, n, decimal))
    print(f"{c}.{n}", "%s:%s" % start, "%s:%s" % span[-1][0],
          ",".join(pos for _, pos in marks) or "-", ",".join(pos for _, pos in nested) or "-",
          ",".join(decimal) or "-", sep="\t")
