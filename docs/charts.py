"""Собрать обе диаграммы README из примера Lean и таблицы зависимостей."""
import csv
from pathlib import Path
import re
from xml.sax.saxutils import escape

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "docs" / "figures"
SCOPE = ROOT / "Audit" / "BookRecourseCutsScope.tsv"


def label(x, y, value, size, color, weight=400, anchor="start"):
    return (f'<text x="{x}" y="{y}" fill="{color}" font-size="{size}" '
            f'font-weight="{weight}" text-anchor="{anchor}">{escape(str(value))}</text>')


def save(name, title, description, height, content):
    svg = f"""<svg xmlns="http://www.w3.org/2000/svg" width="1000" height="{height}" viewBox="0 0 1000 {height}"
     role="img" aria-labelledby="title desc">
<title id="title">{escape(title)}</title>
<desc id="desc">{escape(description)}</desc>
<g font-family="Arial, Liberation Sans, Helvetica, sans-serif">
{chr(10).join(content)}
</g>
</svg>
"""
    OUT.mkdir(exist_ok=True)
    (OUT / name).write_text(svg, encoding="utf-8")


def payment():
    # Единица в казусе — тысяча рублей. Ширина полосы пропорциональна сумме.
    source = (ROOT / "Obligations/PaymentComponents.lean").read_text(encoding="utf-8")
    case = re.search(r"let judgment : Debt := ⟨(\d+), (\d+), (\d+), 0⟩\s+"
                     r"let result := judgment.settle (\d+)\s+"
                     r"result = ⟨⟨0, 0, (\d+), 0⟩, 0⟩", source)
    if not case:
        raise ValueError("Проверьте исходный пример PaymentComponents")
    costs, interest, principal, paid, left = map(int, case.groups())
    total = costs + interest + principal
    if total != paid + left:
        raise ValueError("Суммы в примере расходятся")
    ink, mint, pale = "#102c3a", "#6be3bb", "#deedf1"
    parts = [
        f'<rect width="1000" height="360" rx="20" fill="{ink}"/>',
        '<defs><pattern id="lines" patternUnits="userSpaceOnUse" width="12" height="12">'
        '<path d="M-3 3L3 -3M0 12L12 0M9 15L15 9" stroke="#577686" stroke-width="1.5"/></pattern></defs>',
        label(48, 53, "ГЛАВА 2    /    § 14", 19, mint, 700),
        label(952, 53, "Суммы в тыс. ₽", 21, pale, 400, "end"),
        label(48, 105, f"Куда пошли {paid} 000 ₽?", 41, "white", 700),
    ]
    x = 50
    for text, value in [("Издержки", costs), ("Проценты", interest), ("Основной долг", principal)]:
        width = 900 * value / total
        parts.append(label(x + width/2, 151, text, 24, pale, 400, "middle"))
        parts.append(f'<path d="M{x+3} 171v-8H{x+width-3}v8" fill="none" stroke="#82a4b3" stroke-width="2"/>')
        x += width
    x = 50
    for i, value in enumerate((costs, interest, principal-left, left)):
        w = 900 * value / total
        color = mint if i < 3 else "#274959"
        parts.append(f'<rect x="{x+2}" y="178" width="{w-4}" height="72" rx="6" fill="{color}"/>')
        if i == 3:
            parts.append(f'<rect x="{x+2}" y="178" width="{w-4}" height="72" rx="6" fill="url(#lines)"/>')
            parts.append(f'<rect x="{x+w/2-47}" y="189" width="94" height="50" rx="5" fill="{color}"/>')
        parts.append(label(x+w/2, 226, value, 34, ink if i<3 else "white", 700, "middle"))
        x += w
    split = 50 + 900 * paid / total
    for x1,x2,value,color in ((52, split-3, f"Погашено  {paid}", mint),
                              (split+3, 948, f"Осталось  {left}", pale)):
        parts.append(f'<path d="M{x1} 263v10H{x2}v-10" fill="none" stroke="{color}" stroke-width="2"/>')
        parts.append(label((x1+x2)/2, 317, value, 28, color, 700, "middle"))
    save("payment.svg", "Распределение платежа",
         f"В тысячах рублей оплачены издержки {costs}, проценты {interest} и {principal-left} "
         f"из {principal} основного долга. Остаток {left}.", 360, parts)


def coverage():
    # roots — число общих теорем, в доказательствах которых встречается выбранное утверждение.
    names = ["Понятие обязательства", "Исполнение", "Обеспечение", "Перемена лиц",
             "Ответственность", "Прекращение"]
    counts = [[0, 0] for _ in names]
    with SCOPE.open(encoding="utf-8") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            chapter = int(row["point"].split(".")[0]) - 1
            counts[chapter][0] += int(row["roots"]) > 0
            counts[chapter][1] += 1
    linked, total = map(sum, zip(*counts))
    unit = 442 / max(n for _,n in counts)
    ink, teal, grey = "#102c3a", "#007862", "#c9d8dc"
    parts = [
        '<rect x="1" y="1" width="998" height="456" rx="19" fill="#f5f9f8" stroke="#d2e2df" stroke-width="2"/>',
        label(44, 58, "Связи с общими доказательствами", 33, ink, 700),
        label(950, 58, f"{linked} из {total}", 33, teal, 700, "end"),
        f'<rect x="46" y="86" width="19" height="19" rx="4" fill="{teal}"/>',
        label(76, 103, "Связь подтверждена", 22, ink),
        f'<rect x="374" y="86" width="19" height="19" rx="4" fill="{grey}"/>',
        label(404, 103, "Связь пока не установлена", 22, ink),
        '<path d="M44 128H956" stroke="#d2e2df" stroke-width="2"/>'
    ]
    lines = []
    for i,(name,(yes,n)) in enumerate(zip(names,counts)):
        y = 164 + i*50
        parts.extend([label(46, y+8, i+1, 23, "#536e79"),
                      label(85, y+8, name, 23, ink, 500),
                      f'<rect x="377" y="{y-12}" width="{n*unit:g}" height="24" rx="4" fill="{grey}"/>',
                      f'<rect x="377" y="{y-12}" width="{yes*unit:g}" height="24" rx="4" fill="{teal}"/>',
                      label(952, y+8, f"{yes} из {n}", 23, ink, 700, "end")])
        lines.append(f"{name} — {yes} из {n}")
    save("coverage.svg", "Участие выбранных положений в общих доказательствах",
         ". ".join(lines) + ".", 458, parts)


if __name__ == "__main__":
    payment()
    coverage()
