"""Найти проверяемый вопрос по статье закона в оглавлениях проекта."""

import argparse
import json
import re
from collections import Counter, defaultdict
from pathlib import Path


ROOT = Path(__file__).resolve().parent
DEFAULT_CACHE = ROOT.parent.parent / "work" / "zakony" / "cache"
CIVIL_CODE = "10164072"
LLC_ACT = "12109720"
ALIASES = {"гк": CIVIL_CODE, "гк рф": CIVIL_CODE, "14-фз": LLC_ACT, "ооо": LLC_ACT}
NAMES = {CIVIL_CODE: "ГК РФ", LLC_ACT: "14-ФЗ об ООО"}
NUMBER = re.compile(r"[0-9]+(?:\.[0-9]+)*")


def read_models():
    models = defaultdict(list)
    for law, filename, article_col in [(CIVIL_CODE, "CONTENTS.md", 2), (LLC_ACT, "LAWS.md", 0)]:
        for line_no, line in enumerate((ROOT / filename).read_text(encoding="utf-8").splitlines(), 1):
            if not re.match(r"^\|\s*[0-9]", line):
                continue
            cells = [cell.strip() for cell in line.strip("|").split("|")]
            article = cells[article_col]
            link = re.fullmatch(r"\[([^\]]+)\]\(([^)]+\.lean)\)", cells[-1])
            if not NUMBER.fullmatch(article) or not link or not (ROOT / link[2]).is_file():
                raise ValueError(f"Проверь запись {filename}, строка {line_no}")
            models[law, article].append((link[1], link[2]))
    return models


def read_toc(path):
    return json.loads(path.read_text(encoding="utf-8"))


def source_from_notes(law, article):
    number = re.escape(article)
    if law == CIVIL_CODE:
        notes_files = sorted((ROOT / "docs").glob("[0-9][0-9]-*.md"))
        label = rf"[^\[\]\n]*\b(?:статья|статьи|ст\.)\s+{number}\s+ГК РФ"
        target = r"https://www\.consultant\.ru/document/cons_doc_LAW_5142/[0-9a-f]{40}/"
    elif law == LLC_ACT:
        notes_files = [ROOT / "LAWS.md"]
        label = rf"Статья {number}"
        target = r"https://base\.garant\.ru/12109720/[0-9a-f]{32}/"
    else:
        return None
    pattern = re.compile(rf"\[{label}\]\(({target})\)", re.IGNORECASE)
    for path in notes_files:
        link = pattern.search(path.read_text(encoding="utf-8"))
        if link:
            return link[1]
    return None


def coverage(models, cache):
    counts = Counter(law for law, article in models)
    for law, count in counts.items():
        print(f"{NAMES[law]} — статей с моделью отдельного вопроса: {count}")
    catalogues = sorted(cache.glob("*.toc.json"))
    if catalogues:
        cached = {(path.name.split(".")[0], article) for path in catalogues for article in read_toc(path)}
        print(f"Локальные оглавления — {len(catalogues)} документов, {len(cached)} записей.")
        print(f"С оглавлениями совпали {len(cached.intersection(models))} из {len(models)} ссылок на статьи.")
    else:
        print("Локальные оглавления законов не подключены.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("law", nargs="?", help="гк, 14-фз или числовой ID ГАРАНТа")
    parser.add_argument("article", nargs="?", help="номер статьи, например 319.1")
    parser.add_argument("--coverage", action="store_true", help="посчитать статьи с моделями и записи оглавлений")
    parser.add_argument("--cache", type=Path, default=DEFAULT_CACHE, help="каталог оглавлений инструмента zakon")
    args = parser.parse_args()
    models = read_models()
    if args.coverage:
        if args.law or args.article:
            parser.error("для --coverage закон и статья не нужны")
        coverage(models, args.cache)
        return
    if not args.law or not args.article or not NUMBER.fullmatch(args.article):
        parser.error("нужны код закона и номер статьи")
    law = ALIASES.get(args.law.casefold(), args.law)
    if not re.fullmatch(r"[0-9]+", law):
        parser.error("укажи гк, 14-фз или числовой ID ГАРАНТа")
    print(f"{NAMES.get(law, law)}, ст. {args.article}")
    toc = args.cache / f"{law}.toc.json"
    entry = read_toc(toc).get(args.article) if toc.is_file() else None
    if entry:
        anchor, title = entry
        print(f"{title}\nhttps://base.garant.ru/{law}/{anchor}/")
    else:
        reference = source_from_notes(law, args.article)
        if reference:
            print(f"Источник из описания модели\n{reference}")
        elif toc.is_file():
            print("В локальном оглавлении нет ссылки на эту статью.")
        else:
            print("Локальное оглавление этого акта не подключено.")
    matches = models.get((law, args.article), [])
    for question, path in matches:
        print(f"{question}\n  {path}")
    if not matches:
        print("В указателе проекта для этой статьи пока нет модели.")


if __name__ == "__main__":
    main()
