#!/usr/bin/env python3
"""Render and check a GitHub-readable index with one reproducible example per position."""
import argparse
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
from replay import Dataset, compact, rows

ROOT = Path(__file__).resolve().parent
GUIDE = ROOT / 'questions'
TITLES = ['Понятие обязательства', 'Исполнение обязательств',
          'Обеспечение исполнения обязательств', 'Перемена лиц в обязательстве',
          'Ответственность за нарушение обязательств', 'Прекращение обязательств']


def link(label, address):
    path, mark, line = address.partition('#L')
    assert mark and line.isdigit() and int(line) > 0
    target = ROOT / path
    assert target.resolve().is_relative_to(ROOT.parents[1])
    assert target.is_file() and len(target.read_text(encoding='utf-8').splitlines()) >= int(line)
    return f'[{label}](../{address})'


def sample(ds, n):
    choices = [c for c in ds.by_form[n] if c.control]
    assert choices and all(c.ready for c in choices)
    # Prefer a case with multiple rows. If tied, keep the first example.
    return max(choices, key=lambda c: len(c.doc))


def entry(p, s, c):
    code, position, title, question = p[:4]
    assert p[:4] == s[:4]
    assert p[19] == s[22] and p[21] == s[23]
    u = 'Нет единого числового ответа' if c.narrow == '—' else f'Ответ U — `{c.narrow}`'
    links = [link('Исходная теорема', p[18]), link('Условия', p[19]),
             link('Проверка', p[20]), link('Область', s[24]), link('Доказательство', p[21])]
    if p[22] != '—':
        links.append(link('Оба поля', p[22]))
    reading = p[9] if p[10].startswith('Самостоятельный поздний профиль') else p[9] + ' ' + p[10]
    notes = p[16] + ' ' + p[17]
    limits = p[23] if p[23] == s[25] else p[23] + ' ' + s[25]
    return f"""## {code}

**{question}** {p[5]}

{position} · {title} · Текст издания 2016 года `{p[6]}`

**По книге**

{p[7]} {p[8]}

**Чтение в модели**

{reading}

**Допущения дела**

{p[11]}

**Что ещё проверить**

{limits}

<details>
<summary>Проверить пример и открыть доказательства</summary>

```json
{compact(c.submit(c.doc))}
```

Для дела `{c.uid}` ведомость принята. {u}. [Как запустить](../README.md#запуск).

- После первых шести значений идут поля `{p[12]}`.
- Графы ведомости `{p[15]}`. Индексы U, считая с нуля, `{p[4]}`.
- Исходные значения по осям `{p[13]}`. {p[14]}
- {notes}

| Историй | С документом | Единый U | Остановки | Узкий ответ при остановке |
|---:|---:|---:|---:|---:|
| {s[5]} | {s[6]} | {s[7]} | {s[8]} | {s[9]} |

| Подлинные | Принял K | Замены с другими строками | Принял C | Принял K |
|---:|---:|---:|---:|---:|
| {s[10]} | {s[11]} | {s[12]} | {s[15]} | {s[16]} |

{" · ".join(links)}

</details>

[Все вопросы](README.md) · [Начало главы](#список-вопросов) · [Сводка](../data/summary.tsv)
"""


def render(ds):
    positions = list(rows('positions'))
    results = list(rows('summary'))
    assert len(positions) == len(results) == 272
    intro = ['# 272 вопроса к модели',
             '[Результаты](../README.md) · [Сводка по кодам](../data/summary.tsv) · '
             '[Полная таблица](../data/positions.tsv)',
             'В каждой карточке есть тезис книги в пересказе, чтение модели, '
             'предел вывода и пример, который можно проверить в Lean. '
             'Обозначение `5.4/5` указывает на главу 5, § 4, пункт 5. '
             '`§` вместо номера пункта означает параграф в целом.',
             ' · '.join(f'[Глава {j}]({j:02}.md)' for j in range(1, 7))]
    for ch, title in enumerate(TITLES, 1):
        name = f'{ch:02}.md'
        chapter = [(i, p, s) for i, (p, s) in enumerate(zip(positions, results, strict=True), 1)
                   if p[1].startswith(str(ch)+'.')]
        intro.append(f'## [{ch}. {title}]({name})')
        table = ['| Код | Место | Вопрос |', '|---|---|---|']
        entries = []
        for i, p, s in chapter:
            assert p[0] == f'P{i:03}'
            table.append(f'| [{p[0]}]({name}#{p[0].lower()}) | {p[1]} | {p[3]} |')
            entries.append(entry(p, s, sample(ds, i)))
        intro.append('\n'.join(table))
        header = [f'# Глава {ch}. {title}',
                  '[Все вопросы](README.md) · [Результаты и сокращения](../README.md)',
                  'Адрес текста указывает страницу PDF и строки извлечения с сохранением макета. '
                  'Изложение авторской позиции дано по сверке с книгой. '
                  'Дополнительные условия, числа и варианты чтения относятся к модели.',
                  '## Список вопросов', '\n'.join(table).replace(f']({name}#', '](#')]
        yield name, '\n\n'.join(header + [v.rstrip() for v in entries]) + '\n'
    yield 'README.md', '\n\n'.join(intro) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    task = parser.add_mutually_exclusive_group()
    task.add_argument('--write', action='store_true', help='Обновить Markdown в questions/')
    task.add_argument('--examples', action='store_true', help='Выдать 272 запроса для режима ask')
    args = parser.parse_args()
    if not __debug__:
        sys.exit('Запустите Python без -O и PYTHONOPTIMIZE')
    ds = Dataset()
    if args.examples:
        for n in range(1, 273):
            c = sample(ds, n)
            print(compact(c.submit(c.doc)))
        return
    if args.write:
        GUIDE.mkdir(exist_ok=True)
    for name, body in render(ds):
        f = GUIDE / name
        if args.write:
            f.write_text(body, encoding='utf-8')
        if f.read_text(encoding='utf-8') != body:
            sys.exit(f'Требуется обновить {name}')
    print('272 карточки, 6 глав. Ссылки на исходники и тексты совпадают с таблицами.')


if __name__ == '__main__':
    main()
