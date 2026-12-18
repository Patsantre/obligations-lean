#!/usr/bin/env python3
"""Recompute the 2,172 baseline cases and check the archived one-change witnesses."""
from collections import Counter, defaultdict
import csv
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PROJECT = ROOT.parents[1]


def rows(path):
    with (ROOT / path).with_suffix('.tsv').open(encoding='utf-8', newline='') as f:
        reader = csv.reader(f, delimiter='\t')
        columns = next(reader)
        for row in reader:
            assert len(row) == len(columns), path
            yield row


def digest(x):
    return sha256(json.dumps(x, separators=(',', ':'), ensure_ascii=False).encode()).hexdigest()


def lean(file, run=False):
    cmd = ['lake', 'env', 'lean', '-j', '1', '-s', '131072', '-M', '8200']
    if run:
        cmd.append('--run')
    cmd.append(str((ROOT / file).relative_to(PROJECT)))
    p = subprocess.run(cmd, cwd=PROJECT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       encoding='utf-8')
    if p.returncode or re.search(r'\bsorry\b|\berror:|\bwarning:', p.stdout):
        sys.exit(p.stdout[:1600])
    for axioms in re.findall(r'depends on axioms: \[([^\]]*)\]', p.stdout):
        assert set(re.split(r',\s*', axioms)) <= {'Classical.choice', 'propext', 'Quot.sound'}
    return p.stdout


def document(rows):
    return frozenset(map(tuple, rows))


def coordinates(layout, x, t, u, r):
    # In the audit tables a variable date or reading occupies its own slot.
    # The baseline stores the same fields separately.
    assert t[1] == u[1] == 0
    facts = iter(x)
    result = []
    for key, kind in layout:
        if kind == 'Факт':
            result.append(next(facts))
        elif kind == 'Трактовка':
            result.append(r)
        else:
            assert kind == 'Время' and key in {'cut', 'seen'}
            result.append(t[0] if key == 'cut' else u[0])
    assert not list(facts)
    return result


def baseline():
    output = lean('Baseline.lean', run=True)
    assert "'AuditBaseline.equalToAssessed'" in output and "'AuditBaseline.verified'" in output
    observations = [json.loads(line) for line in output.splitlines() if line.startswith('[')]
    effects = list(rows('effects'))
    assert [r[0] for r in effects] == [f'P{n:03}' for n in range(1, 273)]
    assert len({r[1] for r in effects}) == 272 and len({r[1].split('/')[0] for r in effects}) == 105
    assert {r[0] for r in rows('pilot')} == {r[1] for r in effects if r[3] != 'Остальные 215'}
    assert len(list(rows('pilot'))) == 57
    assert [r[0] for r in rows('findings')] == [f'F{i:02}' for i in range(1, 26)]
    layouts = defaultdict(list)
    for row in rows('fields'):
        layouts[row[0]].append((row[2], row[4]))
    assert sum(map(len, layouts.values())) == 956
    cases = defaultdict(list)
    alternatives = 0
    for row, result in zip(rows('profiles'), observations, strict=True):
        code, pos, idx, group, key, facts, cut, through, reading, width, out, h1, h2 = row
        i = int(idx)
        source = effects[int(code[1:]) - 1]
        assert (code, pos, group) == (source[0], source[1], source[5])
        x, t, u, r, w, a = map(json.loads, [facts, cut, through, reading, width, out])
        assert result == [pos, i, key, key, x, t, u, r, w, a, a, [True]*len(a)], (code, i)
        assert i == len(cases[code]) and a and all(len(record) == w for record in a)
        assert digest([pos, key, x, t, u, r]) == h1 and digest(a) == h2
        cases[code].append((x, t+u, r, a, coordinates(layouts[code], x, t, u, r)))
        alternatives += len(document(a)) > 1
    assert len(cases) == 272 and len(observations) == 2172 and alternatives == 44
    print('272 positions in 105 sections, 2172 cases, 44 with alternatives. Both paths agree.')
    return cases, effects


def variation(cases, effects):
    pairs = {}
    for code, xs in cases.items():
        for i, j in combinations(range(len(xs)), 2):
            x, t, r, a, sx = xs[i]
            y, u, s, b, sy = xs[j]
            assert len(x) == len(y)
            diffs = [(k, l, v) for k, left, right in [('Факт', x, y), ('Время', t, u),
                                                       ('Трактовка', [r], [s])]
                     for l, v in zip(left, right, strict=True) if l != v]
            if len(diffs) == 1:
                pairs[code, i, j] = (*diffs[0], sx, sy, int(document(a) != document(b)), a, b)
    assert len(pairs) == 3329
    totals, by_code = Counter(), Counter()
    for row in rows('pairs'):
        code, _, i, j, _, kind, _, old, new, x, y, changed, a, b = row[:14]
        value = (kind, *map(json.loads, [old, new, x, y, changed, a, b]))
        assert value == pairs.pop((code, int(i), int(j))), (code, i, j)
        totals[kind, int(changed)] += 1
        if kind != 'Трактовка':
            by_code[code, 'tested'] += 1
            by_code[code, 'affected'] += int(changed)
    assert not pairs
    for row in effects:
        code = row[0]
        assert [len(cases[code]), by_code[code, 'tested'], by_code[code, 'affected']] == list(
            map(int, row[16:19]))
        assert by_code[code, 'affected'] > 0
    assert [totals[k, i] for k in ('Факт', 'Время', 'Трактовка') for i in (0, 1)] == [
        794, 2076, 67, 252, 70, 70]
    print('3329 pairs. Changed outcomes: 2076/2870 facts, 252/319 times, 70/140 readings.')


def mutation_records(cases):
    # Replay the differences, not the process of editing 544 isolated Lean copies.
    text = (PROJECT / 'Audit/Trial272.lean').read_text(encoding='utf-8')
    matches = re.findall(r'^def \w+\.(P\d+)\.(intervention|ruleChange) : Trial.Variant := '
                         r'⟨(\d+),(\[.*\])⟩$', text, re.M)
    names = {'intervention': 'Применение', 'ruleChange': 'Правило'}
    saved = {(code, names[test]): (i, json.loads(rs)) for code, test, i, rs in matches}
    assert len(matches) == len(saved) == 544
    totals, tested = Counter(), set()
    for row in rows('differences'):
        code, _, kind, idx, facts, before, after, _, _, added, removed, witness = row[:12]
        assert (code, kind, idx) not in tested
        tested.add((code, kind, idx))
        _, _, _, expected, x = cases[code][int(idx)]
        assert json.loads(facts) == x and json.loads(before) == expected
        changed = json.loads(after)
        a, b = document(expected), document(changed)
        assert a and b and a != b
        assert document(json.loads(added)) == b - a and document(json.loads(removed)) == a - b
        if witness == '1':
            assert saved.pop((code, kind)) == (idx, changed)
        totals[kind] += 1
    assert not saved and totals == {'Применение': 637, 'Правило': 707}
    print('1344 archived differences checked against the baseline, 544 Lean witnesses linked.')


def p140(cases):
    matrix = [[json.loads(q) for q in row[2:8]] for row in rows('P140/comparison')]
    assert len(matrix) == 6
    assert [e[3] for e in cases['P140']] == [row[1] for row in matrix]
    for j, name in enumerate(('untouched', 'initial', 'explicit')):
        result = lean('P140/' + name + '.lean', run=True)
        values = [json.loads(s) for s in result.splitlines() if s.startswith('[')]
        assert len(values) == 8 and values[0] == values[2:]
        assert values[1] == [r[2*j+1] for r in matrix]
        if values[0] != [r[2*j] for r in matrix]:
            if name != 'initial' or values[0] != values[1]:
                raise ValueError(f'Unexpected runtime result in {name}')
            print('P140: historical runtime discrepancy absent on this toolchain.')
        else:
            print(f'P140 {name}: runtime and kernel differ on '
                  f'{sum(a != b for a, b in zip(*values[:2], strict=True))}/6 examples.')
    proof = lean('P140/Equal.lean')
    assert all('.'+name+"'" in proof for name in ('sameUpdate', 'sameCalculation', 'allSix',
                                                 'observedDiscrepancy'))
    tiny = lean('P140/Single.lean').splitlines()
    assert json.loads(tiny[1]) == [2, 17]
    print('P140 minimal example, #eval', tiny[0], 'kernel', tiny[1])


if __name__ == '__main__':
    if not __debug__:
        sys.exit('Запустите Python без -O и PYTHONOPTIMIZE')
    cases, effects = baseline()
    variation(cases, effects)
    mutation_records(cases)
    p140(cases)
