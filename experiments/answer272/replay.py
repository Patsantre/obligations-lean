"""Recreate all eleven test series on the data included with the repository.

The checker is a separate Lean process. Only the form, recipient facts and
candidate rows go into its primary input. Keys and historical outcomes
are used by the post-run comparison, never by the acceptance criterion.
"""
import csv
from collections import Counter, defaultdict
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import shutil

DATA = Path(__file__).resolve().parent / 'data'
READY = {'Единая строка', 'Несколько исходов', 'Отказ по существу'}
STOPS = {'Хронология невозможна': 12, 'Несовместимая проводка': 13,
         'Основание не связано': 14, 'Не хватает горизонта': 15,
         'Сведения конфликтуют': 16, 'Различие': 16}
FIVE = {137, 144, 159, 219, 259}
DRIVERS = {'reason': 'ReasonDriver', 'refinements': 'RefDriver',
           'detail': 'BlockDriver', 'faults': 'FaultDriver', 'journals': 'JournalDriver'}


def rows(name):
    with (DATA / (name + '.tsv')).open(newline='', encoding='utf-8') as file:
        reader = csv.reader(file, delimiter='\t')
        header = next(reader)
        for row in reader:
            assert len(row) == len(header)
            yield row


def compact(x):
    return json.dumps(x, separators=(',', ':'))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def number(key):
    return int(key[1:4])


def lines(path):
    with path.open(encoding='utf-8') as file:
        for line in file:
            yield json.loads(line)


def sheet(doc):
    return frozenset(tuple(r) for r in doc)


@dataclass
class Case:
    idx: int
    uid: str
    facts: list
    doc: list
    other: list | None
    state: str
    narrow: str
    control: int

    @property
    def form(self):
        return number(self.uid)

    @property
    def ready(self):
        return self.state in READY

    def submit(self, document):
        return dict(form=self.form, submission=[self.facts, *document])


class Dataset:
    def __init__(self):
        self.cases, self.by_form = {}, defaultdict(list)
        for idx, uid, facts, a, b, state, narrow, key in rows('cases'):
            case = Case(int(idx), uid, json.loads(facts), json.loads(a),
                        json.loads(b) if b else None, state, narrow, int(key))
            assert case.idx == len(self.cases) + 1
            assert case.ready or state in STOPS
            self.cases[case.idx] = case
            self.by_form[case.form].append(case)
        assert len(self.cases) == len({c.uid for c in self.cases.values()}) == 7977
        self.controls = sorted((c for c in self.cases.values() if c.control),
                               key=lambda c: c.control)
        assert [c.control for c in self.controls] == list(range(1, 7097))
        self.moves, self.probes = list(rows('transfers')), list(rows('probes'))
        positions = list(rows('positions'))
        assert [r[0] for r in positions] == [f'P{n:03d}' for n in range(1,273)]
        self.fields = {number(r[0]): json.loads(r[4]) for r in positions}
        assert self.fields.keys() == self.by_form.keys()
        assert len({r[1] for r in positions}) == 272
        assert len({r[1].split('/')[0] for r in positions}) == 105
        assert Counter(r[1][0] for r in positions) == dict(zip('123456', (14,68,80,41,47,22)))
        assert Counter(map(len, self.fields.values())) == {1:260, 2:12}
        assert len(self.moves) == 21734 and len(self.probes) == 32

    def archive(self):
        for c in self.cases.values():
            yield c.submit(c.doc)
            if c.other is not None:
                yield c.submit(c.other)

    def primary(self):
        for c in self.controls:
            yield c.submit(c.doc)
        for _, home, donor, *_ in self.moves:
            a, b = self.cases[int(home)], self.cases[int(donor)]
            assert a.form == b.form and a.idx != b.idx
            yield a.submit(b.doc)
        for _, code, _, facts, doc, *_ in self.probes:
            yield dict(form=number(code), submission=[json.loads(facts), *json.loads(doc)])

    def exchanges(self):
        """Group equal serializations for speed. Compare semantic sets only after K."""
        for n, cases in sorted(self.by_form.items()):
            documents = defaultdict(list)
            for c in cases:
                documents[compact(c.doc)].append(c)
            for home in cases:
                for donors in documents.values():
                    yield home.submit(donors[0].doc), home, donors
                if len(self.fields[n]) != 2 or home.narrow == '—' or not home.ready:
                    continue
                assert len(json.loads(home.narrow)) == 2
                for index in self.fields[n]:
                    for i in range(len(home.doc)):
                        altered = [r.copy() for r in home.doc]
                        altered[i][index] += 1
                        yield home.submit(altered), home, []


def source(work, name):
    return work / f'{name}.in.jsonl'


def output(work, name):
    return work / f'{name}.out.jsonl'


def run_series(build, checks, name, stream=None):
    src, dst = source(build.work, name), output(build.work, name)
    if stream is None:
        shutil.copyfile(DATA / (name+'.jsonl'), src)
    else:
        with src.open('wb') as f:
            for obj in stream:
                f.write(compact(obj).encode() + b'\n')
    size, pin_in, pin_out = checks[name]
    assert sha(src) == pin_in, f'Изменились входы {name}'
    with src.open('rb') as inp, dst.open('wb') as out:
        build.execute(DRIVERS.get(name, 'Driver'), inp, out)
    assert sha(dst) == pin_out, f'Изменился результат {name}'
    count = 0
    for req, (echo, _) in zip(lines(src), lines(dst), strict=True):
        assert req == echo
        count += 1
    assert count == size
    print(f'{name:12} {count:6}  OK', flush=True)


def observations(work, name):
    for _, result in lines(output(work, name)):
        yield result


def reasons(work):
    yield from lines(source(work, 'primary'))
    for request, result in zip(lines(source(work, 'past')), observations(work, 'past'), strict=True):
        if result[0][0] < 10:
            yield request


def answer(result):
    if not result[0][1]:
        return '×'
    return compact(result[1]) if result[1] else '—'


def original_views(dataset, work, counts):
    states = {}
    archive = observations(work, 'archive')
    for case in dataset.cases.values():
        out = next(archive)
        head, u = out[:2]
        assert head[0] == STOPS.get(case.state, 0)
        assert bool(head[1]) == case.ready
        if case.other is not None:
            assert case.form == 140 and out == next(archive)
        fields = counts[case.form]
        fields[0] += 1
        if case.ready:
            fields[1] += 1
            fields[2] += bool(u)
            fields[12] += head[5] > 1
            fields[13] += len(sheet(case.doc)) > 1
            assert answer(out) == case.narrow
            if u:
                for row in case.doc:
                    assert [row[i] for i in dataset.fields[case.form]] == u
        else:
            fields[3] += 1
            fields[4] += bool(out[3])
            assert (compact(out[3]) if out[3] else '—') == case.narrow
        states[case.idx] = out
    assert next(archive, None) is None
    assert Counter(o[0][0] for o in states.values()) == {0:7783, 12:124, 13:28, 14:6, 15:16, 16:20}
    return states


def compare(dataset, work, counts, states):
    primary = observations(work, 'primary')
    pairs, labels, prior, directions = set(), {}, {}, Counter()
    for c in dataset.controls:
        result = next(primary)
        assert c.ready and states[c.idx] == result
        counts[c.form][5] += 1
        counts[c.form][6] += result[0][1]
    for row, (key, dest, src, suffix, passed, effect, value) in enumerate(dataset.moves, 2):
        home, donor = dataset.cases[int(dest)], dataset.cases[int(src)]
        result = next(primary)
        assert key == f'T{row:05d}' and home.control and donor.control
        assert sum(a != b for a, b in zip(home.facts, donor.facts, strict=True)) == 1
        group = (home.idx, suffix)
        doc_key = (home.idx, compact(donor.doc))
        assert labels.setdefault(doc_key, group) == group
        assert prior.setdefault(group, (doc_key, passed, effect, value)) == (doc_key, passed, effect, value)
        required, given = sheet(home.doc), sheet(donor.doc)
        assert required != given
        # Independent oracle for exchanges of rows between ready histories.
        status = 4 if required - given and given - required else 2 if required - given else 3
        assert result[0][:3] == [status, 0, 9] and not result[1]
        directions[status] += 1
        fields = counts[home.form]
        fields[7] += 1
        fields[8] += home.idx < donor.idx
        fields[10] += int(passed)
        fields[11] += result[0][1]
        pairs.add((home.idx, donor.idx))
    assert len(pairs) == 21734 and all((b,a) in pairs for a,b in pairs)
    assert directions == {2:102,3:102,4:21530}
    assert len(labels) == len(prior) == 17663
    assert sum(int(t[1]) for t in prior.values()) == 11964
    assert Counter(r[5] for r in dataset.moves) == {
        'Отклонена': 6196, 'Другой ответ': 8617, 'Потеря': 1308,
        'Появление': 1267, 'Тот же ответ': 3571, 'Открыт': 391, 'Нет подтверждения': 384}
    for idx, _ in prior:
        counts[dataset.cases[idx].form][9] += 1
    x = Counter()
    for i, probe in enumerate(dataset.probes, 1):
        out = next(primary)
        assert probe[0] == f'X{i:02d}'
        assert int(probe[6]) == out[0][1] and probe[7] == answer(out)
        x['stop' if out[0][0] >= 10 else 'ok' if out[0][1] else 'bad'] += 1
    assert x == {'ok':16, 'bad':9, 'stop':7} and next(primary, None) is None
    assert [sum(counts[n][i] for n in FIVE) for i in (5,7,10)] == [166,458,366]
    print('7096 controls, 10867 pairs, 21734 directions, 17663 keys, X01–X32 OK')


def exhaustive(dataset, work, counts, states):
    changes = Counter()
    pairs, dual = 0, 0
    results = observations(work, 'exhaust')
    for (_, home, donors), out in zip(dataset.exchanges(), results, strict=True):
        if not donors:
            assert out[0][:2] == [4,0]
            dual += 1
            continue
        pairs += len(donors)
        required = sheet(home.doc)
        for donor in donors:
            if not home.ready:
                assert out[0][0] == STOPS[home.state]
                continue
            accepted = required == sheet(donor.doc)
            assert bool(out[0][1]) == accepted
            if accepted:
                assert out[0][2] == states[home.idx][0][2] and out[1] == states[home.idx][1]
            if not donor.ready or home.idx == donor.idx:
                continue
            fields = counts[home.form]
            fields[14] += 1
            fields[15] += accepted
            if accepted and (states[donor.idx][0][2] != out[0][2] or states[donor.idx][1] != out[1]):
                changes[home.form] += 1
                fields[16] += 1
    assert pairs == 395217 and dual == 852 and changes == {78:30, 203:16}
    assert [sum(r[i] for r in counts.values()) for i in (14,15)] == [352136,126692]
    print('352136 exchanges within scope, 126692 matches, 46 different readings, 852 pair edits OK')


def chapters(ds, work, counts, states):
    """Reproduce the chapter table and check every exceptional donor/recipient pair."""
    by_code = {number(x[0]): int(x[1][0]) for x in rows('positions')}
    switches, reasons = defaultdict(Counter), defaultdict(Counter)
    results = observations(work, 'primary')
    for _ in ds.controls:
        next(results)
    for _, dest, _, _, _, change, _ in ds.moves:
        ch = by_code[ds.cases[int(dest)].form]
        switches[ch][change] += 1
        reasons[ch][next(results)[0][0]] += 1
    actual = list(rows('chapters'))
    assert len(actual) == 7
    effects = ('Другой ответ', 'Тот же ответ', 'Потеря', 'Появление', 'Открыт', 'Нет подтверждения')
    for ch, group in enumerate(actual[:6], 1):
        codes = [n for n in counts if by_code[n] == ch]
        section = {r[1].split('/')[0] for r in rows('positions') if number(r[0]) in codes}
        a = [sum(counts[n][i] for n in codes) for i in range(17)]
        expected = [ch, len(section), len(codes), *a[:12], *(switches[ch][key] for key in effects),
                    *(reasons[ch][s] for s in (2, 3, 4)), *a[14:], a[14] - a[15]]
        assert expected == list(map(int, group)), ch
    assert list(map(int, actual[-1][1:])) == [
        sum(int(row[i]) for row in actual[:6]) for i in range(1, len(actual[-1]))]
    lookup = {c.uid: c for c in ds.cases.values()}
    seen = set()
    for code, to, frm, a, b, doc, view, u, after, new, donor_view, donor_u in rows('sameRows'):
        receiver, donor = lookup[to], lookup[frm]
        assert receiver.form == donor.form == number(code)
        assert json.loads(a) == receiver.facts and json.loads(b) == donor.facts
        assert sheet(json.loads(doc)) == sheet(receiver.doc) == sheet(donor.doc)
        assert view == after and u == new and u != donor_u
        for c, label, result in ((receiver, view, u), (donor, donor_view, donor_u)):
            obs = states[c.idx]
            assert label == {0: 'Определено', 1: 'Неизвестно'}[obs[0][2]]
            assert answer(obs) == result
        seen.add((to, frm))
    assert len(seen) == 46
    assert {x[0] for x in rows('stories')} == {f'F{n:02}' for n in range(1, 26)}
    print('6 chapter totals, 46 distinct readings, F01–F25 checked.')


def additional(ds, work):
    tests = {}
    for request, result in lines(output(work, 'tests')):
        key = (request['form'], compact(request['submission']))
        assert tests.setdefault(key, result) == result
    statuses = Counter(entry[0][0] for entry in observations(work, 'tests'))
    assert statuses == {0:6781, 1:272, 2:368, 3:1758, 4:7724, 10:544, 11:1, 13:1, 17:1}
    for name, size in [('outside', 51), ('designed', 16)]:
        checks = list(rows(name))
        assert len(checks) == size
        for key, code, _, facts, proposed, expected in checks:
            out = tests[number(code), compact([json.loads(facts), *json.loads(proposed)])]
            status, ok, view = out[0][:3]
            if name == 'outside':
                actual = ['unknown', 'inapplicable', 'conflict', 'divided'][view-1] if ok and view else (
                    answer(out) if ok else 'stop'+str(status))
            else:
                actual = {0:'Принято', 2:'Не хватает', 3:'Лишнее', 4:'Лишнее и неполно'}[status]
            assert actual == expected, (key, actual, expected)
    past = defaultdict(set)
    for req, out in lines(output(work, 'past')):
        past[req['form'], tuple(req['submission'][0])].add(out[0][0] >= 10)
    assert len(past) == 4664 and sum(v == {True} for v in past.values()) == 4629
    assert all(len(v) == 1 for v in past.values())
    trials = Counter(req['form'] for req, _ in lines(output(work, 'bounds')))
    assert trials == {168:7350, 260:6350}
    assert Counter(o[0][0] for o in observations(work, 'bounds')) == {0:13418, 4:282}
    assert Counter(tuple(o[0]) for o in observations(work, 'journals')) == {
        (1,1,1):253, (1,1,0):927}
    assert Counter(o[0][0] for o in observations(work, 'faults')) == {0:393, 3:182}
    cases = {(c.form, tuple(c.facts)): c for c in ds.cases.values()}
    assert len(cases) == len(ds.cases)
    missing = {r[1]: r for r in rows('missingVersions')}
    assert len(missing) == 392
    gaps, answers = Counter(), []
    for request, out in lines(output(work, 'refinements')):
        n = request[0][0]
        case = cases[n, tuple(request[1])]
        row = missing.pop(case.uid)
        assert row[4] == (compact(out[2]) if out[2] else '—')
        assert row[5] == (compact(out[0]) if out[0] else '—')
        if row[2] == 'Буквальный пропуск':
            gaps[n] += 1
        if out[0] and not out[2]:
            answers.append((n, out[0]))
    assert not missing and gaps == {134:1, 141:3} and sorted(answers) == [(51,[30]), (51,[40])]
    print('Additional probes, stops, P168/P260, P051, P134/P141 and journal totals checked.')


def report(dataset, work):
    counts = {k:[0]*17 for k in dataset.by_form}
    states = original_views(dataset, work, counts)
    compare(dataset, work, counts, states)
    exhaustive(dataset, work, counts, states)
    summary = list(rows('summary'))
    assert len(summary) == 272
    for n, r in enumerate(summary, 1):
        assert r[0] == f'P{n:03d}' and counts[n] == list(map(int,r[5:22])), (r[0], counts[n], r[5:22])
    assert [sum(c[i] for c in counts.values()) for i in (1,2,3,4,10,11)] == [7783,7053,194,17,15538,0]
    chapters(dataset, work, counts, states)
    additional(dataset, work)
    blocks = list(observations(work, 'detail'))
    assert sum(r[1][2] for r in blocks) == 8567
    assert sum(r[0][1] and not r[1][2] for r in blocks) == 941
    print('All 272 summaries agree. 7783 admissible, 194 stopped, 7053 definite, 17 narrow at stops.')


def run(build, certify=False):
    checks = {name: (int(n),x,y) for name,n,x,y in rows('series')}
    ds = Dataset()
    run_series(build, checks, 'primary', ds.primary())
    run_series(build, checks, 'archive', ds.archive())
    run_series(build, checks, 'exhaust', (job for job, _, _ in ds.exchanges()))
    for key in ('tests', 'bounds', 'past', 'faults', 'journals', 'refinements', 'detail'):
        run_series(build, checks, key)
    run_series(build, checks, 'reason', reasons(build.work))
    assert len(checks) == 11 and sum(n for n,_,_ in checks.values()) == 170929
    report(ds, build.work)
    if certify:
        from certificates import confirm
        confirm(build, checks)
    print('All 11 series checked (170929 observations).')
