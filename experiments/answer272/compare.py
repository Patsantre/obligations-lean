#!/usr/bin/env python3
"""Optional historical comparison. Requires the main project's Lake build.

The old procedures run in a temporary overlay. Nothing is copied to the
main library and no part of this overlay is imported by check.py.
"""
import argparse
import csv
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from check import Build, ROOT, require, validate_log
from replay import Dataset, compact, lines, number, sha

PROJECT = ROOT.parents[1]
REF = ROOT / 'reference'
TARGETS = ['OldU', 'OldWhole', 'BridgeTrust', 'Confirmation', 'Axioms', 'Driver']
NAMES = {137: 'examination', 144: 'suspension', 159: 'deposit', 219: 'interest', 259: 'transfer'}
# Digests of the old programs' outputs, checked only after running them.
PINS = {'OldU': '5e7da998b82faf02dcae94e61a3f626bcfaa3f6129c56906b8be8ffc7a0d8ac9',
        'OldWhole': 'e0604dbfae084c028a88259c231e1b6b13e3630a9b5f3a1e0654f9c7760058a5'}


def module_file(key, suffix):
    return Path(*key.split('.')).with_suffix(suffix)


class Overlay(Build):
    """Rebuild modified modules and their dependants, reuse unmodified prerequisites."""

    def prepare(self):
        self.bases = {}
        overrides = set()
        for p in sorted(REF.rglob('*.lean')):
            if p.relative_to(REF).parts[0] == 'Audit':
                key = '.'.join(p.relative_to(REF).with_suffix('').parts)
                self.bases[key] = REF
                overrides.add(key)
            else:
                key = p.stem
                self.bases[key] = p.parent
            require(key not in self.files, key)
            self.files[key] = p
        rebuild = {}

        def visit(key):
            if key in rebuild:
                return rebuild[key]
            src = self.files.get(key, PROJECT / module_file(key, '.lean'))
            self.files[key] = src
            deps = {k for k in re.findall(r'^import (\S+)', src.read_text(encoding='utf-8'), re.M)
                    if k.split('.')[0] not in {'Init', 'Lean', 'Std'}}
            self.deps[key] = {k for k in deps if visit(k)}
            changed = src.is_relative_to(ROOT) or bool(self.deps[key])
            if not changed:
                olean = module_file(key, '.olean')
                base = PROJECT / '.lake' / 'build' / 'lib' / olean
                require(base.is_file(), f'Сначала выполните lake build в корне проекта. Нет {olean}')
                link = self.library / olean
                link.parent.mkdir(parents=True, exist_ok=True)
                link.symlink_to(base)
            elif not src.is_relative_to(ROOT):
                self.bases[key] = PROJECT
            rebuild[key] = changed
            return changed

        for target in TARGETS:
            visit(target)
        assert len(overrides) == 23 and overrides <= rebuild.keys()
        assert set(self.bases) <= rebuild.keys()
        affected = {key for key, base in self.bases.items() if base == PROJECT}
        require(affected == {'Audit.Trial272', 'Audit.Trial272.Linked'}, affected)
        print('Unchanged Lake modules:', sum(not x for x in rebuild.values()), flush=True)

    def run_module(self, key):
        if key not in self.bases:
            return super().run_module(key)
        root = self.bases[key]
        target = self.library / module_file(key, '.olean')
        target.parent.mkdir(parents=True, exist_ok=True)
        require(not target.is_symlink(), key)
        args = self.lean + ['-R', '.', '-o', str(target), str(self.files[key].relative_to(root))]
        p = subprocess.run(args, cwd=root, env=self.env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, encoding='utf-8')
        (self.work / (key + '.log')).write_text(p.stdout, encoding='utf-8')
        require(p.returncode == 0, f'{key}\n{p.stdout[:1200]}')
        validate_log(key, p.stdout)


def run_lean(build, name, jobs):
    source, target = (build.work / f'{name}.{kind}.jsonl' for kind in ('in', 'out'))
    with source.open('w', encoding='utf-8') as out:
        for item in jobs:
            print(compact(item), file=out)
    with source.open('rb') as f, target.open('wb') as dest:
        build.execute(name, f, dest)
    if name in PINS:
        require(sha(target) == PINS[name], f'Изменился результат {name}')
    print(name, sha(target), flush=True)
    return list(lines(target))


def prior_inputs(ds):
    with (REF / 'masks.tsv').open(encoding='utf-8', newline='') as f:
        source = csv.reader(f, delimiter='\t')
        next(source)
        masks = {number(code): json.loads(raw) for code, raw in source}
    assert masks.keys() == ds.fields.keys()
    docs = {c.idx: {} for c in ds.controls}
    for _, home, donor, num, *_ in ds.moves:
        rs = ds.cases[int(donor)].doc
        assert docs[int(home)].setdefault(int(num), rs) == rs
    # Eight conflicting histories of P078 were retained in the historical replay.
    receivers = sorted((c for c in ds.cases.values()
                        if c.control or (c.form == 78 and c.facts[-2:] == [1, 1])),
                       key=lambda c: c.uid)
    for c in receivers:
        proposals = docs.get(c.idx, {})
        alternatives = [proposals[j+1] for j in range(len(proposals))]
        yield c, dict(number=c.form, cols=ds.fields[c.form], masks=masks[c.form],
                      cases=[[[c.form], c.facts], c.doc, *alternatives])


def decode(v):
    assert all(x > 0 for x in v)
    return compact([x - 1 for x in v]) if v else '—'


def effect(first, other):
    if first == other:
        return 'Открыт' if first == '—' else 'Тот же ответ'
    if first == '—':
        return 'Появление'
    return 'Потеря' if other == '—' else 'Другой ответ'


def interpret(home, after):
    # Special readings need confirmation by the original procedure and
    # by a fresh interpretation under the same recipient facts.
    if not after[0][1]:
        return 'Отклонена', '×'
    if home[1] != [0]:
        if home[3] != after[3] or (home[4] and home[4] != after[2]) or home[4] != after[4]:
            return 'Нет подтверждения', decode(after[4])
    return effect(decode(home[4]), decode(after[4])), decode(after[4])


def prior(ds, build):
    jobs = list(prior_inputs(ds))
    results = run_lean(build, 'OldU', (req for _, req in jobs))
    observed = {}
    stops = special = accepted = 0
    for (case, req), (echo, (real, scores)) in zip(jobs, results, strict=True):
        assert req == echo and real[7:] == case.doc * 2
        assert scores[0] == real[:4] and len(scores) == len(req['cases'])
        own = scores[1]
        assert own[0][1] == 1
        special += own[1] != [0]
        if not case.control:
            assert scores[0][3] == [31] and len(scores) == 2
            stops += 1
            continue
        assert decode(own[4]) == case.narrow
        for i, score in enumerate(scores[2:], 1):
            observed[case.idx, i] = score[0][1], *interpret(own, score)
    for name, dest, _, key, passed, status, u in ds.moves:
        value = observed[int(dest), int(key)]
        assert value == (int(passed), status, u), (name, value, status, u)
        accepted += value[0]
    assert len(jobs) - stops == 7096 and stops == 8 and special == 222
    assert len(observed) == 17663 and sum(x[0] for x in observed.values()) == 11964
    assert accepted == 15538
    print('C: 7096 controls, 8 conflicts, 222 special readings. '
          '15538/21734 directions accepted, 11964/17663 distinct.', flush=True)


def five(ds, build):
    cutoff = len(ds.controls) + len(ds.moves)
    selected = [(i, x) for i, x in enumerate(ds.primary()) if x['form'] in NAMES]
    jobs = [dict(form=NAMES[x['form']], original=i < cutoff, submission=x['submission'])
            for i, x in selected]
    previous = run_lean(build, 'OldWhole', jobs)
    now = run_lean(build, 'Driver', (x for _, x in selected))
    assert len(previous) == len(now) == 166 + 458 + 32
    for (_, request), orig, (q, result, _), (echo, out) in zip(
            selected, jobs, previous, now, strict=True):
        assert echo == request and q == orig
        assert (result[0][1], result[1]) == (out[0][1], out[1]), (q, result, out)
    print('wholeAnswer: 166 controls, 458 directions, 32 probes. Admission and U agree.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=min(os.cpu_count() or 1, 4))
    parser.add_argument('--out', type=Path, help='Новый каталог для сборки и полных результатов')
    args = parser.parse_args()
    require(__debug__, 'Запустите Python без -O и PYTHONOPTIMIZE')
    require(1 <= args.jobs <= 32, '--jobs от 1 до 32')

    def run(work):
        build = Overlay(work, args.jobs)
        build.prepare()
        build.compile(TARGETS)
        ds = Dataset()
        prior(ds, build)
        five(ds, build)

    if args.out:
        path = args.out.expanduser().resolve()
        path.mkdir(parents=True, exist_ok=False)
        run(path)
    else:
        with tempfile.TemporaryDirectory(prefix='compare272-') as tmp:
            run(Path(tmp).resolve())


if __name__ == '__main__':
    main()
