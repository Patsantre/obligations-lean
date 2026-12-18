#!/usr/bin/env python3
"""Portable build for the response checker. Only Python 3.10+ and Lean 4.8.0."""
import argparse
import concurrent.futures
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / 'lean'
EXAMPLES = ROOT / 'examples'
DRIVERS = {'ask': 'Driver', 'blocks': 'BlockDriver', 'reasons': 'ReasonDriver'}
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def validate_log(name, text):
    if re.search(r'\bsorry\b|\berror:|\bwarning:', text):
        raise ValueError(f'{name}\n{text[:800]}')
    for group in re.findall(r'depends on axioms: \[([^\]]*)\]', text):
        require(set(re.split(r',\s*', group.strip())) <= ALLOWED, f'{name}: {group}')


class Build:
    """Nothing is compiled into the checkout or borrowed from a Lake build."""

    def __init__(self, work, jobs):
        self.work, self.jobs = work, jobs
        self.library = work / 'lib'
        self.library.mkdir()
        self.env = dict(os.environ, LEAN_PATH=str(self.library), LEAN_NUM_THREADS='2',
                        TMPDIR=str(work))
        exe = os.environ.get('LEAN_BIN')
        exe = str(Path(exe).resolve() / 'lean') if exe else shutil.which('lean')
        require(exe, 'Укажите каталог с lean в LEAN_BIN или в PATH')
        self.lean = [exe, '-j', '1', '-s', '131072', '-M', '6800']
        ver = subprocess.check_output([exe, '--version'], cwd=ROOT, env=self.env, text=True)
        require('version 4.8.0,' in ver, ver)
        print(ver.rstrip(), file=sys.stderr)
        paths = sorted(LEAN.rglob('*.lean'))
        self.files = {p.stem: p for p in paths}
        require(len(paths) == len(self.files), 'Повтор имени модуля')
        self.deps = {}
        for key, p in self.files.items():
            s = p.read_text(encoding='utf-8')
            require(not re.search(r'\b(sorry|admit|native_decide|axiom)\b', s.replace('"axiom"', '""')), p)
            self.deps[key] = set(re.findall(r'^import (\S+)', s, re.M)) - {'Lean', 'Lean.Data.Json', 'Init'}
            require(self.deps[key] <= self.files.keys(), f'Не хватает модуля для {key}')

    def run_module(self, key):
        f = self.files[key]
        log = self.work / f'{key}.log'
        with log.open('wb') as dest:
            rc = subprocess.run(self.lean + ['-R', '.', '-o', str(self.library / (key+'.olean')), f.name],
                                cwd=f.parent, env=self.env, stdout=dest, stderr=subprocess.STDOUT)
        text = log.read_text(encoding='utf-8')
        require(not rc.returncode, f'{key}\n{text[:1300]}')
        validate_log(key, text)

    def compile(self, roots):
        waiting = set(roots)
        while True:
            closure = waiting.union(*(self.deps[k] for k in waiting))
            if closure == waiting:
                break
            waiting = closure
        size = len(waiting)
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.jobs) as pool:
            while waiting:
                ready = sorted(k for k in waiting if not (waiting & self.deps[k]))
                require(ready, f'Цикл импорта {waiting}')
                list(pool.map(self.run_module, ready))
                waiting.difference_update(ready)
        print(f'Собрано модулей Lean: {size}', file=sys.stderr)

    def theorem(self):
        proof = self.work / 'Verify.lean'
        proof.write_text('import AllQuestions\nopen Ledger.Layout\n#check all_questions\n'
                         '#print axioms all_questions\n#print axioms no_repeats\n', encoding='utf-8')
        out = subprocess.check_output(self.lean+[proof.name], cwd=self.work,
                                      env=self.env, encoding='utf-8')
        validate_log(proof.name, out)
        for title in ('all_questions', 'no_repeats'):
            require(f"'Ledger.Layout.{title}' " in out, title)
        print(out.rstrip())

    def execute(self, key, source, target):
        file = self.files[key]
        subprocess.run(self.lean + ['--run', file.name], stdin=source, stdout=target,
                       env=self.env, cwd=file.parent, check=True)

    def samples(self):
        # The short diagnostic examples and the full replay both use the stem "reason".
        samples = self.work / 'examples'
        samples.mkdir()
        for mode, driver in DRIVERS.items():
            stem = 'reason' if mode == 'reasons' else mode
            test = EXAMPLES / (stem+'.jsonl')
            out = samples / (stem+'.out.jsonl')
            with test.open('rb') as src, out.open('wb') as dest:
                self.execute(driver, src, dest)
            require(out.read_bytes() == (EXAMPLES/out.name).read_bytes(), mode)
            print(f'{mode} OK ({len(out.read_bytes().splitlines())})')


def unique_fields(pairs):
    fields = dict(pairs)
    require(len(pairs) == len(fields), 'Повтор ключа')
    return fields


def naturals(xs, depth):
    if not depth:
        return type(xs) is int and xs >= 0
    return isinstance(xs, list) and all(naturals(x, depth - 1) for x in xs)


def submit(build, mode):
    key, depth = ('blocks', 3) if mode == 'blocks' else ('submission', 2)
    with tempfile.TemporaryFile(dir=build.work) as inp:
        for i, line in enumerate(sys.stdin, 1):
            if not line.strip():
                continue
            x = json.loads(line, object_pairs_hook=unique_fields)
            require(type(x) is dict and set(x) == {key, 'form'} and type(x['form']) is int
                    and 1 <= x['form'] <= 272 and naturals(x[key], depth), f'Ошибка входа в строке {i}')
            inp.write((json.dumps(x, separators=(',', ':')) + '\n').encode())
        inp.seek(0)
        build.execute(DRIVERS[mode], inp, sys.stdout.buffer)


def run(work, args):
    build = Build(work, args.jobs)
    if args.task in DRIVERS:
        build.compile([DRIVERS[args.task]])
        submit(build, args.task)
        return
    build.compile(['AllQuestions'] if args.task == 'proof' else build.files)
    build.theorem()
    if args.task == 'proof':
        return
    build.samples()
    if args.task in ('verify', 'kernel'):
        import replay
        replay.run(build, certify=args.task == 'kernel')


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('task', default='samples', nargs='?',
                     choices=['samples', 'proof', 'verify', 'kernel', *DRIVERS])
    cli.add_argument('--jobs', type=int, default=min(4, os.cpu_count() or 1))
    cli.add_argument('--out', type=Path, help='Новый каталог для модулей и результатов')
    args = cli.parse_args()
    require(1 <= args.jobs <= 32, '--jobs от 1 до 32')
    require(__debug__, 'Запустите Python без -O и PYTHONOPTIMIZE')
    if args.out:
        path = args.out.expanduser().resolve()
        path.mkdir(parents=True, exist_ok=False)
        run(path, args)
    else:
        with tempfile.TemporaryDirectory(prefix='answer272-') as tmp:
            run(Path(tmp).resolve(), args)


if __name__ == '__main__':
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as e:
        sys.exit(str(e))
