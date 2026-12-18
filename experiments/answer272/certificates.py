"""Verify each executable observation by definitional equality in Lean's kernel."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import subprocess

from replay import compact, lines, output


def numeric(x):
    """Only natural literals and lists may be interpolated into Lean terms."""
    return (type(x) is int and x >= 0) or (type(x) is list and all(map(numeric, x)))


def spec(key, n):
    check = f'(select {n})'
    match key:
        case 'journals':
            return 'JournalProfiles', f'Journal.attached {check} {n}', 'Sheet'
        case 'faults':
            return 'Omissions', f'Omission.simulate {check}', 'Sheet'
        case 'refinements':
            return 'Completion', f'Narrow.recover {check}', 'Sheet'
        case 'detail':
            return 'Options272', f'Detail.assess {check} (Detail.vary {n})', 'Detail.Bundle'
        case 'reason':
            return 'Locate', f'Probe.explain {check}', 'Sheet'
        case _:
            return 'Catalog', f'test {check}', 'Sheet'


def sources(work, key):
    groups = defaultdict(list)
    for inp, result in lines(output(work, key)):
        if key == 'refinements':
            [n], *xs = inp
        else:
            n = inp['form']
            xs = inp['blocks' if key == 'detail' else 'submission']
        assert type(n) is int and 1 <= n <= 272 and numeric(xs) and numeric(result)
        groups[n].append((compact(xs), compact(result)))
    width, per_file = {'refinements': (12,48), 'detail': (18,54)}.get(key, (28,84))
    for n, records in sorted(groups.items()):
        module, action, typ = spec(key, n)
        for begin in range(0, len(records), per_file):
            batch = records[begin:begin+per_file]
            file = work / 'kernel' / f'P{n:03d}_{key}_{begin//per_file}.lean'
            buf = ['import Catalog']
            if module != 'Catalog':
                buf.append(f'import {module}')
            buf += ['open Ledger', 'set_option autoImplicit false',
                    'set_option maxHeartbeats 95000000', 'set_option maxRecDepth 100000']
            for k in range(0, len(batch), width):
                section = batch[k:k+width]
                buf.extend([f'def inputs{k} : List {typ} := [',
                            ',\n'.join(x for x,_ in section), ']',
                            f'theorem certify{k} : inputs{k}.map ({action}) = [',
                            ',\n'.join(answer for _,answer in section),
                            '] := by rfl', f'#print axioms certify{k}'])
            file.write_text('\n'.join(buf)+'\n', encoding='utf-8')
            yield file, len(batch), (len(batch)+width-1)//width


def confirm(build, checks):
    directory = build.work / 'kernel'
    directory.mkdir()

    def validate(job):
        file, count, claims = job
        log = file.with_suffix('.log')
        with log.open('wb') as stream:
            proc = subprocess.run(build.lean + [file.name], cwd=directory, env=build.env,
                                  stdout=stream, stderr=subprocess.STDOUT)
        text = log.read_text(encoding='utf-8')
        if proc.returncode or len(text.splitlines()) != claims or text.count('does not depend on any axioms') != claims:
            raise ValueError(f'{file.name}\n{text[:700]}')
        return count, claims

    files = proofs = total = 0
    with ThreadPoolExecutor(max_workers=build.jobs) as pool:
        for key in checks:
            jobs = list(sources(build.work, key))
            verified = 0
            for size, n in pool.map(validate, jobs):
                files += 1
                proofs += n
                verified += size
                if files % 200 == 0:
                    print('Kernel files checked:', files, flush=True)
            assert verified == checks[key][0]
            total += verified
            print(f'Kernel {key}: {verified} observations', flush=True)
    assert (files, proofs, total) == (3217, 7179, 170929)
    print(f'{files} files, {proofs} theorems by rfl, {total} observations, no axioms.')
