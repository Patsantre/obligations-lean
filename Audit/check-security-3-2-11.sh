#!/usr/bin/env bash
# Run after Audit/check-model.sh with the same Lean toolchain.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 Audit/verify-text.py > "$tmp/book.tsv"
cmp Audit/BookText.tsv "$tmp/book.tsv"
python3 Audit/verify-map.py
for grid in forfeit32 forfeit32-law guarantor36 subrog39 warn311; do
  bash "Audit/$grid-grid.sh"
done
python3 - "$tmp/proofs.lean" <<'PY'
from pathlib import Path
import re,sys
names=[]
for group in ('Forfeit','Guarantor','Subrogation','Warning'):
    ns='Obligations.Audit.Book'+group
    for p in sorted(Path('Audit').glob('Book'+group+'*.lean')):
        names.extend(ns+'.'+name for name in re.findall(r'^theorem\s+(\w+)',p.read_text(),re.M))
if not names or len(set(names)) != len(names):
    raise SystemExit('Пустой перечень или повтор теоремы')
Path(sys.argv[1]).write_text('import Audit.BookWarningTests\n'+
    ''.join('#print axioms '+n+'\n' for n in names))
PY
"${LAKE:-lake}" env lean "$tmp/proofs.lean" > "$tmp/proofs.log" || { cat "$tmp/proofs.log"; exit 1; }
python3 - "$tmp" <<'PY'
from pathlib import Path
import re,sys
d=Path(sys.argv[1])
expected={line.split()[-1] for line in (d/'proofs.lean').read_text().splitlines() if line.startswith('#print')}
seen=set()
for line in (d/'proofs.log').read_text().splitlines():
    m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",line)
    if not m or (m[2] and set(m[2].split(', '))-{'propext','Quot.sound','Classical.choice'}):
        raise SystemExit(line)
    seen.add(m[1])
if seen!=expected:
    raise SystemExit(str(sorted(seen ^ expected)))
print('Проверены зависимости теорем главы 3 §§ 2–11:',len(seen))
PY
