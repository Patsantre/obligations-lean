#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookDiagnosisPartial
open Obligations.Audit.BookDiagnosis.Filing
def main : IO Unit := do
  for a in [:6] do
    for b in [:6] do
      for x in [:6] do
        for y in [:6] do
          for paid in [:6] do
            for filed in [:6] do
              for order in [Obligations.Surety.Imputation.unsecuredFirst,.securedFirstByAgreement] do
                IO.println (afterCredit ⟨a,b⟩ [x,y] order paid filed)
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from pathlib import Path
from itertools import product
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
total=changed=0
for a,b,x,y,paid,filed in product(range(6),repeat=6):
    answers=[]
    for first in (False,True):
        units=[1]*a+[0]*b if first else [0]*b+[1]*a
        for payment in (x,y):
            units=units[payment:]
        secured=[u for u in units if u]
        expected=len(secured[paid:][:filed])
        got=int(next(rows))
        assert got==expected,(a,b,x,y,paid,filed,first,got,expected)
        answers.append(got)
        total+=1
    assert answers[0]>=answers[1]
    changed+=answers[0]!=answers[1]
assert next(rows,None) is None and total==93312
print("partial93312",total,changed)
PY
