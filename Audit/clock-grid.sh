#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClockTests
open Obligations.PerformanceTerm Obligations.ReciprocalPerformance Obligations.Audit.BookClock
def main : IO Unit := do
  for x in [:7] do
    for y in [:7] do
      for z in [:7] do
        for a in [:4] do
          for b in [:4] do
            let j : Journal := [⟨.customer,a,x⟩,⟨.provider,0,1⟩,⟨.customer,b,y⟩,⟨.customer,2,z⟩]
            for k in [:5] do
              let response := protection sale (deal .provider {} generalDemand 1) j .provider .refuse none k
              let refusal := (response.toOption.map Protection.qty).getD 99
              let n := (fullDay sale j .customer k).getD 99
              let f := match due sale j .provider k ⟨[9,10]⟩ generalDemand with
                | .ok (.determined w) => w.last
                | .ok .awaitingEvent => 99
                | _ => 98
              IO.println s!"{n} {f} {refusal}"
  for day in [:41] do
    for n in [:6] do
      for mask in [:32] do
        let cal : Calendar := ⟨[7,8,9,30,31].filter fun i => mask / 2^(if i < 30 then i-7 else i-27) % 2 == 1⟩
        for a in [generalDemand,loanDemand] do
          let t := Term.onDemand (.received n) a
          let stop := match t.schedule cal day with
            | .determined w => w.last
            | _ => 99
          IO.println s!"{stop} {t.creditorDelayOnRefusal day 2 false true true}"
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results"; exit 1; }
python3 - "$tmp/results" <<'PY'
from itertools import product
from pathlib import Path
import sys
results = iter(Path(sys.argv[1]).read_text().splitlines())
rows = deadlines = 0
for x,y,z,a,b,k in product(range(7),range(7),range(7),range(4),range(4),range(5)):
    total = 0
    start = end = 99
    for day,qty in sorted([(a,x),(b,y),(2,z)]):
        if day > k: break
        total += qty
        if total >= 10:
            start = day
            end = start+7
            while end in (9,10): end += 1
            break
    expected = [start,end,1 if k>1 and start==99 else 0]
    actual = list(map(int,next(results).split()))
    assert expected == actual, (x,y,z,a,b,k,actual,expected)
    rows += 1
for d,n,mask,period in product(range(41),range(6),range(32),[7,30]):
    closed = {v for i,v in enumerate([7,8,9,30,31]) if mask & (1<<i)}
    end = n+period if d>=n else 99
    while end in closed: end += 1
    expected = f"{end} {2<d<n}".lower()
    actual = next(results)
    assert expected == actual, (d,n,mask,period,actual,expected)
    deadlines += 1
assert next(results,None) is None
print('advances',rows,'demands',deadlines)
PY
