#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookJointChoiceCheck
open Obligations.Audit.BookJointChoice Obligations.ChoiceOfPerformance
def main : IO Unit := do
  for h in [Holder.debtor,.creditor,.thirdParty] do
    for cut in [3:7] do
      for a in [0,3,4,5,6] do
        for b in [0,3,4,5,6] do
          for x in [7,8,10] do
            for y in [7,8,10] do
              for m in [:8] do
                IO.println (trial h cut a b x y m)
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
count=0
cores=[0]*5
worlds=[{i for i,f in zip((7,8,9),bits) if f} for bits in product(range(2),repeat=3)]
for h,cut,a,b,x,y,m in product(range(3),range(3,7),[0,3,4,5,6],[0,3,4,5,6],[7,8,10],[7,8,10],range(8)):
    events=[]
    if 1<=a<=min(4,cut) and x in (7,8): events.append((a,0,x))
    if 1<=b<=cut and y in (7,8) and ((h==1 and b<=4) or (h==0 and b>4)): events.append((b,1,y))
    permitted=[min(events)[2]] if events else [7,8]
    def holds(w):
        return [any(site not in w for site in permitted), (7 in w)==bool(m&1),
                (8 in w)==bool(m&2), (7 if m&4 else 9) in w]
    table=[holds(w) for w in worlds]
    head,*answer=json.loads(next(results))
    if head==0:
        assert set(answer)<=set((7,8,9)) and all(holds(set(answer)))
    else:
        assert head==1 and answer and len(set(answer))==len(answer) and set(answer)<=set(range(4))
        assert not any(all(t[i] for i in answer) for t in table)
        for j in answer:
            assert any(all(t[i] for i in answer if i!=j) for t in table)
        cores[len(answer)]+=1
    count+=1
assert not list(results)
assert cores[3]>0 and cores[2]>0
print('choice105',count,cores)
PY
