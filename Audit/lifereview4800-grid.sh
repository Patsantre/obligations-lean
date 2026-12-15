#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookLifeReview
open Obligations.Surety Obligations.Audit BookLife BookFill.ChargeTests BookDiagnosis.Positive
def label : Finding → Nat
  | .baseFailure => 0
  | .incomplete => 1
  | .rejected => 2
  | .stagedOnly => 3
  | .both => 4
def main : IO Unit := do
  let fs : List Facts := [{},third,enlarged,{refusals := [refusal 1000]},
    {succession := .debtTransfer (transfer 6 7)}, {succession := .debtTransfer (transfer 8 9)},
    {duration := .fixed ⟨1,1,2,by decide⟩, amendment := some (change 2400 true)},
    {amendment := some (change 1600 false)}]
  let tests : List (List Ask) :=
    [[],[([suit],400)],[([suit],0)],split,[(early,500),(late,400)],
     [([{suit with atTime := endDate}],0)],[([suit],200)],[([suit],500),([suit],400)]]
  for m in [Variant.registered,.waiting,.minimum] do
    for x in [none,some 11,some 12,some 16,some 40] do
      for gap in [none,some (-1),some 0,some 30,some 31] do
        for f in fs do
          for qs in tests do
            IO.println (label (review m x gap f qs))
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from pathlib import Path
from itertools import product
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
# Дни 3, 4, два обращения до срока, второе после срока, день ликвидации.
answers=[[400,400,400,400,None],[400,0,400,400,0],[500,0,500,400,0],
         [0]*5,[0]*5,[None]*5,[None]*5,[200,200,200,200,None]]
tests=[[],[(0,400)],[(0,0)],[(0,400),(1,0)],[(2,500),(3,400)],[(4,0)],[(0,200)],[(0,500),(0,400)]]
counts=[0]*5
for allowed,x,gap,vals,qs in product([{16},set(range(12,40)),{None}],[None,11,12,16,40],
                                       [None,-1,0,30,31],answers,tests):
    if x not in allowed or gap in (-1,31):v=0
    elif any(vals[j] is None for j,n in qs):v=1
    elif any(vals[j]!=n for j,n in qs):v=2
    elif any(j!=4 and n<400 for j,n in qs) or len(set(n for j,n in qs))>1:v=3
    else:v=4
    got=int(next(rows))
    assert v==got,(allowed,x,gap,vals,qs,v,got)
    counts[v]+=1
assert next(rows,None) is None and sum(counts)==4800 and min(counts)>0
print("lifereview4800",*counts)
PY
