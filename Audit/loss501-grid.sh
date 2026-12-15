#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPointLossEnd
open Obligations Obligations.Audit.BookPointLoss
def main : IO Unit := do
  for x in [yes,no,.pending] do
    for y in [yes,no,.pending] do
      for t in [2,3,4,5,6,7] do
        for n in [:151] do
          let state := match (fault (some (date 5)) x y).decide (date 2) (date t) with
            | .pending => 0
            | .noFault => 1
            | .culpable => 2
            | .faultNotRebutted => 3
            | _ => 99
          let money := match replaceClaim n with
            | .ok ⟨100,_,0,v⟩ => v
            | _ => 999
          let injunction := match stop.injunction (date t) (date 12) with
            | .ok none => 0
            | .ok (some _) => 1
            | _ => 99
          IO.println [state,money,injunction]
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
count=0
for a,b,t,n in product([True,False,None],[True,False,None],range(2,8),range(151)):
    state=2 if False in (a,b) else (0 if t<5 else 3) if None in (a,b) else 1
    assert json.loads(next(results))==[state,min(n,100),int(3<=t<6)]
    count+=1
assert not list(results)
print('loss501',count)
PY
