#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookLossShareTests
open Obligations.PluralObligation
open Obligations.Audit.BookLossShare
open Obligations.Audit.BookMatrix (fill)

def main : IO Unit := do
  let d := Division.equal 4 6
  for f in [(1 : Fin 4),2,3] do
    for loss in [:7] do
      let plan := fill 4 (spread f 1) (loss % 3)
      let cost := burden d f loss plan
      let recov : Recourse.Recovery d 0 := if h : f ≠ 0 then
        if w : loss ≤ d.amount f then .loss f h loss w else .ordinary
        else .ordinary
      let ids := [(0 : Fin 4),1,2,3]
      for i in ids do
        IO.println s!"{cost i} {(recov.gross i).getD 99}"
      for code in [:1331] do
        let prior := fun i : Fin 4 => if i = 0 then 0 else code / (11^(i.val-1)) % 11
        let minBonus := required d f loss prior
        let ok := ids.all (fun i => decide (minBonus i ≤ spread f 1 i)) &&
          decide (sumMembers 4 minBonus ≤ loss % 3)
        IO.println (if ok then 1 else 0)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
cases=feasible=plans=0
for f in range(1,4):
    for loss in range(7):
        options=[]
        for x in product(range(loss+1),repeat=3):
            if sum(x)!=loss or max(x)-min(x)>1: continue
            cost=[6+y for y in x]
            cost.insert(f,6-loss)
            options.append(cost)
        plans+=len(options)
        c,g=zip(*(map(int,next(results).split()) for _ in range(4)))
        assert list(c) in options and sum(c)==24
        assert list(g)==[0 if i in (0,f) else c[i] if len(options)==1 else 99 for i in range(4)]
        for z,y,x in product(range(11),repeat=3):
            ok=any(x<=v[1] and y<=v[2] and z<=v[3] for v in options)
            assert int(next(results))==ok,(f,loss,x,y,z)
            feasible+=ok
            cases+=1
assert next(results,None) is None
print('plans',plans,'bounds',cases,'feasible',feasible,'excluded',cases-feasible)
PY
