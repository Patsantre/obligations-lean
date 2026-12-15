#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRecoupContrast
open Obligations.Audit Obligations.Audit.BookRecoup Obligations.Audit.BookAuthorArchive
def main : IO Unit := do
  for date in [false,true] do
    for mode in [BookCoercion.Reading.author,.hypotheticalOrder] do
      for d in [(10 : Nat),14,15,16,20,25] do
        for p in [0,24,25,26,35,36] do
          for b in [0,10,15,16,26] do
            for e in [0,4,8] do
              for known in [false,true] do
                let hist := if known then knownSplit else []
                let u := d-b
                let v := (50-d-p)+(7-e)
                let yes := check mode date d (fee mode) hist 7 (.attributable .unjustifiedDemand)
                  (entries b p e) u v [([],0),(atCut,cap date)]
                let answer := match twoStages known d b p e with
                  | .ok (m,n,some w) => s!"{m} {n} {w}"
                  | .error .doubleRecovery => "refused"
                  | _ => "unexpected"
                let loss := match remaining BookUnified.ledger105.principal (50-d) 7 p e with
                  | .ok n => toString n
                  | _ => "error"
                IO.println s!"{yes} {answer} {loss}"

  for code in List.range 6561 do
    let bands := (List.range 4).map fun i =>
      let k := (code / (9^i)) % 9
      Band.mk i (k / 3) (k % 3)
    if checkBands 2 bands then
      IO.println ((List.range 4).map (largest 2 bands))
    else IO.println "none"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
passed=local=0
for date,mode,d,p,b,e,known in product(range(2),range(2),[10,14,15,16,20,25],
                                      [0,24,25,26,35,36],[0,10,15,16,26],[0,4,8],range(2)):
    net=max(0,50-d-p)+max(0,7-e)
    fixed=(b<=d and p<=50-d and e<=7 and (not known or max(p,b)<=25))
    joint=(b<=d and e<=7 and any(p<=f and b<=50-f and 0<=50-d-f<=10
            for f in ([25] if known else range(10,51))))
    assert not joint or fixed
    answer=f'{d-b} {net} {30-b}' if fixed else 'refused'
    got=next(results).strip()
    assert got==f'{str(joint).lower()} {answer} {net}',(d,p,b,e,known,got,answer,net,joint)
    passed+=joint
    local+=fixed
import json
curves=[v for v in product(range(3),repeat=4)
        if all(0<=y-x<=1 for x,y in zip(v,v[1:]))]
solved=0
for code in range(6561):
    bounds=[divmod(code//(9**i)%9,3) for i in range(4)]
    solutions=[v for v in curves if all(a<=n<=b for (a,b),n in zip(bounds,v))]
    got=next(results).strip()
    if solutions:
        solved+=1
        best=tuple(json.loads(got))
        assert best in solutions and best==tuple(map(max,zip(*solutions)))
    else:
        assert got=='none'
print('bands6561 6561',solved,6561-solved,file=sys.stderr)
assert next(results,None) is None and local>passed
print('recover4320 4320',passed,local-passed,4320-local,solved,6561-solved)
PY
