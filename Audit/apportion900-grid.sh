#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookApportionOptions
open Obligations Obligations.Audit BookIndemnity BookApportion
open BookSync (history freeze key file)
def main : IO Unit := do
  let tests := [sample,two 160 130 0 50,two 160 130 25 25,two 290 0 50 0,
    two 10 280 11 39,two 10 280 10 40,two 160 130 50 1,two 160 130 49 0,
    two 160 129 50 0,two 160 131 50 0,{two 145 145 25 25 with keys := ["I","I"]},
    {sample with keys := ["II","I"]}]
  for d in [14,20,25] do
    for x in [none,some 0,some 140,some 240,some 290] do
      for y in [none,some 0,some 100,some 240,some 290] do
        for l in tests do
          let ok := BookApportion.check105 (BookCaseKey.second 15) (freeze false) key file history d
            (receipts x y) (ledger 50) archive (fun _ => l) [()]
          IO.println ok
  for a in [0,1,3,7,10,20] do
    for b in [0,1,5,9,20] do
      for x in [0,2,3,7,12,21] do
        for y in [0,1,5,9,20] do
          let c := (two x y 0 0).face
          let f := split a b
          let m := distribute "цена" f c ["I","II"] [left none,right none]
          let ns := BookApportion.options "цена" f c "I" ["II"] (left none) [right none]
          IO.println s!"{m "A" "I"} {m "A" "II"} {m "B" "I"} {m "B" "II"} {ns}"
  IO.println (BookApportion.options "цена" (split 140 100) (remaining sample) "I" ["II"] (left none) [right none])
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
n=live=feasible=0
for d,a,b,k in product([14,20,25],[None,0,140,240,290],[None,0,100,240,290],range(12)):
    ok=d>=15 and k in (0,1,2,3,5,11) and any(a in (None,i) and b in (None,240-i) for i in range(241))
    assert next(results).strip()==str(ok).lower(),(d,a,b,k)
    n+=1
    live+=ok
for a,b,x,y in product([0,1,3,7,10,20],[0,1,5,9,20],[0,2,3,7,12,21],[0,1,5,9,20]):
    *row,ns=next(results).split(maxsplit=4)
    valid=[(i,a-i,j,b-j) for i in range(a+1) for j in range(b+1) if i+j<=x and a+b-i-j<=y]
    assert json.loads(ns)==sorted({v[0] for v in valid},reverse=True),(a,b,x,y)
    if valid:
        assert tuple(map(int,row)) in valid
        feasible+=1
assert json.loads(next(results))==list(range(110,9,-1))
assert next(results,None) is None
print('apportion900',n,'joint',live,'tables',900,'feasible',feasible,'values',101)
PY
