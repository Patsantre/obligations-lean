#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPromiseFinal
open Obligations.IndependentGuarantee Obligations.Audit.BookPromise

def main : IO Unit := do
  for c in [:5] do
    for n in [:6] do
      let a := Quantity.fixed (Key := String) n
      let b := Quantity.add source source
      for q in [source,b,.subtract a b,.subtract b (.add source a),
          .atMost c (.subtract a source),.fromDay 5 a (.atMost c b),
          .subtract (.atMost c source) source,.add (.subtract a source) source] do
        for d in [4,5] do
          IO.println (((infer missing d q "поставка").map Nat.succ).getD 0)
          for m in [:10] do
            let obs : List (Observation String) := [⟨q,d,m⟩]
            IO.println (bound missing obs :: solutions missing obs)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
total=unique=0
for c,n,i,d in product(range(5),range(6),range(8),[4,5]):
    def f(x):
        return [x,2*x,max(n-2*x,0),max(x-n,0),min(c,max(n-x,0)),
                n if d<5 else min(c,2*x),max(min(c,x)-x,0),max(n-x,0)+x][i]
    values={f(x) for x in range(125)}
    assert int(next(results))==(1+min(values) if len(values)==1 else 0)
    unique+=1
    for m in range(10):
        b,*actual=json.loads(next(results))
        assert actual==[x for x in range(b,-1,-1) if f(x)==m]
        assert all((f(x)==m)==(b in actual) for x in range(b,b+100))
        total+=1
assert not list(results)
print(total,"solution lists and tails,",unique,"inferences OK")
PY
