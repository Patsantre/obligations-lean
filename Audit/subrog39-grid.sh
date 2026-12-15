#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSubrogationTests
open Obligations.Surety Obligations.Audit.BookSubrogation

def main : IO Unit := do
  for c in [:5] do
    for s in [:5] do
      let b : Balances := ⟨c,s⟩
      for x in [:1296] do
        let es := (List.range 4).map fun i =>
          let y := x/6^i%6
          if y < 3 then Event.cash y else .collateral (y-2)
        let r := run b es
        IO.println [r.originalCreditor,r.surety,credited b es]
  for x in [:15625] do
    let s : Case := ⟨x%5,[⟨x/5%5,x/25%5⟩,⟨x/125%5,x/625%5⟩,⟨4,x/3125%5⟩],4,0,0,0,0,0,0⟩
    IO.println (checkReturns (file Obligations.Audit.BookAccessory.base s))
  for c in [:8] do
    for s in [:8] do
      for sale in [:17] do
        for amt in [:10] do
          IO.println (((Balances.mk c s).distribute sale (.agreed amt)).toOption.isSome)

LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
import json
late=agreements=0
for c,s in product(range(5),repeat=2):
    for x in range(1296):
        a,b,k=c,s,0
        for i in range(4):
            y=x//6**i%6
            if y<3:
                k+=min(y,a)
                a=max(0,a-y)
            else:
                for _ in range(y-2):
                    if a: a-=1
                    elif b: b-=1
        assert json.loads(next(results))==[a,b,k]
for x in range(15625):
    pay,d1,n1,d2,n2,n3=[x//5**i%5 for i in range(6)]
    rs=[(d1,n1),(d2,n2),(4,n3)]
    ok=all(sum(n for t,n in rs if t<=d)<=(d>=2)*pay for d in range(5))
    late+=not ok and n1+n2+n3<=pay
    assert next(results).strip()==str(ok).lower()
for c,s,sale,n in product(range(8),range(8),range(17),range(10)):
    ok=any(i+n==min(sale,c+s) and n<=s for i in range(c+1))
    agreements+=ok
    assert next(results).strip()==str(ok).lower()
assert not list(results)
print('histories',32400,'returns',15625,'hidden_early',late,'splits',10880,'accepted',agreements)
PY
