#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookAccessoryTests
open Obligations.Security
open Obligations.Audit.BookAccessory

def main : IO Unit := do
  for x in [:15625] do
    let obs := (List.range 3).map fun i =>
      Observation.mk (x/25^i%5) (x/25^i/5%5)
    let k := lower obs
    IO.println (if obs.all (fun o => decide (min o.balance k = o.covered)) then k+1 else 0)
  for n in [:8] do
    for keep in [false,true] do
      for x in [:4096] do
        let r := {repairCase with deposit := n, carryDeposit := keep}
        let ys := (List.range 4).map fun i => x/8^i%8
        let a := close r ys
        IO.println s!"{a.credited} {a.refund} {a.damages}"
  for due in [:8] do
    if h : due ≤ 7 then
      let p : Position Nat Nat := ⟨0,1,2,.restitution,7,due,h⟩
      for x in [:512] do
        let sources : Fin 3 → Instrument Nat := fun i =>
          ⟨0,if i = 0 then .surety else if i = 1 then .pledge else .securityPayment,
            true,some (x/8^i.val%8),false,true⟩
        IO.println (ceiling p sources)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
limits=unique=losses=partial=overlap=0
for x in range(15625):
    obs=[(x//25**i%5,x//25**i//5%5) for i in range(3)]
    choices=[n for n in range(6) if all(min(b,n)==a for b,a in obs)]
    assert int(next(results))==(min(choices)+1 if choices else 0)
    limits+=bool(choices)
    unique+=len(choices)==1
for n in range(8):
    for keep in (False,True):
        for x in range(4096):
            claim=sum(x//8**i%8 for i in range(4))
            used=min(n,claim) if keep else 0
            assert tuple(map(int,next(results).split()))==(used,n-used,claim-used)
            losses+=1
            partial+=0<used<n
for due in range(8):
    for x in range(512):
        caps=[x//8**i%8 for i in range(3)]
        totals={sum(row) for row in product(*(range(k+1) for k in caps)) if sum(row)<=due}
        assert totals==set(range(int(next(results))+1))
        overlap+=sum(min(c,due) for c in caps)>due
assert next(results,None) is None
print('observations 15625 feasible',limits,'unique',unique,'repair',losses,'partial',partial,'portfolios 4096 overlap',overlap)
PY
