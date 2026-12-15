#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookForfeitFinal
open Obligations.Penalty Obligations.Audit.BookForfeit

def tariff (x : Nat) : Tariff :=
  ⟨x%5, (x/5%5)*2500, if x<25 then none else some (x/25-1)⟩

def main : IO Unit := do
  for a in [:150] do
    for b in [:150] do
      IO.println ((tariff a).boundedBy (tariff b))
  for x in [:2048] do
    let flag := fun n : Nat => decide (x / 2^n % 2 = 1)
    let form := fun n : Nat => match x/2^n%4 with
      | 0 => Form.oral
      | 1 => .document
      | 2 => .exchange
      | _ => .notarized
    let p : Agreement Nat := ⟨form 0,form 2,flag 4,flag 5,flag 6,[(1,2),(3,4)],flag 7,rate⟩
    let id := if flag 8 then 1 else 3
    let event := if flag 9 then 2 else 4
    IO.println ((clause p id event).instrument.recognizes (if flag 10 then id else 0) .contract)
  for rev in [:3] do
    let f := ordinary ⟨rev == 2, true, rev != 0, false, false⟩
    for u in [MinimumUnitReading.bookGap,.keepMinimum] do
      for r in [:9] do
        for lim in [:10] do
          let v := f.review .increasedStatute
          let ns := (List.range 11).filter fun n =>
            match decideAmount ⟨.increasedStatute,10⟩ (some ⟨true,r⟩) f (some n) lim u with
            | .ok d => d == Decision.mk 10 r n
            | .error _ => false
          IO.println (low r lim v :: high r lim v :: ns)

LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
def price(x,n):
    amount=4*(x%5)+n*(x//5%5)
    return min(amount,4*(x//25-1)) if x>=25 else amount
for a,b in product(range(150),repeat=2):
    assert next(results).strip()==str(all(price(a,n)<=price(b,n) for n in range(22))).lower()
passed=0
for x in range(2048):
    bit=lambda i: (x>>i)&1
    ok=bool(x//4%4 and bit(5) and bit(6) and bit(7) and bit(8)==bit(9) and bit(10))
    assert next(results).strip()==str(ok).lower()
    passed+=ok
empty=ranges=0
for rev,keep,r,lim in product(range(3),range(2),range(9),range(10)):
    lo,hi,*actual=json.loads(next(results))
    if not r or rev==0: expected=[r]
    elif rev==2: expected=[]
    elif r<=lim or (keep and r==1): expected=[r]
    else: expected=list(range(max(1,lim),r))
    assert actual==expected
    if not actual:
        empty+=1
        continue
    for loss,paid in product(range(11),repeat=2):
        possible={max(0,max(n,loss)-paid) for n in actual}
        assert possible==set(range(max(0,max(lo,loss)-paid),max(0,max(hi,loss)-paid)+1))
        ranges+=1
assert not list(results)
print('tariffs',150**2,'agreements',2048,'accepted',passed,'court',540,'empty',empty,'ranges',ranges)
PY
