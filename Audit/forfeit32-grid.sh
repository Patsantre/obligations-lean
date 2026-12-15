#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookForfeitTests
open Obligations.Penalty Obligations.Audit.BookForfeit

def main : IO Unit := do
  for x in [:512] do
    let code := fun d : Nat => x / 8^d % 8
    let i : Incident Nat Nat := ⟨7,0,1,.contract,
      fun d => if code d = 0 then none else some (code d / 3 * 100),
      fun d => match code d % 3 with
      | 0 => .excused
      | 1 => .liable
      | _ => .unknown⟩
    for t in [rate,Tariff.mk 3 0 none,Tariff.mk 2 100 (some 4)] do
      for p in [Period.mk 0 none,Period.mk 1 (some 1),Period.mk 4 none] do
        let a := i.assess ⟨.contract,t⟩ p 2
        let lo := a.confirmed.numerator * 10000 / a.confirmed.denominator
        let hi := a.possible.numerator * 10000 / a.possible.denominator
        IO.println (toString (lo::hi::possibleSums i t p 2))
  for x in [:27] do
    let status := fun d : Nat => match x / 3^d % 3 with
      | 0 => Liability.excused
      | 1 => .liable
      | _ => .unknown
    for a in [:4] do
      for b in [:4] do
        for c in [:4] do
          let rs : List Record := [⟨⟨0,none⟩,1,a*29000⟩,⟨⟨1,none⟩,2,b*29000⟩,⟨⟨0,none⟩,2,c*29000⟩]
          IO.println (checkFile ⟨rate,status,rs⟩)

LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
count=gaps=ok=0
for x in range(512):
    codes=[x//8**i%8 for i in range(3)]
    for fine,pen,cap in [(0,1,100),(3,0,100),(2,1,4)]:
        for period in [range(3),[1],[]]:
            vals=set()
            for bits in product(range(2),repeat=3):
                due=[codes[i]//3 for i in period if codes[i]%3==1 or codes[i]%3==2 and bits[i]]
                vals.add(min(cap,fine+pen*sum(due))*10000 if due else 0)
            lo,hi,*actual=json.loads(next(results))
            assert (lo,hi,set(actual))==(min(vals),max(vals),vals)
            count+=1
            gaps+=len(vals)<1+(hi-lo)//10000
for x in range(27):
    choices=[([0],[1],[0,1])[x//3**i%3] for i in range(3)]
    legal={(a+b,b+c,a+b+c) for a,b,c in product(*choices)}
    for triple in product(range(4),repeat=3):
        assert next(results).strip()==str(triple in legal).lower()
        ok+=triple in legal
assert not list(results)
print('assessments',count,'gaps',gaps,'reports',27*64,'compatible',ok)
PY
