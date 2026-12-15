#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPayerTests
open Obligations.PaymentComponents Obligations.ThirdPartyPayment Obligations.Audit.BookPayer
def orders : List Priority := [statutory,⟨.costs,.principal,.useInterest,by decide⟩,
  ⟨.useInterest,.costs,.principal,by decide⟩,⟨.useInterest,.principal,.costs,by decide⟩,
  ⟨.principal,.costs,.useInterest,by decide⟩,⟨.principal,.useInterest,.costs,by decide⟩]
def states := [Circumstance.absent,.existsButNotKnowable,.creditorKnewOrShouldKnow]
def main : IO Unit := do
  for m in [Performance.nonmonetary,.money false,.money true] do
    for a in states do
      for b in states do
        for personal in [false,true] do
          for ok in [false,true] do
            for n in [false,true] do
              for refused in [false,true] do
                let o := Offer313.mk m a b personal ok
                IO.println s!"{author o n} {o.mustAccept} {o.creditorInDefault refused}"
  for p in orders do
    for x in [:3] do
      for y in [:3] do
        for z in [:4] do
          for w in [:3] do
            let d := Debt.mk x y z w
            for n in [:11] do
              let v := moved d n p
              for k in [:11] do
                let a := (covered d n p).recover k
                let b := (shares d n p .independentUncompensatedInterest).recover k
                IO.println s!"{v.costs} {v.useInterest} {v.principal} {v.delayInterest} {a.toOriginal} {a.toPerformer} {a.unused} {b.toOriginal} {b.toPerformer} {b.unused}"
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results"; exit 1; }
python3 - "$tmp/results" <<'PY'
from itertools import product
from pathlib import Path
import sys
results = iter(Path(sys.argv[1]).read_text().splitlines())
from itertools import permutations
offers = rows = 0
for m,a,b,personal,ok,n,refused in product(range(3),range(3),range(3),*([range(2)]*4)):
    duty = bool(ok and not personal and (m==2 or a or b))
    sarbash = duty or bool(ok and not personal and n and m==1)
    delay = bool(refused and duty and (m==2 or a==2 or b==2))
    actual = next(results)
    assert actual == f"{sarbash} {duty} {delay}".lower(), (actual,m,a,b,personal,ok,n,refused)
    offers += 1
def allocate(k,left,right):
    first = min(left,k)
    second = min(right,k-first)
    return [first,second,k-first-second]
for order,x,y,z,w,n,k in product(permutations(range(3)),range(3),range(3),range(4),range(3),range(11),range(11)):
    due = [x,y,z,w]
    paid = [0]*4
    rest = n
    for i in (*order,3):
        paid[i] = min(rest,due[i])
        rest -= paid[i]
    expected = paid + allocate(k,sum(due)-sum(paid),sum(paid)) + allocate(k,z-paid[2],paid[2])
    actual = list(map(int,next(results).split()))
    assert expected == actual, (order,due,n,k,actual,expected)
    rows += 1
assert next(results,None) is None
print('offers',offers,'allocation',rows)
PY
