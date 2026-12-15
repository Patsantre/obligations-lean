#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookEnumerateTests
open Obligations Obligations.Audit Obligations.Audit.BookEnumerate
def main : IO Unit := do
  for n in [:10] do
    for l in [:11] do
      for r in [Penalty.MinimumUnitReading.bookGap,.keepMinimum] do
        let h := BookSanctionTests.policy.court
        let a := {h with accrued := {h.accrued with amount := n},floor := l}
        let xs : List (Option Nat) := outcomes ⟨.security,4⟩ PUnit.unit ⟨a,⟨0,0⟩,⟨0,0⟩,r⟩
        IO.println (xs.map fun x => x.map Nat.succ |>.getD 0)
  for n in [:7] do
    for l in [:7] do
      for h in [l:7] do
        for c in [:4] do
          let xs : List Nat := outcomes ⟨.security,11⟩ PUnit.unit ⟨⟨n,l,h,c⟩,⟨0,0⟩,⟨0,0⟩,()⟩
          IO.println xs
  for i in [:5] do
    for j in [:5] do
      for k in [:5] do
        for n in [:i+j+k+1] do
          let xs : List IndependentGuarantee.BeneficiaryLiability.Shares :=
            outcomes ⟨.security,19⟩ PUnit.unit ⟨⟨⟨i,j,k⟩,n,none⟩,⟨0,0⟩,⟨0,0⟩,()⟩
          IO.println (xs.map fun s => s.bank*100+s.principal*10+s.surety)
          for x in xs do
            if losses ⟨⟨i,j,k⟩,n,some x⟩ != [x] then throw (IO.userError "evidence")
  for i in [:4] do
    for l in [:4] do
      for o in [:3] do
        for cap in [none,some 0,some 1,some 3,some 6] do
          for c in [IndependentGuarantee.GuarantorLiability.Conduct.absenceOfIntentProved,
            .intentional,.absenceNotProvedInCourt,.unresolved] do
            for paid in [:4] do
              let xs : List (Nat × Nat) := outcomes ⟨.security,21⟩ PUnit.unit
                ⟨⟨i,l,o,cap,c,paid⟩,⟨0,0⟩,⟨0,0⟩,()⟩
              IO.println (xs.map fun x => x.1*10+x.2)
  for i in [:32] do
    for j in [:32] do
      let sel := fun n : Nat => ((List.range 5).filter (fun x => n.testBit x)).map
        (fun x => [none,some 0,some 12,some 16,some 39][x]!)
      IO.println (BookEnumerate.compare (sel i) (sel j))
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
count=0
def check(expected):
    global count
    actual=json.loads(next(results))
    assert actual==expected,(count,actual,expected)
    count+=1
for n,l,r in product(range(10),range(11),range(2)):
    if n<=l: check([n+1])
    elif n==1: check([0] if not r else [2])
    else: check([x+1 for x in reversed(range(max(1,l),n))])
for n,l,h,c in product(range(7),range(7),range(7),range(4)):
    if h>=l: check([x for x in reversed(range(n+1)) if min(n,l)<=x<=h+c])
for i,j,k in product(range(5),repeat=3):
    possible=list(product(range(i+1),range(j+1),range(k+1)))
    for n in range(i+j+k+1):
        check(sorted([a*100+b*10+c for a,b,c in possible if a+b+c==n],reverse=True))
for i,l,o,cap,c,paid in product(range(4),range(4),range(3),[None,0,1,3,6],range(4),range(4)):
    full=i+max(l-i,0)+o
    low=min(full,cap) if cap is not None else full
    vals=[low] if c==0 else [full] if c!=3 else sorted({low,full})
    check([v*10+max(v-paid,0) for v in vals])
for i,j in product(range(32),repeat=2): check(i==j)
assert next(results,None) is None
print("enumerate105",count)
PY
