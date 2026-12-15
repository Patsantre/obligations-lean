#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookGuarantorTests
open Obligations.Surety Obligations.PluralObligation
open Obligations.Audit.BookGuarantor Obligations.Audit.RecourseAllocation.Reimbursement

def main : IO Unit := do
  for x in [:4096] do
    let bits := fun i : Nat => decide (x / 2^i % 2 = 1)
    let e : Impairment := ⟨⟨x%8,x/64%2⟩,⟨x/8%8,0⟩,bits 7,bits 8,bits 9,bits 10⟩
    for exposure in [:9] do
      IO.println (e.release (bits 11) exposure)
  for a in [:5] do
    for b in [:5-a] do
      let start := JointAccount.start (JointCoverage.whole (n := 3) (face := 4))
      let acct := ((start.post (.surety 0) a).post (.surety 1) b).post (.surety 2) (4-a-b)
      for x in [:64] do
        let pay := fun i j : Fin 3 => if i = j then 0 else
          x / 2^(2*i.val + if j.val < i.val then j.val else j.val-1) % 2
        for y in [:8] do
          let l := fun i : Fin 3 => y / 2^i.val % 2
          let u := fun i => l i + 2
          let lo := least acct pay l
          let hi := most acct pay u
          let ok := [0,1,2].all fun i => decide (receivedBy pay i ≤ acct.outlay i ∧ lo i ≤ hi i)
          IO.println (ok && decide (sumMembers 3 lo ≤ 4 ∧ 4 ≤ sumMembers 3 hi))
  for k in [:8] do
    for x in [:8] do
      for y in [:8] do
        for r in [:8] do
          let t := {general with totalPaymentLimit := some k}
          match t.amount 5 [{oldDebt with overduePrincipal := x},{newDebt with overduePrincipal := y}]
              [⟨9,3,.principal,r,some 100⟩] with
          | .ok n => IO.println n
          | _ => throw (IO.userError "unexpected amount failure")

LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
count=matched=0
for x in range(4096):
    bit=lambda i: (x>>i)&1
    allowed=bit(7) and bit(8) and bit(9) and (bit(11) or not bit(10))
    for exposure in range(9):
        expected=sum(1 for n in range(exposure) if x//8%8<=n<x%8-bit(6)) if allowed else 0
        assert int(next(results))==expected
        count+=expected>0
pairs=[(i,j) for i in range(3) for j in range(3) if i!=j]
for a in range(5):
    for b in range(5-a):
        paid=[a,b,4-a-b]
        for x,y in product(range(64),range(8)):
            possible=False
            for d in product(*(range(y>>i&1,(y>>i&1)+3) for i in range(3))):
                if sum(d)!=4: continue
                transfers=[min(max(0,paid[i]-d[i]),max(0,d[j]-paid[j])) for i,j in pairs]
                if all(t>=x>>k&1 for k,t in enumerate(transfers)):
                    possible=True
                    break
            assert next(results).strip()==str(possible).lower(),(a,b,x,y)
            matched+=possible
for k,x,y,r in product(range(8),repeat=4):
    assert int(next(results))==max(i+j for i in range(x+1) for j in range(y+1) if i+j<=max(0,k-r))
assert not list(results)
print('exposures',4096*9,'positive',count,'redistributions',15*64*8,'feasible',matched,'limits',8**4)
PY
