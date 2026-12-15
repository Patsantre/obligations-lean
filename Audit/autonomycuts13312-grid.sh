#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookAutonomyCutsComplete
open Obligations Obligations.Audit IndependentGuarantee IndependentGuarantee.Independence BookAutonomyCuts

def code (b : Nat) : Except Issue (Option (Obligation Nat (Transfer Nat))) → Nat
  | .error .conditionEvidence => 100
  | .ok none => 0
  | .ok (some ⟨2,a,.perform ⟨.money 7,v⟩⟩) => if a = b then v else 101
  | _ => 102

def main : IO Unit := do
  for x in [:32] do
    for n in [0,1,5,15,17,20,25,30] do
      for m in [:4] do
        for r in [:3] do
          for f in [:3] do
            let c := {dataAt x with satisfies := fun _ _ _ =>
              if m == 1 then none else some (m == 3)}
            let g := if m == 0 then {price with relatedAgreements := [8]} else conditioned
            let a := code 0 (g.claim c (request price n) 15)
            let fs : Security.Installments Nat Nat :=
              ⟨102,0,2,1,f,[⟨10,f⟩],by simp, [⟨12,f/2⟩]⟩
            let state := match r with
              | 0 => RefundStatus.unresolved
              | 1 => .notPresentlyPayable
              | _ => .dueFrom 10
            let b := match branch x n state fs (7+f) with
              | .ok u => code 1 u
              | _ => 103
            IO.println s!"{x} {n} {m} {r} {f} {a} {b}"
  for a in [:8] do
    for b in [:8] do
      for c in [:8] do
        for d in [:8] do
          let z := BookAutonomy.check [entry 20 a,entry 21 b] [entry 20 c,entry 21 d]
          IO.println s!"{a} {b} {c} {d} {if z then 1 else 0}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
miss=pos=valid=0
for args in itertools.product(range(32),(0,1,5,15,17,20,25,30),range(4),range(3),range(3)):
    x,n,m,r,f=args
    v=min(max(25-x,0),n)
    a=0 if m==2 else 100 if m==1 and v else v
    actual=tuple(map(int,next(rows).split()))
    assert actual==args+(a,v),(args,actual,a,v)
    miss+=a==100
    pos+=0<a<100
for args in itertools.product(range(8),repeat=4):
    a,b,c,d=args
    ok=any(start<=a and start<=b and start>c and start>d for start in range(9))
    actual=tuple(map(int,next(rows).split()))
    assert actual==args+(int(ok),),(args,actual)
    valid+=ok
assert next(rows,None) is None
print('autonomycuts',9216,miss,pos,4096,valid)
PY
