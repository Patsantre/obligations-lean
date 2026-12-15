#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPauseCutsComplete
open Obligations Obligations.Audit IndependentGuarantee GuaranteeResponse BookPauseCuts BookReviewCuts

def options : List (Option Bool) := [none,some false,some true]
def flags {α : Type} : Except GuaranteeResponse.Issue α → Nat
  | .ok _ => 1
  | .error .beforeReceipt => 0
  | _ => 9

def main : IO Unit := do
  for n in [:8] do
    for a in [:5] do
      for b in [:5] do
        for c in [:5] do
          for d in [:5] do
            let xs : List BookBeneficiary.Point := [⟨a,b⟩,⟨c,d⟩]
            let ok := valid n xs && BookBeneficiary.check (origin xs)
            let left := low n xs
            let right := high n xs
            for loss in [:9] do
              let h := ok && decide (left ≤ loss ∧ loss ≤ right)
              IO.println s!"{n} {a} {b} {c} {d} {loss} {h.toNat}"
  for n in [:19] do
    for xs in [records,conflict,⟨17,8⟩::records] do
      for loss in [:19] do
        IO.println s!"{n} {loss} {(audit n xs loss).toNat}"
  for d in [30,31,32,33] do
    for i in [:7] do
      let p := proceeding ⟨d,i⟩ (some true) 7
      let raw := holdNotices normal p later
      let v := match raw with
        | .ok [u,w] => if u.duty.creditor == 3 && w.duty.creditor == 1 then 1 else 9
        | _ => flags raw
      IO.println s!"{d} {i} {v} {flags (checked normal p later)}"
  for proof in options do
    for who in [:4] do
      for cause in options do
        for n in [0,4] do
          let c := match cost (proceeding now proof 7) who cause n with
            | .ok [] => 0
            | .ok [⟨2,z,.perform ⟨.money 7,m⟩⟩] => if who == z then m else 99
            | .error .causalLink => 1
            | .error .holdUnresolved => 2
            | _ => 99
          IO.println s!"{who} {n} {c}"
  for proof in options do
    for days in [0,1,7,8] do
      for d in [33,34,35,40,41,42] do
        IO.println s!"{days} {d} {code (result normal (proceeding now proof days) ⟨d,3⟩)}"
  for who in [0,3] do
    for d in [34:43] do
      let v := match notices late (answer who d) later with
        | .ok [t] => if t.timeliness later none == Examination.Promptness.timely then 1 else 0
        | _ => 99
      IO.println s!"{who} {d} {v}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head -10 "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys,itertools
rows=iter(open(sys.argv[1]))
count=valid=full=premature=0
def test(*args):
    global count
    v=tuple(map(int,next(rows).split()))
    assert args==v,(args,v,count)
    count+=1
for n in range(8):
    paths=[tuple(itertools.accumulate(bits,initial=0)) for bits in itertools.product((0,1),repeat=n)]
    for a,b,c,d in itertools.product(range(5),repeat=4):
        possible={p[-1] for p in paths if a<=n and c<=n and p[a]==b and p[c]==d}
        for loss in range(9):
            test(n,a,b,c,d,loss,int(loss in possible))
            valid+=loss in possible
for n in range(19):
    for points in [[(5,2),(12,6)],[(8,3),(10,6)],[(5,2),(12,6),(17,8)]]:
        values={0}
        for j in range(n+1):
            if j:values|={v+1 for v in values}
            for x,y in points:
                if j==x: values&={y}
        if n>17 or any(x>n for x,y in points):values=set()
        for loss in range(19):
            test(n,loss,int(loss in values))
            full+=loss in values
for d,i in itertools.product(range(30,34),range(7)):
    raw=(d,i)>=(30,4)
    ready=(d,i)>=(31,1)
    test(d,i,int(raw),int(ready))
    premature+=raw and not ready
opts=[None,False,True]
for proof,who,cause,n in itertools.product(opts,range(4),opts,(0,4)):
    v=0
    if who in (1,3) and n and cause is not False:
        if proof is None:v=2
        elif not proof:v=1 if cause is None else n
    test(who,n,v)
for proof,days,d in itertools.product(opts,(0,1,7,8),(33,34,35,40,41,42)):
    v=2
    if days and proof is not False:
        if d<=33+min(days,7):v=5 if proof is None or days>7 else 3
        elif proof and days<=7:v=117
        elif d<=37:v=6
    test(days,d,v)
for who,d in itertools.product((0,3),range(34,43)):
    test(who,d,int(who==3 and d<=37))
assert next(rows,None) is None and count==46273
print('pausecuts',count,valid,full,premature)
PY
