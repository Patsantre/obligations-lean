#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimRevision
open Obligations.Audit BookClaimRevision BookClaimRevisedCosts BookClaimRevisedEvidence
open BookSameData (bill)
def main : IO Unit := do
  for u in List.range 35 do
    for v in List.range 429 do
      match recover u v with
      | none => IO.println "-"
      | some (n,p) =>
        let s := BookBeneficiary.assigned (450-n) p
        unless BookShareHistory.check 450
          (BookClaimCausation.add n p :: BookShareHistory.entries BookEditionsTests.points) do
          throw (IO.userError "history")
        unless BookBankGap.passes (BookClaimRevisedBank.account n) (s.bank : Int) do
          throw (IO.userError "bank")
        match assessAt n bill.g s bill.x bill.y bill.a bill.b with
        | .ok (out,some 30,b,q) =>
          unless out == s && b == u && q == v do throw (IO.userError "amount")
          IO.println s!"{n} {p}"
        | _ => throw (IO.userError "award")
  for n in List.range 451 do
    for m in [0,385,400,415,450,n] do
      match BookFinding.actual (reports bill n ++ reports bill m) BookBankGap.actual.cut with
      | .ok a => if a.payableAnyway == some n then IO.println "ok" else throw (IO.userError "value")
      | .error .conflictingEvidence => IO.println "conflict"
      | _ => throw (IO.userError "evidence")
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys
from itertools import product
from pathlib import Path
data=iter(Path(sys.argv[1]).read_text().splitlines())
allowed={}
def compatible(x,y):
    loss,paid,p=x
    loss2,paid2,q=y
    return p<=q+max(0,loss-loss2)+max(0,paid-paid2)
for loss in range(451):
    for b in range(31):
        p=loss-b
        if not 0<=p<=420:continue
        rows=[(50,410,25),(50,420,35),(loss,420,p)]
        if all(compatible(x,y) for x,y in product(rows,repeat=2)):
            key=b+3,p+7
            assert key not in allowed
            allowed[key]=f'{450-loss} {p}'
for u,v in product(range(35),range(429)):
    hit=next(data)
    assert hit==allowed.get((u,v),'-'),(u,v,hit)
conflicts=0
for n in range(451):
    for m in [0,385,400,415,450,n]:
        assert next(data)==('conflict' if n!=m else 'ok')
        conflicts+=int(n!=m)
assert next(data,None) is None
assert len(allowed)==6751 and conflicts==2250
print('revision17721',35*429+451*6,'found',len(allowed),'excluded',35*429-len(allowed),'conflict',conflicts,'agree',451*6-conflicts)
PY
