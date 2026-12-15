#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimExposure
open Obligations Obligations.Audit Obligations.Audit.BookClaimCause
open IndependentGuarantee.BeneficiaryLiability
def main : IO Unit := do
  for r in [Reading.recorded,Reading.noCallIfPaid] do
    for closed in [false,true] do
      for x in [0,7] do
        for p in List.range 452 do
          let s := if p == 451 then none else some (BookBeneficiary.assigned (loss r closed) p)
          match evaluate (anyway r closed) s x with
          | .error .attribution => IO.println "gap"
          | .ok (a,some cap,b,q) => IO.println s!"{a.bank} {a.principal} {a.surety} {cap} {b} {q}"
          | _ => throw (IO.userError "unexpected finding")
  for a in [0,50,400,500] do
    for n in [0,50,290,400,500] do
      for p in [0,50,290,400,450,500] do
        for c in [0,50,290,400,420,450,500] do
          IO.println s!"{BookClaimSecurity.price a n} {BookClaimSecurity.recovery a n p c}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
import sys
from itertools import product
from pathlib import Path
data=iter(Path(sys.argv[1]).read_text().splitlines())
ok=gap=forced=0
for alt,closed,x in product(range(2),range(2),(0,7)):
    loss=450 if alt and closed else 50
    possible={p:loss-p for p in range(421) if 0<=loss-p<=30}
    for p in range(452):
        actual=next(data)
        if p==451 and len(possible)==1:
            p=next(iter(possible))
            forced+=1
        if p in possible:
            b=possible[p]
            expect=f'{b} {p} 0 30 {b} {p+x}'
            ok+=1
        else:
            expect='gap'
            gap+=1
        assert actual==expect,(alt,closed,x,p,expect,actual)
count=0
for a,n,p,c in product((0,50,400,500),(0,50,290,400,500),(0,50,290,400,450,500),(0,50,290,400,420,450,500)):
    due=min(a,n)
    proper=min(due,p)
    covered=proper+min(p-proper,max(c-proper,0))
    assert next(data)==f'{due} {covered}',(a,n,p,c)
    count+=1
assert next(data,None) is None
assert (ok,gap,forced,count)==(190,3426,2,840)
print('cause4456',ok+gap+count,'accepted',ok,'attribution',gap,'automatic',forced,'accounts',count)
PY
