#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRepriceCheck
open Obligations.Audit BookReprice BookFill.ChargeTests
def note (d n : Nat) := {suit with atTime := ⟨d,0⟩, principalClaimed := n}
def versions : List Version := none ::
  ([0,1,199,200,399,400,499,500,700,701,1000,2^70] : List Nat).bind fun k =>
    [false,true].map fun c => some ⟨1400+k,c,by omega⟩
def main : IO Unit := do
  let journals := [[],[note 3 700],[note 6 700],[note 7 700],[note 8 700],[note 3 299],
    [note 2 1800],[note 3 700,note 6 100],[note 3 700,note 7 700],[note 3 700,note 3 700]]
  for i in versions do
    for xs in journals do
      let k := signature i xs
      let ans := BookLife.cap (BookLife.result (details i) xs)
      IO.print s!"{k.collectible} {k.lower} {k.upper} {k.concurrent} {ans.getD 9999}"
      for n in [0,1,199,200,399,400,499,500] do
        let q : List Request := [(none,[suit],400),(i,xs,n)]
        for b in [checkStrict .registered (some 16) none .common q,
                  checkStrict .registered (some 16) none .ordered q,
                  checkStaged .registered (some 16) none q] do
          IO.print (if b then " 1" else " 0")
      IO.println ""
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from pathlib import Path
from itertools import product
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
versions=[(2100,True)]+list(product([1400+x for x in (0,1,199,200,399,400,499,500,700,701,1000,2**70)],(False,True)))
journals=[[],[(3,700)],[(6,700)],[(7,700)],[(8,700)],[(3,299)],[(2,1800)],
          [(3,700),(6,100)],[(3,700),(7,700)],[(3,700),(3,700)]]
ref=(500,400,700,0)
counts=[0,0,0]
total=0
for (face,yes),xs in product(versions,journals):
    covered=face if yes else min(face,2100)
    limit=min(500,covered-1400)
    lo=hi=extra=0
    firm=set()
    possible=set()
    for d,n in xs:
        if d>7:continue
        paid=sum(v for day,v in [(1,100),(2,1000),(5,300)] if day<d)
        admitted=min(n,(min(covered,2100) if d<=6 else covered)-paid)
        units=set(range(max(paid,1400),min(paid+n,covered)))
        possible.update(units)
        if d==7:extra+=admitted
        else:
            firm.update(units)
            lo=max(lo,admitted-(1400-paid))
            hi+=admitted
    answer=min(500,len(firm)) if min(500,len(firm))==min(500,len(possible)) else 9999
    key=(limit,lo,hi,extra)
    expected=[*key,answer]
    for n in [0,1,199,200,399,400,499,500]:
        staged=n==answer and n<=min(limit,hi+extra)
        strict=staged and min(lo,limit)<=n and (key!=ref or n==400)
        ordered=strict and (not all(x<=y for x,y in zip(key,ref)) or n<=400) and (not all(x<=y for x,y in zip(ref,key)) or n>=400)
        for i,v in enumerate([strict,ordered,staged]):
            counts[i]+=int(v)
            expected.append(int(v))
        total+=1
    got=list(map(int,next(rows).split()))
    assert got==expected,(face,yes,xs,got,expected)
assert next(rows,None) is None and total==2000
print("reprice2000",total,*counts)
PY
