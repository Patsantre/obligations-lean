#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRepriceTests
open Obligations.Audit BookReprice
def main : IO Unit := do
  for k in [0,1,200,400,500,1000] do
    for ok in [false,true] do
      let e : Edit := ⟨1400+k,ok,by omega⟩
      for a in [0,1399,1400,1401,1599,1600,1900,2100] do
        for d in ([2,3,4,5,6] : List Nat) do
          if h : 1 ≤ d ∧ d ≤ 6 then
            for b in [0,200,400,500,700,1400,1800,2100] do
              let xs : List Notice := [⟨1,a,by decide⟩,⟨d,b,h⟩]
              let raw := BookLife.cap (BookLife.result (facts e) (journal xs))
              let prior := BookLife.cap (BookLife.result (facts e) (journal (xs.map qualify)))
              let lo := BookAfterCut.lo (signature (some e) (journal xs))
              let q : List Request := [(some e,journal xs,raw.getD 9999)]
              let st := checkStrict .registered (some 16) none .common q
              let net := checkStaged .registered (some 16) none q
              IO.println s!"{raw.getD 9999} {prior.getD 9999} {lo} {st} {net}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from pathlib import Path
from itertools import product
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
counts=[0,0,0]
for k,ok,a,d,b in product([0,1,200,400,500,1000],[False,True],
                          [0,1399,1400,1401,1599,1600,1900,2100],range(2,7),
                          [0,200,400,500,700,1400,1800,2100]):
    face=1400+k if ok else min(1400+k,2100)
    left=set(range(1400,face))
    paid=sum(n for t,n in [(1,100),(2,1000),(5,300)] if t<d)
    first=set(range(a))
    later=set(range(paid,paid+b))
    raw=min(500,len(left & (first|later)))
    prior=min(500,len(left & later))
    high=min(500,k,b,min(face,2100)-paid)
    fits=raw<=high
    want=[str(raw),str(prior),str(prior),str(fits).lower(),str(fits).lower()]
    got=next(rows).split()
    assert got==want,(k,ok,a,d,b,got,want)
    counts[0 if raw==prior else 1 if fits else 2]+=1
assert next(rows,None) is None and sum(counts)==3840 and min(counts)>0
print("firstday3840",*counts)
PY
