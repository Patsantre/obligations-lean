#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimCreditsModel
open Obligations Obligations.Audit BookClaimSetoff BookOverdue
def main : IO Unit := do
  for k in [1,3,97,2^64+1,10^50+7] do
    for z in [0,1,13*k,14*k+1,29*k-1,29*k] do
      for s in [Timing.basis,.maturity] do
        for a in [AssignedSetoff.Reading.sarbash2016,.inclusive322,.plenum54] do
          let x := BookClaimBook.file k z s (some false) (some false)
          let .ok l := BookClaimBook.post x a | throw (IO.userError "post")
          let key := BookClaimBook.main
          let .ok none := Forgiveness.fullPayment l.book key (day 20) (day 20)
            | throw (IO.userError "unexpected full payment")
          let .ok (some t) := Forgiveness.fullPayment l.book BookClaimBook.price (day 20) (day 20)
            | throw (IO.userError "sale not paid")
          unless t == day 12 do throw (IO.userError "payment date")
          let .ok left := l.remaining key (day 20) | throw (IO.userError "balance")
          IO.println s!"{l.applied "n"} {left}"
          let points := [0,1,z,z+k,30*k-1,30*k,59*k-z,59*k,100*k,290*k-1,290*k].toArray
          for i in [:points.size] do
            for j in [i:points.size] do
              let lo := min points[i]! points[j]!
              let hi := max points[i]! points[j]!
              let .ok xs := l.book.performanceCredits key (.part ⟨lo,hi⟩) (day 20) (day 20)
                | throw (IO.userError "credit")
              let mut line := ""
              for e in xs do
                unless e.when == day 11 || e.when == day 12 do throw (IO.userError "time")
                line := line ++ s!" {e.when.day} {e.amount}"
              IO.println line
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys
from pathlib import Path
from itertools import combinations_with_replacement,product
rows=iter(Path(sys.argv[1]).read_text().splitlines())
n=closed=0
for k in (1,3,97,2**64+1,10**50+7):
    for z in (0,1,13*k,14*k+1,29*k-1,29*k):
        for s,a in product(range(2),range(3)):
            used=k if a==2 or (a==1 and not s) else 0
            left=30*k-z-used
            assert next(rows)==f'{used} {left}'
            closed+=left==0
            for x,y in combinations_with_replacement((0,1,z,z+k,30*k-1,30*k,59*k-z,59*k,100*k,290*k-1,290*k),2):
                lo,hi=sorted((x,y))
                def overlap(l,h):
                    return max(0,min(hi,h)-max(lo,l))
                first=overlap(0,z)+overlap(30*k,59*k-z)
                second=overlap(59*k-z,290*k)
                expected=([11,first] if first else [])+([12,second] if second else [])
                got=list(map(int,next(rows).split()))
                assert got==expected,(k,z,s,a,lo,hi,got,expected)
                n+=1
assert next(rows,None) is None and n==11880 and closed==15
print('credits11880',n,'cases=180 closed=15 full=0')
PY
