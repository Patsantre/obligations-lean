#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimConcurrentTests
open Obligations Obligations.Audit BookClaimSetoff BookOverdue
open BookClaimConcurrentPost
def main : IO Unit := do
  for k in [1,2,3,4,5,97,2^64+1,10^50+7] do
    let zs := if k ≤ 5 then List.range (29*k+1) else [0,1,13*k,14*k+1,29*k-1,29*k]
    let ws := if k ≤ 5 then (List.range k).map Nat.succ else [1,k/2,k]
    for z in zs do
      for w in ws do
        for (s,a) in [(Timing.basis,AssignedSetoff.Reading.inclusive322),
            (.basis,.plenum54),(.maturity,.plenum54)] do
          let x := BookClaimBook.file k z s (some false) (some false)
          let request := {x with notice := {x.notice with limit := some w}}
          let .ok l := BookClaimBook.post request a | throw (IO.userError "post")
          unless l.book.records == records k z w && l.entries == BookClaimBookCheck.entries z w &&
              l.asOf == day 20 do throw (IO.userError s!"records {k} {z} {w}")
          let key := BookClaimBook.main
          let .ok none := Forgiveness.fullPayment l.book key (day 20) (day 20)
            | throw (IO.userError "payment")
          let .ok (some t) := Forgiveness.fullPayment l.book BookClaimBook.price (day 20) (day 20)
            | throw (IO.userError "sale")
          unless t == day 12 do throw (IO.userError "date")
          let mut row := toString (l.applied "n")
          for q in [key,BookClaimBook.price,BookClaimBook.reverseKey] do
            let .ok rem := l.remaining q (day 20) | throw (IO.userError "remaining")
            row := row ++ " " ++ toString rem
          for extent in [Discharge.Extent.whole,.part ⟨0,30*k⟩,.part ⟨30*k,290*k⟩,
              .part ⟨z,z+w⟩,.part ⟨z-1,59*k-z+1⟩] do
            let .ok xs := l.book.performanceCredits key extent (day 20) (day 20)
              | throw (IO.userError "credits")
            let .ok before := x.book.performanceCredits key extent (day 20) (day 20)
              | throw (IO.userError "original credits")
            unless xs == before do throw (IO.userError "cash changed")
            for d in [11,12] do
              let amt := (xs.filter (·.when == day d)).foldl (fun n e => n+e.amount) 0
              row := row ++ " " ++ toString amt
          IO.println row
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys
from pathlib import Path
rows=iter(Path(sys.argv[1]).read_text().splitlines())
n=closed=partial=0
for k in (1,2,3,4,5,97,2**64+1,10**50+7):
    zs=range(29*k+1) if k<=5 else (0,1,13*k,14*k+1,29*k-1,29*k)
    ws=range(1,k+1) if k<=5 else (1,k//2,k)
    for z in zs:
        for w in ws:
            expected=[w,30*k-z-w,0,k-w]
            for lo,hi in ((0,290*k),(0,30*k),(30*k,290*k),(z,z+w),(max(0,z-1),59*k-z+1)):
                def overlap(l,h):
                    return max(0,min(hi,h)-max(lo,l))
                expected.extend((overlap(0,z)+overlap(30*k,59*k-z),overlap(59*k-z,290*k)))
            for profile in range(3):
                got=list(map(int,next(rows).split()))
                assert got==expected,(k,z,w,profile,got,expected)
                n+=1
                closed+=got[1]==0
                partial+=w<k
assert next(rows,None) is None and n==4992 and closed==24
print('concurrent4992',n,'closed='+str(closed),'partial='+str(partial))
PY
