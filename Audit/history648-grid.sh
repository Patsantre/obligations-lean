#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimHistoryModel
open Obligations Obligations.Audit BookClaimSetoff
open BookOverdue (day)
def options : List (Option Bool) := [none,some false,some true]
def main : IO Unit := do
  for k in [1,11,97,1000003,2^64+1,10^50+7] do
    for z in [0,1,13*k,14*k+1,29*k-1,29*k] do
      for s in [Timing.basis,.maturity] do
        for law in options do
          for pact in options do
            let x := BookClaimBook.file k z s law pact
            let .ok l := BookClaimBook.post x .sarbash2016
              | throw (IO.userError "strict post")
            unless l.entries.isEmpty && BookClaimBookCheck.check k z 0 l do
              throw (IO.userError "calendar")
            let a := BookClaimBook.main
            let b := BookClaimBook.price
            let mut line := ""
            for (key,d,part) in [(a,11,Discharge.Extent.whole),(b,11,.whole),(a,12,.whole),
                (a,20,.whole),(a,20,.part ⟨0,30*k⟩),(a,20,.part ⟨30*k,290*k⟩),
                (b,20,.whole),(BookClaimBook.reverseKey,20,.whole)] do
              let .ok n := l.remaining key (day d) part | throw (IO.userError "balance")
              line := line ++ " " ++ toString n
            IO.println line
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys
from pathlib import Path
rows=iter(Path(sys.argv[1]).read_text().splitlines())
n=0
for k in (1,11,97,1000003,2**64+1,10**50+7):
    for z in (0,1,13*k,14*k+1,29*k-1,29*k):
        first=39*k*290//390
        second=39*k-first
        kept=260*k-(first-z)
        due=100*k-second
        assert kept+due<=351*k
        remaining=290*k-first-kept
        for _ in range(18):
            got=list(map(int,next(rows).split()))
            expected=[290*k-first,100*k-second,remaining,remaining,30*k-z,0,0,k]
            assert got==expected,(k,z,got,expected)
            n+=1
assert next(rows,None) is None and n==648
print('history648',n,'balances='+str(8*n))
PY
