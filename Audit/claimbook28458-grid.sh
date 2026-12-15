#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimBookCheck
open Obligations Obligations.Audit BookClaimSetoff
open BookClaimMixed BookClaimScale BookClaimMixedRun
open BookClaimCessionTests (buyer msg)
def options : List (Option Bool) := [none,some false,some true]
def main : IO Unit := do
  for s in [Timing.basis,.maturity] do
    for law in options do
      for pact in options do
        for r in [AssignedSetoff.Reading.sarbash2016,.inclusive322,.plenum54] do
          let amount := (posted s law pact r).toOption
          for k in [1,2,3,5,7] do
            for z in [:29*k+1] do
              let b := scale k BookClaimMixedTests.b
              let rows := [BookClaimMixedTests.r,BookClaimSetoffCase.u].map (magnify k)
              match solve buyer msg b (k*30) rows z with
              | .error _ => throw (IO.userError "payment failed")
              | .ok m =>
                let t := BookClaimChannels.finish (cut b (k*30) z m.xs) m.us m.ys
                unless t.held.first == 0 && t.held.second == 0 do throw (IO.userError "old creditor")
                let x := BookClaimBook.file k z s law pact
                match BookClaimBook.post x r,amount with
                | .error (.history (.factNeeded "n")),none => IO.println "?"
                | .ok l,some q =>
                  let used := l.applied "n"
                  unless used == k*q && BookClaimBookCheck.check k z used l do
                    throw (IO.userError s!"book {k} {z} {used}")
                  let some rem := (l.remaining BookClaimBook.main (BookOverdue.day 20)).toOption
                    | throw (IO.userError "balance")
                  unless rem == t.acquired-used do throw (IO.userError "journal")
                  IO.println s!"{used} {rem}"
                | _,_ => throw (IO.userError "unexpected result")
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
from pathlib import Path
from collections import Counter
import sys
data=iter(Path(sys.argv[1]).read_text().splitlines())
counts=Counter()
for s,law,pact,r in product(range(2),(None,False,True),(None,False,True),range(3)):
    timing=(r==2 or (r==1 and s==0))
    for k in (1,2,3,5,7):
        for z in range(29*k+1):
            old1=260*k-(29*k-z)
            old2=90*k
            assert old1+old2<=351*k
            if not timing or law or pact:used=0
            elif law is None or pact is None:used=None
            else:used=k
            if used is None:
                expected='?'
                counts['unknown']+=1
            else:
                balance=30*k-z-used
                assert balance>=0
                expected=f'{used} {balance}'
                counts['paid' if balance==0 else 'open']+=1
            got=next(data)
            assert got==expected,(s,law,pact,r,k,z,expected,got)
assert next(data,None) is None
print('claimbook28458',sum(counts.values()),*(f'{k}={counts[k]}' for k in ('paid','open','unknown')))
PY
