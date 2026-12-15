#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimOrderJoint
open Obligations.Audit.BookClaimOrder
open Obligations Obligations.Audit BookClaimBook BookClaimMutualTie BookClaimMutualReview
open BookClaimMutualTimeline BookClaimMutualSubmit BookOverdue BookClaimReplay BookClaimReleaseTerms

def showResult : Answer → String
  | .balances [x,y] => s!"{x}/{y}"
  | .failed .chronology => "time"
  | .failed (.conflictingEntry "both") => "id"
  | _ => "unexpected"

def main : IO Unit := do
  for k in [1,3,97,2^64+1] do
    for z in [0,k,26*k] do
      let src := (file k z .basis none none).book
      let x : Doc := .single {piece "s" false z (z+k) 19 with
        coverage := .sum k {principal := BookClaimBook.main}}
      let y : Doc := .mutual "both" (piece "left" false (z+2*k) (z+4*k) 19) (piece "right" true 0 k 19)
      let read := report src (day 20) (day 20) two
      for (u,v) in [(x,y),(y,x)] do
        let calculate := fun es => decideOrder read es [u,v]
        unless check src (day 20) (day 20) two [u,v] == none &&
            calculate [] == .disputed &&
            calculate [("both","s"),("s","both")] == .impossible do
          throw (IO.userError "classification")
        let .agreed forward := calculate [("s","both")] | throw (IO.userError "forward")
        let .agreed backward := calculate [("both","s")] | throw (IO.userError "backward")
        for d in [17,19,20] do
          let .ok first := submit u (src.throughDate (day d)) (day d) (day 20)
            | throw (IO.userError "first")
          let .ok back := submit u (refresh src first.book (day 17)) (day 17) (day 20)
            | throw (IO.userError "past")
          let later := report (refresh src back.book (day 20)) (day 20) (day 20) two [v]
          IO.println s!"{showResult later} {showResult forward} {showResult backward}"

LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { tail "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
from pathlib import Path
from collections import Counter
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
c=Counter()
for k in (1,3,97,2**64+1):
    for z,rev,d in product((0,k,26*k),range(2),(17,19,20)):
        amount=f'{27*k-z}/0'
        expected='time' if rev else amount
        got=next(rows)
        assert got==f'{expected} {amount} time',(k,z,rev,d,got)
        c[rev]+=1
assert next(rows,None) is None and c=={0:36,1:36}
print('priority72',sum(c.values()),c[0],c[1])
PY
