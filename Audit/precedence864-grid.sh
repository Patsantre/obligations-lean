#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimOrder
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
      for t in [18,19,20] do
        let src := (file k z .basis none none).book
        let x : Doc := .single {piece "s" false z (z+k) 19 with
          coverage := .sum k {principal := BookClaimBook.main}}
        let y : Doc := .mutual "both" (piece "s" false (z+2*k) (z+4*k) t) (piece "right" true 0 k t)
        let veto : Doc := .single {offer true false with id := "veto"}
        let a := ("s","both")
        let b := ("both","s")
        let c := ("s","veto")
        let d := ("veto","both")
        let read := report src (day 20) (day 20) two
        for (u,v) in [(x,y),(y,x)] do
          for es in [[],[a],[b],[a,b],[c],[d],[c,d],[c,d,b],[a,a],[("s","s")],
            [("absent","both")],[("both","veto"),("veto","s")]] do
            let result := decideOrder read es [u,veto,v]
            match result with
            | .impossible => IO.println "impossible"
            | .agreed ans => IO.println (showResult ans)
            | .disputed => IO.println "disputed"

LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { tail "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
from pathlib import Path
from collections import Counter
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
c=Counter()
from itertools import permutations
a,b,c1,d=('s','both'),('both','s'),('s','veto'),('veto','both')
cases=[[],[a],[b],[a,b],[c1],[d],[c1,d],[c1,d,b],[a,a],[('s','s')],
       [('absent','both')],[('both','veto'),('veto','s')]]
for k in (1,3,97,2**64+1):
    for z,t,rev,edges in product((0,k,26*k),(18,19,20),range(2),cases):
        answers=set()
        for perm in permutations(('s','both','veto')):
            if all(x in perm and y in perm and perm.index(x)<perm.index(y) for x,y in edges):
                answers.add('time' if t==19 and perm.index('both')<perm.index('s') else f'{27*k-z}/0')
        expected='impossible' if not answers else 'disputed' if len(answers)>1 else next(iter(answers))
        got=next(rows)
        assert got==expected,(k,z,t,rev,edges,got,expected)
        c['ok' if '/' in got else got]+=1
assert next(rows,None) is None and c==dict(ok=456,time=48,disputed=72,impossible=288),c
print('precedence864',sum(c.values()),c['ok'],c['time'],c['disputed'],c['impossible'])
PY
