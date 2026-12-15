#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimMutualTests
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
        for mode in [:7] do
          let src := (file k z .basis none none).book
          let id := if mode == 2 then "both" else "s"
          let lone := if mode == 3 then piece id false (z+k) (z+3*k) 19
            else piece id false z (z+k) 19
          let x : Doc := .single (if mode == 4 then
            {lone with coverage := .sum k {principal := BookClaimBook.main}} else lone)
          let a := piece (if mode == 1 then "s" else "left") false (z+2*k) (z+4*k) t
          let r := piece "right" true 0 k t
          let y : Doc := .mutual "both" a (if mode == 5 then
            {r with formation := .signed (day t) (.decided false (day 0))}
            else if mode == 6 then {r with thirdPartyRightsIntact := .decided false (day 0)} else r)
          let veto : Doc := .single {offer true false with id := "veto"}
          for (u,v) in [(x,y),(y,x)] do
            let raw := report src (day 20) (day 20) two [u,v]
            let reviewed := check src (day 20) (day 20) two [u,v]
            let triple := check src (day 20) (day 20) two [u,v,veto]
            unless reviewed == triple do throw (IO.userError s!"third {mode}")
            for d in [17,19,20] do
              let .ok first := submit u (src.throughDate (day d)) (day d) (day 20)
                | throw (IO.userError "first")
              let .ok back := submit u (refresh src first.book (day 17)) (day 17) (day 20)
                | throw (IO.userError "past")
              unless back.book.pacts == [] && back.book.records == src.records do
                throw (IO.userError "history")
              let later := report (refresh src back.book (day 20)) (day 20) (day 20) two [v]
              unless later == raw do throw (IO.userError "moving cut")
              IO.println s!"{showResult raw} {reviewed.map showResult |>.getD "open"}"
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
    for z,t,mode,rev,d in product((0,k,26*k),(18,19,20),range(7),range(2),(17,19,20)):
        due=30*k-z
        if mode==2: raw=checked='id'
        elif mode==3 and t==19: raw=checked='time'
        elif mode==4 and t==19:
            raw='time' if rev else f'{due-3*k}/0'
            checked='open'
        elif mode>=5: raw=checked=f'{due-k}/{k}'
        else: raw=checked=f'{due-3*k}/0'
        got=next(rows)
        assert got==f'{raw} {checked}',(k,z,t,mode,rev,d,got,raw,checked)
        c[checked if '/' not in checked else 'ok']+=1
assert next(rows,None) is None and c==dict(ok=1152,id=216,time=72,open=72),c
print('mutual1512',sum(c.values()),c['ok'],c['id'],c['time'],c['open'])
PY
