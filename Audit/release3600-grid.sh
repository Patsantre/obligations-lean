#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimReleaseGuard
open Obligations Obligations.Audit BookClaimSetoff BookOverdue BookClaimReleaseTerms
def options : List (Option Bool) := [none,some false,some true]
def main : IO Unit := do
  for k in [1,2,7,2^70+1] do
    for z in [0,k,29*k-1,29*k] do
      for s in [Timing.basis,.maturity] do
        for a in [AssignedSetoff.Reading.sarbash2016,.inclusive322,.plenum54] do
          for law in options do
            for pact in options do
              let x := BookClaimBook.file k z s law pact
              match BookClaimBook.post x a with
              | .error (.history (.factNeeded "n")) => IO.println "?"
              | .error _ => throw (IO.userError "unexpected posting failure")
              | .ok l =>
                let .ok rem := l.remaining BookClaimBook.main (day 20) | throw (IO.userError "balance")
                let .error (.factNeeded "conditional") :=
                    (BookClaimReleaseGuard.proposal none).apply l.book (day 20) (day 20)
                  | throw (IO.userError "missing rights")
                IO.println "rights?"
                for d in [true,false] do
                  for i in [false,true] do
                    let offer := offer d i
                    let .ok r := offer.apply l.book (day 20) (day 20)
                      | throw (IO.userError s!"apply {k} {z} {d} {i}")
                    let .ok left := r.book.remaining BookClaimBook.main (day 20) (day 20)
                      | throw (IO.userError "final balance")
                    let status := match r.status with
                      | .ineffective => 0
                      | .conditionFailed => 1
                      | .confirmed => 2
                      | .noOutstanding => 3
                      | _ => 4
                    unless r.book.records == l.book.records && r.book.releases == [.single offer] do
                      throw (IO.userError "history")
                    IO.println s!"{rem} {status} {left} {r.book.pacts.length} {r.effective == some (day 19)}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { tail "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
from pathlib import Path
from collections import Counter
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
c=Counter()
for k in (1,2,7,2**70+1):
    for z,s,a,law,pact in product((0,k,29*k-1,29*k),range(2),range(3),(None,False,True),(None,False,True)):
        if not (a==2 or (a==1 and s==0)) or law or pact: used=0
        elif law is None or pact is None:
            assert next(rows)=='?'
            c['unknown']+=1
            continue
        else: used=k
        assert next(rows)=='rights?'
        c['rights']+=1
        before=30*k-z-used
        for d,i in product((True,False),(False,True)):
            status=0 if not i else 1 if d else 2 if before else 3
            active=status==2
            want=f'{before} {status} {0 if active else before} {int(active)} {str(active).lower()}'
            got=next(rows)
            assert got==want,(k,z,s,a,law,pact,d,i,got,want)
            c[status]+=1
assert next(rows,None) is None and c['rights']==720 and [c[n] for n in ('unknown',0,1,2,3)]==[144,1440,720,708,12]
print('release3600 720 144 1440 720 708 12')
PY
