#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimSelectionTests
open Obligations Obligations.Audit BookClaimSetoff BookOverdue
def options : List (Option Bool) := [none,some false,some true]
def main : IO Unit := do
  for k in [4,5,17,97,2^64+1,10^50+7] do
    for z in [0,1,13*k,29*k-1,29*k] do
      for w in [1,k-1,k,k+1] do
        for s in [Timing.basis,.maturity] do
          for law in options do
            for pact in options do
              for a in [AssignedSetoff.Reading.sarbash2016,.inclusive322,.plenum54] do
                let x := BookClaimBook.file k z s law pact
                let request := {x with notice := {x.notice with limit := some w}}
                match BookClaimBook.post request a with
                | .error (.history (.factNeeded "n")) => IO.println "?"
                | .error _ => throw (IO.userError "unexpected error")
                | .ok l =>
                  let used := l.applied "n"
                  unless BookClaimBookCheck.check k z used l do throw (IO.userError "check")
                  let .ok rem := l.remaining BookClaimBook.main (day 20)
                    | throw (IO.userError "balance")
                  IO.println s!"{used} {rem}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
from pathlib import Path
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
n=unknown=positive=closed=0
for k in (4,5,17,97,2**64+1,10**50+7):
    for z,w,s,law,pact,a in product((0,1,13*k,29*k-1,29*k),(1,k-1,k,k+1),range(2),(None,False,True),(None,False,True),range(3)):
        if not (a==2 or (a==1 and s==0)) or law or pact:
            used=0
        elif law is None or pact is None:
            used=None
        else:
            used=min(k,w)
        expected='?' if used is None else f'{used} {30*k-z-used}'
        got=next(rows)
        assert got==expected,(k,z,w,s,law,pact,a,got,expected)
        n+=1
        unknown+=used is None
        positive+=bool(used)
        closed+=got.endswith(' 0')
assert next(rows,None) is None and (n,unknown,positive,closed)==(6480,1080,360,36)
print('selection6480',n,unknown,positive,closed)
PY
