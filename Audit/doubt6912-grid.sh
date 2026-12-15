#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookDoubtAuthor
open Obligations Obligations.Audit Obligations.Audit.BookDoubt
open IndependentGuarantee IndependentGuarantee.GuaranteeResponse
open BookAnnex (Ground Cause reason)
def causes : List Cause := [.demand,.document,.other,.unknown]
def obs : List (Option Surety.Moment) :=
  [none,some ⟨12,2⟩,early,some start,late,some ⟨16,1⟩]
def status (x : Option Surety.Moment) (p : Option Bool) :=
  match route x p start with
  | .ok (some (.suspended _ _)) => "held"
  | .ok (some (.ordinary (.underReview _))) => "ordinary"
  | .ok (some (.unresolvedHold _)) => "open"
  | _ => "unexpected"
def bits := [false,true]
def main : IO Unit := do
  for known in obs do
   for proof in [none,some false,some true] do
    let action := status known proof
    for first in bits do
     for second in bits do
      let service := match delivered first second with
        | .ok [(t,_),(u,_)] => s!"{t.isSome} {u.isSome}"
        | _ => "unexpected"
      for copySent in bits do
       let left := match outstanding copySent with
         | .ok (false,[]) => "done"
         | .ok (false,[.copyAnnex 0 0]) => "copy"
         | _ => "unexpected"
       for g in [Ground.demand,.document,.both] do
        for a in causes do
         for b in causes do
          let value := BookAnnex.compute g (some (BookExpenseLink.split 15)) 3 7 (reason a) (reason b)
          let result := match value with
            | .ok (_,_,u,v) => s!"{u} {v}"
            | .error .lossCause => "gap"
            | _ => "unexpected"
          IO.println s!"{action} {service} {left} {result}"

LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys

from collections import Counter
lines=open(sys.argv[1]).read().splitlines()
assert len(lines)==6912,len(lines)
out=Counter()
times=[None,(12,2),(13,1),(13,2),(13,3),(16,1)]
for line,(time,p,f,s,copy,g,a,b) in zip(lines,product(times,[None,False,True],range(2),range(2),range(2),range(3),range(4),range(4))):
    if p is False or (time and time>(13,2)): action='ordinary'
    elif p and time:action='held'
    else:action='open'
    out[action]+=1
    service=f"{str(bool(f)).lower()} {str(bool(s)).lower()}"
    left='done' if copy else 'copy'
    if 3 in (a,b): result='gap'
    else:
        counted=lambda c: c!=2 and (g==2 or g==c)
        result=f"{15+3*counted(a)} {35+7*counted(b)}"
    assert line==f"{action} {service} {left} {result}",(line,time,p,f,s,copy,g,a,b)
print("doubt6912",len(lines),dict(out))
PY
