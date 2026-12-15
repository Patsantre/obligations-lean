#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookStartTests
open Obligations.Audit.BookStart

def code : State → Nat
 | .waiting => 0
 | .claimMain => 1
 | .replacing => 2
 | .discharged => 3

def main : IO Unit := do
  for a in [:7] do
    for b in [:7] do
      for c in [:7] do
        for d in [:7] do
          if valid : a ≤ b ∧ c ≤ d ∧ a ≤ d then
            let e : Evidence := ⟨0,3,⟨a,b,valid.1⟩,⟨c,d,valid.2.1⟩,Nat.zero_le _,Nat.zero_le _,valid.2.2⟩
            for day in [4,5,6,7] do
              for r in [Policy.byDeadline,.lateAllowed] do
                let l := code (state (earliest e) r day)
                let u := code (state (latest e) r day)
                IO.println (if l = u then l else 9)
  for b in [:9] do
    for k in [:10] do
      if h : b ≤ k then
        let t := atDates ⟨0,3,⟨0,0,by decide⟩,⟨0,0,by decide⟩,by decide,by decide,by decide⟩ b k (Nat.zero_le _) h
        for n in [:11] do
          for r in [Policy.byDeadline,.lateAllowed] do
            IO.println (code (state t r n))
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/results" || { head "$tmp/results"; exit 1; }
python3 - "$tmp/results" <<'PY'
from itertools import product
from pathlib import Path
import sys
results=iter(Path(sys.argv[1]).read_text().splitlines())
cases=gaps=dates=0
def simulate(b,k,n,late):
    result=0
    for day in range(n+1):
        if day==4 and result==0:
            result=1
        if day==b and (result==0 or late):
            result=2
        if day==k and result==2:
            result=3
    return result
for a,b,c,d in product(range(7),repeat=4):
    if not (a<=b and c<=d and a<=d):
        continue
    for n,r in product(range(4,8),range(2)):
        possible={simulate(i,j,n,r) for i in range(a,b+1) for j in range(c,d+1) if i<=j}
        expected=next(iter(possible)) if len(possible)==1 else 9
        got=int(next(results))
        assert got==expected,(a,b,c,d,n,r,expected,got)
        cases+=1
        gaps+=expected==9
for b,k,n,r in product(range(9),range(10),range(11),range(2)):
    if b<=k:
        got=int(next(results))
        assert got==simulate(b,k,n,r),(b,k,n,r,got)
        dates+=1
assert next(results,None) is None
print('intervals',cases,'ambiguous',gaps,'dates',dates)
PY
