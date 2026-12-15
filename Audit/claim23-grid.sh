#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPriorityClaimTests
open Obligations.SolidaryCreditors
open Obligations.Audit.BookPriorityClaim

def notices : List (Demand 2) :=
  [⟨1,.received 3,true⟩,⟨0,.received 1,true⟩,⟨1,.deemedDelivered 1,true⟩,
   ⟨0,.received 2,true⟩,⟨1,.received 2,true⟩,⟨0,.received 3,true⟩,
   ⟨0,.undelivered,true⟩,⟨1,.received 1,false⟩]

def code : Direction 2 → Nat
  | .free => 0
  | .one i => i.val+1
  | .competing => 3

def route (v : Nat) : Direction 2 :=
  match v % 4 with
  | 0 => .free
  | 1 => .one 0
  | 2 => .one 1
  | _ => .competing

def main : IO Unit := do
  for a in [1,2,4] do
    for b in [1,2,4] do
      let t : Terms 2 := ⟨1,fun i => if i = 0 then a else b⟩
      for m in [:64] do
        let ds := (notices.zip (List.range 8)).filterMap fun p =>
          if p.2 >= 6 || (m / 2^p.2) % 2 == 1 then some p.1 else none
        IO.println s!"{code (direction t ds 3)} {code (firstRoute t ds 3)}"
        for x in [:64] do
          let obs := (List.range 3).map fun i => Observation.mk (i+1) (route (x / 4^i))
          IO.println (if feasible t ds obs then 1 else 0)
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
possible=diff=total=0
for dates in product((1,2,4),repeat=2):
    schedules=[]
    for mask in range(64):
        ds=[(j,k) for i,(j,k) in enumerate([(1,3),(0,1),(1,1),(0,2),(1,2),(0,3)])
            if mask>>i&1 and dates[j]<=k]
        route=lambda day:sum(1<<j for j in {p for p,k in ds if k<=day})
        first=route(min((k for _,k in ds),default=3))
        assert tuple(map(int,next(results).split()))==(route(3),first)
        diff+=first!=route(3)
        schedules.append(sum(route(i+1)*4**i for i in range(3)))
        allowed={schedules[u] for u in range(mask+1) if u&mask==u}
        for pattern in range(64):
            assert int(next(results))==(pattern in allowed),(dates,mask,pattern)
            total+=1
            possible+=pattern in allowed
assert next(results,None) is None
print('schedules',len(schedules)*9,'divergences',diff,'reports',total,'possible',possible,'excluded',total-possible)
PY
