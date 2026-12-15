#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookDischargeTests
open Obligations.Surety Obligations.Surety.Change Obligations.Surety.Deadline
open Obligations.Audit.BookDischarge

def main : IO Unit := do
  for x in [:625] do
    let row := fun i expected =>
      Line.mk (.all 4) [] ((List.range 2).map fun j =>
        let y := x / 5^(2*i+j) % 5
        if y = 0 then Band.all 0 else ⟨y-1,y+1⟩) expected
    for a in [:5] do
      for b in [:5] do
        let rows := [row 0 a,row 1 b]
        IO.println (if together 2 rows then 1+earliest 2 rows else 0)
  for x in [:15625] do
    let v := fun i : Nat => x / 5^i % 5
    IO.println (series (v 0) (v 1) [v 2,v 3,v 4,v 5])
  for x in [:4096] do
    let v := fun i : Nat => x / 4^i % 4
    let s := reduce ⟨v 0,v 1⟩ .unsecuredFirst [v 2,v 3,v 4,v 5]
    IO.println [s.secured,s.unsecured]
  for d in [:12] do
    for day in [:12] do
      let z := ((Succession.debtTransfer (transfer d)).atDay 1 day).standing
      IO.println (match z with | .continues => 1 | .awaitingConsent => 2 | .ended => 3)

LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
import json
accepted=conflicts=raised=0
for x in range(625):
    cases=[]
    for i in range(2):
        covered=set()
        line=[0]
        for j in range(2):
            y=x//5**(2*i+j)%5
            if y: covered.update(set(range(y-1,y+1))&set(range(4)))
            line.append(len(covered))
        cases.append(line)
    for a,b in product(range(5),repeat=2):
        cuts=[k+1 for k in range(3) if cases[0][k]==a and cases[1][k]==b]
        assert int(next(results))==(cuts[0] if cuts else 0)
        accepted+=bool(cuts)
        conflicts+=not cuts and a in cases[0] and b in cases[1]
for x in range(15625):
    old,limit,*changes=[x//5**i%5 for i in range(6)]
    prior=old
    for v in changes:
        if v<=prior or v<=limit: prior=v
    assert int(next(results))==prior
    raised+=changes[-1]>prior
for x in range(4096):
    secured,free,*cash=[x//4**i%4 for i in range(6)]
    for v in cash:
        for _ in range(v):
            if free: free-=1
            elif secured: secured-=1
    assert json.loads(next(results))==[secured,free]
for d,day in product(range(12),repeat=2):
    expected=1 if day<3 or d<=min(day,6) else 2 if day<=6 else 3
    assert int(next(results))==expected
assert not list(results)
print('dockets',15625,'valid',accepted,'joint_conflicts',conflicts,'revisions',15625,'above',raised,'payments',4096,'transfers',144)
PY
