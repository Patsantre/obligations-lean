#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookWarningTests
open Obligations.Surety Obligations.Audit.BookWarning

def main : IO Unit := do
  for x in [:19683] do
    let es := (List.range 3).map fun i =>
      let y := x / 27^i % 27
      let p := match y%3 with
        | 0 => Path.creditorToSurety
        | 1 => .debtorToSurety
        | _ => .creditorToDebtor
      Transfer.mk (3+y/9) p (y/3%3)
    let ok := fun r => (replay (initial 3 2 r) es).isSome
    IO.println ((if ok .refundFromCreditor then 1 else 0) + (if ok .recourseAgainstDebtor then 2 else 0))
  for x in [:256] do
    let bit := fun i : Nat => decide (x / 2^i % 2 = 1)
    let n := {exampleNotice with
      retainedByAgreement := bit 0
      bindingRulingOnIssue := bit 1
      noticeToDebtor := if bit 2 then .received 2 else .undelivered
      objectionKnownFrom := if bit 3 then 2 else 6
      reportedToSurety := if bit 4 then .received 3 else .undelivered
      evidenceAvailableOn := if bit 5 then some 4 else none
      evidenceSent := if bit 6 then .received 5 else .undelivered
      response := if bit 7 then .omitted else .raised}
    IO.println (primary n != n.status)

LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
counts=[0]*4
for x in range(27**3):
    cash=[0]*3
    prev=3
    direct=recourse=True
    for i in range(3):
        y=x//27**i%27
        day=3+y//9
        if day<prev: direct=recourse=False
        prev=day
        cash[y%3]+=y//3%3
        a,b,c=cash
        direct &= a<=2 and b==c==0
        recourse &= a==0 and c<=b<=2
    expected=direct+2*recourse
    assert int(next(results))==expected
    counts[expected]+=1
diff=0
for x in range(256):
    retained,ruling,notified,known,reported,available,sent,omitted=[bool(x>>j&1) for j in range(8)]
    expected=not (retained or ruling or sent) and notified and known and reported and available and omitted
    assert next(results).strip()==str(expected).lower()
    diff+=expected
assert not list(results)
print('histories',sum(counts),'infeasible,direct,recourse,both',counts,'notices',256,'differences',diff)
PY
