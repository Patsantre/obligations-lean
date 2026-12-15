#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookPostingsCollision
open Obligations Obligations.Audit.BookPostings
def main : IO Unit := do
  let vals := none :: ((List.range 21 ++ [34,35,50,85,99,100,115,200]).map some)
  for p in [0,1,5,20,70,85,99,100,101,140] do
    for e in [0,1,10,15,40,101] do
      for v in vals do
        match cash (file p e v) with
        | .error .capacity => IO.println "capacity"
        | .error .valuation => IO.println "valuation"
        | .error _ => IO.println "unexpected"
        | .ok b =>
          let cs := b.claims.map (fun o => match o.content with
            | .perform n => s!"{o.debtor}/{o.creditor}/{n}"
            | _ => "unexpected")
          IO.println s!"{b.afterPayments} {b.recoverable.getD 999} {String.intercalate "," cs}"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
from collections import Counter
counts=Counter()
for p,e,v in product([0,1,5,20,70,85,99,100,101,140],[0,1,10,15,40,101],[None,*range(21),34,35,50,85,99,100,115,200]):
 actual=next(results).strip()
 debt=100
 used=e
 for unit in range(p):
  if debt:
   debt-=1
   used+=1
 if v is None and debt:
  expected="valuation"
  counts[expected]+=1
 elif v is not None and v<used:
  expected="capacity"
  counts[expected]+=1
 else:
  options=[n for n in range(debt+1) if v is None or n+used<=v]
  best=max(options)
  counts["positive" if best else "zero"]+=1
  expected=f"{debt} {best}"+(f" наследник/Ц/{best}" if best else "")
 assert actual==expected,(p,e,v,actual,expected)
assert sum(counts.values())==1800 and next(results,None) is None
print("postings1800",sum(counts.values()),dict(counts))
PY
