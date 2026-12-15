#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookUndueIntegration
open Obligations Obligations.Audit.BookUndue
def main : IO Unit := do
  for x in [0,90,100,101,110,140] do
    for n in [0,1,6,10,40] do
      let a := proof n
      for p in [a,{a with received := .pending},{a with mistaken := .pending},
          {a with ungrounded := found 14},{a with mistaken := .decided false (stamp 13)},
          {a with ungrounded := .decided false (stamp 13)}] do
        let r := refund 2
        for rs in [[],[r],[r,r],[r,refund 3],[refund 6],[refund 12],
            [{r with event := ⟨"иной","наследник",2⟩}],[{r with time := stamp 14}]] do
          match examine x p rs with
          | .ok m => IO.println s!"ok {m}"
          | .error (.assessment .inconsistent) => IO.println "inconsistent"
          | .error (.assessment .unknown) => IO.println "unknown"
          | .error (.assessment .rejected) => IO.println "rejected"
          | .error (.journal .conflict) => IO.println "conflict"
          | .error .wrongRow => IO.println "wrong"
          | .error .excessive => IO.println "excess"
          | _ => IO.println "unexpected"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
from collections import Counter
counts=Counter()
for x,n,h,r in product([0,90,100,101,110,140],[0,1,6,10,40],range(6),range(8)):
 actual=next(results).strip()
 if n==0 or x<100+n: expected="inconsistent"
 elif h in (1,2,3): expected="unknown"
 elif h in (4,5): expected="rejected"
 elif r==3: expected="conflict"
 elif r==6: expected="wrong"
 else:
  paid=[0,2,2,None,6,12,None,0][r]
  allowed=[y for y in range(n+1) if y+paid==n]
  expected="ok "+str(allowed[0]) if allowed else "excess"
 assert actual==expected,(x,n,h,r,actual,expected)
 counts[actual.split()[0]]+=1
assert sum(counts.values())==1440 and next(results,None) is None
print("undue1440",sum(counts.values()),dict(counts))
PY
