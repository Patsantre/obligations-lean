#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookProbateRange
open Obligations Obligations.Audit.BookProbate
def main : IO Unit := do
  for v in (none :: (List.range 199).map some) do
    for n in [0,1,50,80] do
      match readAt v with
      | .error .capacity => IO.println "capacity"
      | .error .valuation => IO.println "unknown"
      | .error _ => IO.println "other"
      | .ok row =>
        let pay := row.claims.map (fun o => match o.content with
          | .perform a => s!"{o.debtor}/{o.creditor}/{a}"
          | _ => "wrong")
        let answer := if row.recoverable == some n then "yes" else "no"
        IO.println s!"{row.afterPayments} {row.recoverable.getD 999} {answer} {String.intercalate "," pay}"
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
count=matches=0
for v,n in product([None,*range(199)],[0,1,50,80]):
 got=next(results).strip()
 count+=1
 if v is None: want='unknown'
 elif v<20+15: want='capacity'
 else:
  choices=[k for k in range(101) if k+20<=100 and k+20+15<=v]
  best=max(choices)
  match='yes' if best==n else 'no'
  matches+=best==n
  want=f"80 {best} {match}"+(f" наследник/Ц/{best}" if best else "")
 assert got==want,(v,n,got,want)
assert count==800 and next(results,None) is None
print('probate800',count,'matches',matches)
PY
