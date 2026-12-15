#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimLimit
open Obligations Obligations.Audit BookClaimLimit
def main : IO Unit := do
  for k in [3,7,97,2^70+1] do
    for z in [0,1,k,29*k-1,29*k] do
      for w in [1,k-1,k] do
        for limit in [0,k,k+1] do
          for paid in [0,1,k-1,k] do
            for consent in [false,true] do
              match sample k z w limit paid consent with
              | .ok none => IO.println "-"
              | .ok (some (.ok n)) => IO.println n
              | _ => throw (IO.userError s!"{k} {z} {w} {limit} {paid} {consent}")
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { tail "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
from pathlib import Path
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
counts=[0,0,0]
for k in (3,7,97,2**70+1):
    for z,w,limit,paid,consent in product((0,1,k,29*k-1,29*k),(1,k-1,k),(0,k,k+1),(0,1,k-1,k),(0,1)):
        got=next(rows)
        amount=min(k-w,max(0,limit-paid))
        assert got==(str(amount) if consent else '-'),(k,z,w,limit,paid,consent,got)
        counts[0 if not consent else 1 if amount==0 else 2]+=1
assert sum(counts)==1440 and next(rows,None) is None
print('limit1440',sum(counts),*counts)
PY
