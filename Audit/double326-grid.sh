#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookDoubleTests
open Obligations.Audit.BookDouble
def main : IO Unit := do
  for base in [:8] do
    for lost in [:12] do
      for award in [:10] do
        for cash in [:8] do
          for giver in [false,true] do
            let d := Obligations.EarnestMoney.Settlement.distribute giver cash base award
            let extra := losses base lost ⟨award,award,award⟩ none
            IO.println [d.returnCapital,d.retainedAsSanction,d.additionalSanction,extra.toOption.getD 99]
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
gaps=0
for base,lost,award,cash,giver in product(range(8),range(12),range(10),range(8),range(2)):
    retained=min(base,cash,award) if giver else 0
    a,b=max(0,lost-award),max(0,lost-base)
    gaps+=a!=b
    assert json.loads(next(results))==[cash-retained,retained,award-retained,a if a==b else 99]
assert not list(results)
print("15360 closeouts,",gaps,"need offset basis")
PY
