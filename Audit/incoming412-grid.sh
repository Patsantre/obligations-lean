#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookIncomingTests
open Obligations.Audit.BookIncoming Obligations.DebtAssumption
def code (d : Decision) := match d.finding with
  | .notAgreed => 0
  | .noConsent => 1
  | .awaitingNotice => 2
  | .notYetEffective => 3
  | .transferred => 4
  | _ => 5
def main : IO Unit := do
  for x in [2:12] do
    for y in [:12] do
      for z in [:12] do
        match pair x y z with
        | (.ok a,.ok b) => IO.println [code a,code b,((a.effective.map (·.day)).getD 0),((b.effective.map (·.day)).getD 0)]
        | _ => throw (IO.userError "unexpected result")
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for msg,delay,cut in product(range(2,12),range(12),range(12)):
    a=0 if cut<2 else 1 if cut<msg else 3 if cut<delay else 4
    b=2 if a==1 else a
    t=max(msg,delay) if a==4 else 0
    assert json.loads(next(results))==[a,b,t,t]
assert not list(results)
print('1440 paired histories')
PY
