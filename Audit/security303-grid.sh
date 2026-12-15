#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSecurityGapsCore
open Obligations Obligations.Surety Obligations.Audit
def main : IO Unit := do
  for x in [Reply.notRequested,.pending,.refused,.reasonableTimeExpired] do
    for n in [:31] do
      for d in [:31] do
        let f : DemandFacts := {reply:=x,directlyRecoverable:=d}
        let m := match BookSubrogation.mixed.againstDebtor 2 3 (.originalTerms 0) d (.special n) with
          | .ok none => 0
          | .ok (some ⟨"Д","П",.perform a⟩) => a
          | _ => 999
        IO.println [Route.solidary.available f n,Route.subsidiary.available f n,m]
LEAN
LEAN_PATH=.lake/build/lib lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
count=0
for x,n,d in product(range(4),range(31),range(31)):
    assert json.loads(next(results))==[n,max(0,n-d) if x>=2 else 0,n]
    count+=1
assert not list(results)
print('security303',count)
PY
