#!/usr/bin/env bash
# Run from the repository root with lake on PATH.
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookRecordingTests
open Obligations.Audit.BookRecording Obligations.ClaimTransfer.Formality
def main : IO Unit := do
  for kind in [EntryKind.application,.orderToRegister,.registered] do
    for day in [:12] do
      for key in [7,8] do
        for bought in [5:11] do
          for k in [Knowledge.knewOrShouldKnow,.neitherKnewNorShouldKnow,.unresolved] do
            let code := match effect kind day key bought k with
              | .ok .informedThirdParty => 0
              | .ok .protectedThirdParty => 1
              | .ok .knowledgeEvidence => 2
              | .ok .registered => 3
              | .error .chronology => 4
              | _ => 5
            IO.println code
LEAN
lake env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
from itertools import product
import sys
results=iter(open(sys.argv[1]))
import json
for kind,day,key,bought,k in product(range(3),range(12),[7,8],range(5,11),range(3)):
    answer=(4 if day<5 else 3) if kind==2 and day<=bought and key==8 else k
    assert int(next(results))==answer
assert not list(results)
print('1296 registry cases')
PY
