#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimCausation
open Obligations.Audit Obligations.Audit.BookClaimCausation Obligations.Audit.BookShareHistory
def main : IO Unit := do
  for n in List.range 451 do
    let mut count := 0
    for v in List.range 421 do
      let ok := check 450 (add n v :: entries BookEditionsTests.points)
      if ok != decide (low n ≤ v ∧ v ≤ high n) then
        throw (IO.userError s!"bounds {n} {v}")
      if ok then
        count := count+1
        let s := BookBeneficiary.assigned (450-n) v
        match BookClaimCause.evaluate n (some s) 7 with
        | .ok (a,some 30,b,q) =>
          if a != s || b != s.bank || q != v+7 then throw (IO.userError "amounts")
        | _ => throw (IO.userError "award")
    IO.println s!"{n} {low n} {high n} {count}"
  match missing none 7 with
  | .error .causalAmount => pure ()
  | _ => throw (IO.userError "missing")
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out"; exit 1; }
python3 - "$tmp/out" <<'PY'
import sys
from pathlib import Path
data=Path(sys.argv[1]).read_text().splitlines()
assert len(data)==451
same=[]
total=0
for n,line in enumerate(data):
    possible=[]
    for v in range(421):
        loss=450-n
        b=loss-v
        if not 0<=b<=30:continue
        # At a common reimbursement, both capital shares grow with the loss.
        if loss<=50 and (v>35 or b>15):continue
        if loss>=50 and (v<35 or b<15):continue
        # The earlier observation at 410 must also fit.
        if v-25>10+max(loss-50,0) or 25-v>max(50-loss,0):continue
        possible.append(v)
    assert possible==list(range(min(possible),max(possible)+1))
    assert list(map(int,line.split()))==[n,min(possible),max(possible),len(possible)],(n,line)
    total+=len(possible)
    if 35 in possible:same.append(n)
assert same==list(range(385,416))
print('causation189871',451*421,'possible',total,'same',len(same),'missing ok')
PY
