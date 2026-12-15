#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookDatedRebuild
open Obligations.Audit BookEarlySale BookFill.ChargeTests
def main : IO Unit := do
  for k in [0,1000,2000,2^70] do
    for consent in [false,true] do
      let e : Edit := ⟨1100+k,consent,by omega⟩
      for pay in [0:500] do
        let cash := k+pay
        let d := allocation e cash
        let title := BookFill.assignedValue d provedIV
        let file := BookFill.titleFile limited d provedIV endDate enteredIV
        let some collection := (file.atTime enteredIV.received).toOption | throw (IO.userError "collection")
        let some route := rebuild d | throw (IO.userError "transfer")
        let some (left,some cap) := amountsAfter route | throw (IO.userError "estate")
        IO.println s!"{d.toCreditor} {d.toSurety} {title.holderLeft} {title.retainedLeft} {collection.remaining} {route.amount} {route.running.account.remaining} {left} {cap}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from pathlib import Path
from itertools import product
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
kept=changed=0
for k,consent,pay in product([0,1000,2000,2**70],[False,True],range(500)):
    owed=1000-pay
    buyer=min(owed,600)
    shifted=buyer-100-150
    inherited=shifted-100-150
    left=max(0,inherited-20)
    want=[k,pay,buyer,owed-buyer,owed-100,shifted,inherited,left,min(left,85-20-15)]
    got=list(map(int,next(rows).split()))
    assert got==want,(k,consent,pay,got,want)
    if shifted==350:kept+=1
    else:changed+=1
assert next(rows,None) is None and kept+changed==4000
print('datedpath4000',kept,changed)
PY
