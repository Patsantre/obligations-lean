#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookProceedsDecision
open Obligations.Audit BookEarlySale BookFill.ChargeTests
def main : IO Unit := do
  for k in [0,1000,2000,2^70] do
    for consent in [false,true] do
      let e : Edit := ⟨1100+k,consent,by omega⟩
      for pay in [0:1002] do
        let cash := k+pay
        let d := allocation e cash
        let doc := BookFill.atMove (BookFill.document limited d provedIV endDate enteredIV)
        let title := doc.map (·.holderLeft)
        let holder := doc.map (fun t => if t.holder == "Ц" then 1 else if t.holder == "П" then 0 else 2)
        let passes := (BookFill.document limited d provedIV endDate enteredIV).toOption.bind (fun f =>
          f.onTransfer.toOption.map (fun a => if a.finding.passes then 1 else 0))
        let row := positionOf d
        let assigned := row.map (·.assigned)
        let spent := row.map (·.discharged)
        let route := rebuild d
        let rest := route.map (fun p => p.running.account.remaining)
        let estate := route.bind amountsAfter
        let left := estate.map Prod.fst
        let cap := estate.bind Prod.snd
        let tuple := [passes,holder,title,assigned,spent,rest,left,cap]
        IO.println (String.intercalate " " (tuple.map fun x => toString (x.getD 9999)))
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from pathlib import Path
from itertools import product
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
counts=[0,0,0,0]
for k,ok,pay in product([0,1000,2000,2**70],[False,True],range(1002)):
    residual=max(0,1000-pay)
    if residual:
        title=min(600,residual)
        current=title
        for amount in [100,150]:
            current-=min(amount,current)
        assigned=current
        for amount in [100,150]:
            current-=min(amount,current)
        inherited=current
        rem=max(0,inherited-20)
        want=[1,1,title,assigned,title-assigned,inherited,rem,min(50,rem)]
    else:
        want=[0,0,0]+[9999]*5
    got=list(map(int,next(rows).split()))
    assert got==want,(k,ok,pay,got,want)
    counts[3 if not residual else 2 if not assigned else 1 if assigned!=350 else 0]+=1
assert next(rows,None) is None and sum(counts)==8016
print('proceedspath8016',*counts)
PY
