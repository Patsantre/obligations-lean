#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookNoticeRace
open Obligations Obligations.Audit BookEarlySale BookFill.ChargeTests ClaimTransfer
def main : IO Unit := do
  for n in [1:1001] do
    let d := sample n
    let race := noticedRace d
    for facts in [[ruling 0],[ruling 1],[ruling 75],[ruling 149],[ruling 150],[],[ruling 0,ruling 150],[ruling 151]] do
      match race.positionAt endDate endDate facts with
      | .error .debtorEvidence => IO.println "missing"
      | .ok (some p) => IO.println s!"{p.holder.getD "-"} {p.assigned} {p.discharged} {p.actuallyReceived}"
      | _ => IO.println "unexpected"
  let q := (BookFill.titleFile limited splitSale provedIV endDate enteredIV).proposal
  for sender in ["П","Ц","Ф","Д"] do
    for proof in [false,true] do
      for elapsed in [false,true] do
        let letter := sentNotice q provedIV.delivered sender proof elapsed
        for count in [0:5] do
          let ns := List.replicate count {letter with sender := "лишний"} ++ [letter]
          for t in [enteredIV.received,provedIV.delivered,enteredIV.paidOn,endDate] do
            let result := match noticeAt ns q t with
              | .ok .absent => 0
              | .ok .effective => 1
              | .ok .waitingForProof => 2
              | .ok .oldAgain => 3
              | _ => 4
            IO.println result
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from pathlib import Path
from itertools import product
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
recognized=missing=letters=0
for n,award in product(range(1,1001),[0,1,75,149,150,None,'conflict',151]):
    got=next(rows)
    if award in (None,'conflict',151):
        want='missing'
        missing+=1
    else:
        grant=min(n,600)
        old=min(100,grant)
        rival=min(award,grant-old)
        want=f'Ц {grant-old-rival} {old+rival} 0'
        recognized+=1
    assert got==want,(n,award,got,want)
for sender,proof,elapsed,count,moment in product('ПЦФД',[False,True],[False,True],range(5),range(4)):
    got=int(next(rows))
    want=0 if moment==0 or sender in 'ФД' else 1 if sender=='П' or proof else 3 if elapsed else 2
    assert got==want,(sender,proof,elapsed,count,moment,got,want)
    letters+=1
assert next(rows,None) is None and recognized+missing+letters==8320
print("notice8320",recognized,missing,letters)
PY
