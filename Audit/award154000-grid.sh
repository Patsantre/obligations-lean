#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookAwardStages
open Obligations Obligations.Audit BookEarlySale BookFill.ChargeTests
def main : IO Unit := do
  for n in [1:1001] do
    let d := allocation decrease (1000-n)
    for credit in [0:151] do
      let status := match decideAward decrease (1000-n) credit with
        | some .unchanged => 0
        | some .revise => 1
        | some .paid => 2
        | _ => 3
      match awardPosition d credit with
      | .ok (some p) =>
        let route := (routeOf p.assigned).filter (fun r => r.amount > 0)
        let estate := route.bind amountsAfter
        let remaining := (estate.map Prod.fst).getD 9999
        let recoverable := (estate.bind Prod.snd).getD 9999
        IO.println s!"{status} {p.holder.getD "-"} {p.assigned} {p.discharged} {p.actuallyReceived} {remaining} {recoverable}"
      | _ => IO.println "unexpected"
    for facts in [[],[ruling 0,ruling 150],[ruling 151]] do
      match (noticedRace d).positionAt endDate endDate facts with
      | .error .debtorEvidence => IO.println "missing"
      | _ => IO.println "unexpected"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from pathlib import Path
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
stages=[0]*3
mixed=0
for n in range(1,1001):
    found=set()
    for credit in range(151):
        grant=min(600,n)
        old=min(grant,100)
        second=min(credit,grant-old)
        due=grant-old-second
        status=0 if due==350 else 1 if due else 2
        before=max(0,due-100)
        replacement=max(0,before-150)
        estate=max(0,replacement-20)
        cap=min(estate,85-15-20)
        if not due:
            estate=cap=9999
        want=f'{status} Ц {due} {old+second} 0 {estate} {cap}'
        got=next(rows)
        assert got==want,(n,credit,got,want)
        stages[status]+=1
        found.add(due)
    mixed+=0 in found and len(found)>1
    assert sorted(found)==list(range(max(0,grant-250),max(0,grant-100)+1))
    for _ in range(3):
        assert next(rows)=='missing'
assert next(rows,None) is None and mixed==150 and sum(stages)==151000
print('award154000',*stages,mixed,3000)
PY
