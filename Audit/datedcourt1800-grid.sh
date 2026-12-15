#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookDatedCourt
open Obligations.Audit BookEarlySale BookFill.ChargeTests
def main : IO Unit := do
  for k in [0,1,299,300,500,999,1000,1001,2000,2^70] do
    for consent in [false,true] do
      let e : Edit := ⟨1100+k,consent,by omega⟩
      for cash in [0,1,300,500,999,1000,1200,k,k+401,k+1000] do
        let f := (court e cash).file
        let some v := (f.collectiblePrincipal 8 limited.demand none limited.imputation).toOption | throw (IO.userError "limit")
        for day in [0:9] do
          let b := bounds e cash day
          IO.println s!"{v} {b.1} {b.2}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from pathlib import Path
from itertools import product
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
counts=[0,0,0]
for k,ok in product([0,1,299,300,500,999,1000,1001,2000,2**70],[False,True]):
    for cash,day in product([0,1,300,500,999,1000,1200,k,k+401,k+1000],range(9)):
        payments=[(1,100),(2,1000),(5,min(k,cash))]
        paid=sum(v for t,v in payments)
        protected=1100+(k if ok else min(k,1000))
        cap=min(500,max(0,protected-paid))
        opening=sum(v for t,v in payments if t<day)
        due=0 if day<=1 else min(2100,protected) if day<=3 else protected
        claimed=min(2000,max(0,due-opening)) if day<=7 else 0
        low=min(cap,max(0,claimed-(paid-opening))) if day<7 else 0
        high=min(cap,claimed)
        want=[cap,low,high]
        got=list(map(int,next(rows).split()))
        assert got==want,(k,ok,cash,day,got,want)
        counts[0 if not high else 1 if low==high else 2]+=1
assert next(rows,None) is None and sum(counts)==1800 and min(counts)>0
print('datedcourt1800',*counts)
PY
