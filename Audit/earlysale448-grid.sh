#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookEarlySaleTests
open Obligations.Audit BookEarlySale BookReadings
def main : IO Unit := do
  for k in [0,1,100,299,300,301,499,500,999,1000,1001,1500,2000,3000,10000,2^70] do
    for ok in [false,true] do
      let e : Edit := ⟨1100+k,ok,by omega⟩
      let interest := match assess e with
        | .ok v => toString v.amount
        | .error .rounding => "gap"
        | _ => "error"
      for c in [0,1,299,300,301,999,1000,k-1,k,k+1,k+999,k+1000,k+1001,2^71] do
        let b ← IO.ofExcept (Except.mapError (fun _ => "balance") ((ledger e c 5).file.balances 5))
        let p := (BookFill.accounts (before e 5) 5)
        let s ← IO.ofExcept (Except.mapError (fun _ => "split") (p.distribute c (choose sarbash ⟨some 100,.prohibited⟩ .priority)))
        IO.println s!"{interest} {protectedFace e} {s.toCreditor} {s.toSurety} {s.surplus} {b.originalCreditor} {b.surety}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from pathlib import Path
from itertools import product
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
gaps=count=0
for k,ok in product([0,1,100,299,300,301,499,500,999,1000,1001,1500,2000,3000,10000,2**70],[False,True]):
    for cash in [0,1,299,300,301,999,1000,max(0,k-1),k,k+1,k+999,k+1000,k+1001,2**71]:
        i,r=divmod(2000+1000+k,1000)
        cap=1100+k if ok else min(1100+k,2100)
        left=cash
        paid=[]
        for debt in [k,1000]:
            paid.append(min(left,debt))
            left-=paid[-1]
        want=list(map(str,['gap' if r else i,cap,*paid,left,k-paid[0],1000-paid[1]]))
        got=next(rows).split()
        assert got==want,(k,ok,cash,got,want)
        count+=1
        gaps+=bool(r)
assert next(rows,None) is None and count==448
print('earlysale448',count,gaps)
PY
