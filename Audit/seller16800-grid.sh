#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookSellerBill
open Obligations.Audit BookEarlySale BookSeller
def main : IO Unit := do
  for n in [1:601] do
    let d := sample n
    if !checkSale n then throw (IO.userError "review")
    for paid in [false,true] do
      for x in [Claim.mk 0 0 0 0 0,⟨n,100,0,0,0⟩,⟨n,100,0,0,1⟩,⟨n,100,1,0,0⟩,
                ⟨n,100,400,400,0⟩,⟨n,100,401,400,0⟩,⟨n,100,0,401,0⟩,
                ⟨n,0,0,n,0⟩,⟨n,0,0,0,n⟩,⟨n,0,0,0,n+1⟩,⟨n,0,n,0,0⟩,
                ⟨2^96+n,0,0,0,2^96⟩,⟨2^96+n,0,200,300,2^96⟩,⟨n,50,100,250,10⟩] do
        match bill d paid x with
        | .ok r => IO.println s!"{r.returnDue} {r.lossDue}"
        | .error .settlement => IO.println "settlement"
        | .error .loss => IO.println "loss"
        | .error .allocation => IO.println "allocation"
        | _ => throw (IO.userError "unexpected")
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" >"$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
from pathlib import Path
from itertools import product
from fractions import Fraction
import sys
rows=iter(Path(sys.argv[1]).read_text().splitlines())
counts=dict(ok=0,loss=0,allocation=0,settlement=0)
for n,p in product(range(1,601),(0,400)):
    for a,u,o,r,c in [(0,0,0,0,0),(n,100,0,0,0),(n,100,0,0,1),(n,100,1,0,0),
                      (n,100,400,400,0),(n,100,401,400,0),(n,100,0,401,0),
                      (n,0,0,n,0),(n,0,0,0,n),(n,0,0,0,n+1),(n,0,n,0,0),
                      (2**96+n,0,0,0,2**96),(2**96+n,0,200,300,2**96),(n,50,100,250,10)]:
        extra=max(0,a-u)
        status='loss' if o>extra else 'allocation' if o>p else 'settlement' if r>p or c>extra-o else 'ok'
        expected=f'{p-r} {extra-o-c}' if status=='ok' else status
        got=next(rows)
        assert got==expected,(n,p,a,u,o,r,c,expected,got)
        counts[status]+=1
assert next(rows,None) is None and sum(counts.values())==16800
print('seller16800',*counts.values())
PY
