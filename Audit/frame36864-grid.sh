#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat > "$tmp/Grid.lean" <<'LEAN'
import Audit.BookClaimFrameFamily
open Obligations.Audit.BookClaimFrameFamily
def pool := [0,1,15,200,380,384,385,398,399,400,401,415,416,449,450,451].bind
  fun n => [0,1,20,25,34,35,36,37,40,419,420,421].map (sample n)
def main : IO Unit := do
  for a in pool do
    for b in pool do
      let xs := [a,b]
      let base := check xs
      unless base == check [b,a,a] do throw (IO.userError "order or repetition")
      if check [a,{b with bank := b.bank+1}] || check [{a with principal := a.principal+1},b] then
        throw (IO.userError "extra recovery")
      IO.println s!"{check [a]} {check [b]} {base}"
LEAN
"${LAKE:-lake}" env lean --run "$tmp/Grid.lean" > "$tmp/out" || { head "$tmp/out";exit 1; }
python3 - "$tmp/out" <<'PY'
import sys
from functools import lru_cache
from itertools import product
from pathlib import Path
pool=list(product([0,1,15,200,380,384,385,398,399,400,401,415,416,449,450,451],
                  [0,1,20,25,34,35,36,37,40,419,420,421]))
# At reimbursement 420 place 420 principal units among 450 loss units.
# Each successive loss unit either increases the principal share by one or leaves it unchanged.
# At loss 50, 35 units belong to the principal, including 25 from the first 410 reimbursed.
@lru_cache(None)
def viable(*requests):
    stops={0:0,50:35,450:420}
    for n,p in requests:
        if n>450 or stops.setdefault(450-n,p)!=p:return False
    reachable=1
    for loss in range(1,451):
        reachable |= reachable<<1
        if loss in stops:reachable &= 1<<stops[loss]
        if not reachable:return False
    return True
data=iter(Path(sys.argv[1]).read_text().splitlines())
yes=clash=bad=0
for a,b in product(pool,repeat=2):
    x,y=viable(a),viable(b)
    both=x and y and viable(a,b)
    assert next(data)==f'{x} {y} {both}'.lower(),(a,b)
    if both:yes+=1
    elif x and y:clash+=1
    else:bad+=1
assert next(data,None) is None
assert viable((399,36)) and viable((398,35)) and not viable((399,36),(398,35))
print('frame36864',yes+bad+clash,'joint',yes,'clash',clash,'invalid',bad)
PY
